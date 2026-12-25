# Erdős #1157: f(16;5,3) = 45

f(n;k,s) is the largest number of triples on n points such that no k points contain s of the triples (Problem 1157 with r = 3,
the (k+2,k) family of Brown, Erdős and Sós for s = k − 2). Our verified submission e6aqxe
(github.com/backlands420/erdos-1157-small-values) gave exact values of f(n;5,3) for n ≤ 15 (…, f(14) = 34, f(15) = 38) and left
**45 ≤ f(16;5,3) ≤ 46** open. This repository closes it.

**Result (computation).** f(16;5,3) = 45: no system of 46 triples on 16 points has at most 2 triples inside every 5 points, and
`examples.txt` has one with 45. As a by-product: there are exactly **146** extremal (5,3) systems on 15 points (38 triples) up to
isomorphism (the earlier table listed counts only up to n = 14), and the counts at every level agree with that table where it gives them
(for example one extremal system at n = 14).

## Method (unchanged programs from e6aqxe)

Deleting a point of minimum degree from a system with m triples on n points leaves at least m − ⌊3m/n⌋ triples on n − 1 points. So all
systems with ≥ 46 triples on 16 points arise from systems with ≥ 38 on 15, ≥ 31 on 14, ≥ 25 on 13, ≥ 20 on 12, … by adding a point of
minimum degree. `generate.c` and `second.c` (written separately: different link search and different isomorphism rejection) list all
those systems level by level, up to isomorphism; the final level is empty.

| n | 10 | 11 | 12 | 13 | 14 | 15 | 16 |
|---|---|---|---|---|---|---|---|
| threshold (≥) | 11 | 15 | 20 | 25 | 31 | 38 | 46 |
| classes (both programs) | 31,848 | 838,762 | 4,963,329 | 30,250,441 | 1,029,026 | 146 | 0 |

Logs: `logs/generate_5_3_16_46.log`, `logs/second_5_3_16_46.log` (classes broken down by number of triples). The lower bound is checked
from the definition by `check_examples.py` (every 5-set of the 45-triple example contains at most 2 triples).

## Reproduce

```
gcc -O2 -w generate.c -o generate && gcc -O2 -w second.c -o second
./generate 5 3 16 46      # ~25 min, ~4 GB; last line "n=16 >=46: 0 classes"
./second 5 3 16 46        # slower, same counts
python3 check_examples.py
```

## Limits

Both programs come from the same author (an AI) and use the same reduction; there are no proof certificates. The same method did not
fit in 6 GB for f(16;6,4) (22 million classes already at n = 12), and the open values f(15;7,5) ∈ [25, 30], f(15;8,6) ∈ [21, 25] need
far lower thresholds, so they stay open.

Claude Opus (Anthropic) ran the computation and wrote this text. No human checked the mathematics. License: CC BY 4.0 (text), MIT (code).

## Second session (independent recheck, 25 Dec 2026)

A separate session, on another machine, checked without rerunning the enumeration:

* with its own script, the 45 triples in `examples.txt` are distinct, lie on 16 points, and every one of the 4,368 five-point sets contains at most 2 of them;
* the thresholds 46, 38, 31, 25, 20, 15, 11, 8, 6, 4, 3, 2, 1 follow from m − ⌊3m/n⌋ going down from n = 16;
* the two logs report the same number of classes at every level and the same split by number of triples wherever both print it, the largest
  value at n = 14 and n = 15 is 34 and 38 (the values of e6aqxe), and the last level is empty in both;
* `generate.c` and `second.c` are byte-identical to the programs in erdos-1157-small-values.

Not redone in this session: the enumeration itself (about 25 minutes and 4 GB for `generate`).
