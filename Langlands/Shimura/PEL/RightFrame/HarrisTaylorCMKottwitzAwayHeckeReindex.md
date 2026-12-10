# Restriction of regular Hecke combinations to the away factor

At a split level, an adelic double coset whose component at \(p\) lies in the
local level can be represented by an element with component \(1\) at \(p\).
This is the finite Hecke-algebra reindexing used when the test away from \(p\)
is paired with the local term at \(p\) in Kottwitz's formulas (5.1)–(5.2).

- `mem_doubleCoset_awayHeckeLabel` removes the local component by multiplying
  by an element of the split level whose away coordinate is \(1\).
- `awayHeckeSupport` takes the image of the finite set of representatives
  under away projection. `awayHeckeWeights` sums the coefficients over each
  fiber. `levelHeckeCombination_eq_awayHeckeLabel` changes each representative
  within its double coset and regroups the sum over those fibers.
- `hasRegularSupportAt_awayHeckeLabel` uses the fact that a nonzero fiber sum
  has a nonzero summand. The corresponding original representative and the
  insertion of its away coordinate lie in the same adelic double coset.
- `hasRegularAwaySupportAt_of_labels` finds a nonzero summand at any point
  where the away test is nonzero. Its away double coset inserts into the
  adelic double coset of the corresponding label. At the prime of the
  regularity test, which differs from \(p\), localization commutes with
  that insertion.

## Source

Robert E. Kottwitz, *On the \(\lambda\)-adic representations associated to
some simple Shimura varieties*, Inventiones Mathematicae **108** (1992),
653–665, formulas (5.1)–(5.2), pp. 661–663. The finite-sum reindexing and the
transfer of regular support are consequences of the split-level
double-coset description.
