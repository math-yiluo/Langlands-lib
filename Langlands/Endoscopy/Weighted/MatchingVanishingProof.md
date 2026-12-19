# Proof of the vanishing of the transferred sum

`Langlands.Endoscopy.Weighted.matchingVanishingStatement_holds` proves
[`MatchingVanishingStatement`](MatchingVanishing.md).

## Proof

First, $J_r=0$ for every $r$ with $\delta_r$ not compact: if
$g^{-1}\delta_r g\in\tilde K$ for some $g$, then $g^{-1}\delta_r g$ is
compact because $\tilde K$ consists of compact elements, and so $\delta_r$
is compact by conjugation invariance; hence the $G$-class of a noncompact
$\delta_r$ misses $\tilde K$ and $J_r=0$ by hypothesis.

* If `γCompact` fails, each $\delta_r$ lies in the locus, so it is not
  compact (a compact element of the locus would give `γCompact`). Thus
  $J_r=0$ and every summand $\Delta_rJ_r/[\,Z_G(\delta_r):G_{\delta_r}\,]$
  is zero (`Finset.sum_eq_zero`, `mul_zero`, `zero_div`).
* If `diagram` fails, the locus is empty by hypothesis 5, while
  $\delta_r$ lies in it for each $r$. So for each $r$ the element
  $\delta_r$ of the locus gives `diagram`, a contradiction (`absurd`), and
  every summand is zero: $R$ is empty.

No division by a nonzero index is needed: in Lean $0/n=0$ for every $n$.
The source argues the same way: J.-L. Waldspurger, *À propos du lemme
fondamental pondéré tordu*, Math. Ann. 343 (2009), §5.1 (1), p. 147, and
the first paragraph of the proof of the proposition of §5.4, p. 152.
