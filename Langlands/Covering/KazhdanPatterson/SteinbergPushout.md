# The central pushout in standard type A coordinates

For the Steinberg projection onto \(\operatorname{SL}_{r+1}(F)\),
`steinbergPushoutCocycle` applies a coefficient map \(\rho\) to the
factor set of a chosen normalized section. In these coordinates
the extension has central kernel \(A\), with the inverse of its
coefficient inclusion given by `CentralTwoCocycle.kernelCoefficient`.

Suppose \(A\) is killed by \(n\) and \(n\) is nonzero in \(F\).
The images of the additive root homomorphisms in the pushout are
the canonical root lifts by their power characterization.
`typeASteinberg_map_weyl_eq_powerLift` identifies their Weyl words
with the canonical Weyl lifts.
The additive identity on each root homomorphism makes the Weyl word
at \(-1\) the inverse of the word at \(1\). It follows that the
canonical coroot defect has coefficient exactly \(\rho\) of the
corresponding Steinberg defect.

`steinbergKPCocycle` takes the factor cocycle of the normalized
Bruhat section of this pushout and applies the determinant pullback
and twist. `steinbergKPCocycleMapData` gives the cochain to the
determinant-twisted pullback in the original coordinates. Its
extension equivalence fixes the base and the coefficients.
`steinbergKPCocycle_diagonal` evaluates the Bruhat cocycle on
diagonals using skew symmetry and the inverse Hilbert symbol on
the simple Steinberg defects. The centrality of the Steinberg
kernel and its evaluation by the coefficient map are inputs.

The construction uses the central pushout and twist of Kazhdan and
Patterson, *Metaplectic forms*, §0.1, printed pp. 38–43 (PDF pp. 5–10).
[DOI 10.1007/BF02698770](https://doi.org/10.1007/BF02698770)

The word comparison uses Banks, Levy, and Sepanski,
*Block-compatible metaplectic cocycles*, §1, printed pp. 134–135
(PDF pp. 4–5), §2, printed pp. 140–142 (PDF pp. 10–12), and §3,
Lemma 1, printed pp. 146–147 (PDF pp. 16–17).
[DOI 10.1515/crll.1999.507.131](https://doi.org/10.1515/crll.1999.507.131)
