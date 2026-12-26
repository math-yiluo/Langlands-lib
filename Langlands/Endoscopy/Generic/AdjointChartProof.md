# Proof of the classical chart and pairing assertions

The module proves `AdjointChartStatement` (in `Langlands.Endoscopy.Generic.AdjointChart`) as the theorem `adjointChart`. The statement is an internal consequence of the trace decompositions and the local exponential constructions used for the germ calculation in AGIKMS, Appendix D.3; the proof below follows the Lean argument.

## The two pairings

`EvenOrthogonal.evenTrace` and `UnitaryRegular.unitaryTrace` give triangular realizations (`Realizes`) of the unscaled forms `EvenOrthogonal.lieTrace m d` and `UnitaryRegular.lieTrace a n`. The constructor of `Realizes` records symmetry and left separation. The private lemma `traceForm` shows that multiplying by a nonzero scalar $c$ keeps both, cancelling $c$, and symmetry turns left separation into right separation, so the scaled form is nondegenerate.

For invariance, the private lemma `traceConjProduct` cancels the middle pair $g^{-1}g$ in $(gXg^{-1})(gYg^{-1})$ and cycles the final $g^{-1}$ through the matrix trace, giving $\operatorname{tr}(gXg^{-1}\,gYg^{-1})=\operatorname{tr}(XY)$. In the unitary case the same identity is applied under $\tfrac{c}{2}\operatorname{Tr}_{E/F}$.

## Existence of exponential charts

Both charts come from `Tempered.isometryExponential` (in `Langlands.Endoscopy.Tempered.IsometryExponentialProof`). For a complete normed algebra $A$ over a nontrivially normed ultrametric field of characteristic zero, an anti-multiplicative continuous linear $\sigma$ with $\sigma(1)=1$, and a unit $Q$, it gives an exponential chart from the Lie algebra $\{z : \sigma(z)Q+Qz=0\}$ to any subgroup that agrees near $1$ with $\{g : \sigma(g)Qg=Q\}$. The module places on the matrix algebra the entrywise supremum norm, which is submultiplicative over an ultrametric field (`UltrametricMatrix.norm_mul_le`), and makes it a complete normed algebra through the local instances `supRing`, `supAlgebra` and `supComplete`. The base field carries `LocalGalois.localNormedField`.

* Even orthogonal group (`evenChart`): $\sigma$ is transposition and $Q$ is the Gram matrix `EvenOrthogonal.gram m d`. It is invertible because `EvenOrthogonal.signed_det_gram` gives $(-1)^{m+1}\det Q=4d\ne 0$ (`evenGramUnit`). Membership in `evenPoints m d` means being an isometry of determinant $1$. An isometry has $\det^2=1$ (`detOne`), and near the identity the determinant is not $-1$ by continuity, so near $1$ the group coincides with the full isometry group.
* Quasi-split unitary group (`unitaryChart`): the algebra is $n\times n$ matrices over the quadratic extension $E=F(\sqrt a)$, normed by `LocalField.FiniteExtension.normedField`. $\sigma$ is conjugate transposition, $F$-linear because the conjugation fixes $F$ (`unitarySigma`), and continuous by finite dimensionality. $Q$ is `signedAntidiagonalUnit n E`. `unitary_mem` says membership is exactly the isometry condition, so no localization is needed.

## Equivariance on overlaps

Let $e$ be any chart with $e(z)=\exp(z)$ on its source, and let $y$ and $g\cdot y$ both lie in the source. Comparing underlying matrices, it suffices to show $\exp(gyg^{-1})=g\exp(y)g^{-1}$. The private lemma `expConjMatrix` regards conjugation by the matrix unit $g$ as an algebra automorphism of the matrix algebra with the operator norm. `UnitConjugation.map_exp_sub_one` says it commutes with $\exp(x)-1$, and adding back the identity gives the claim. In the unitary case the argument runs over $E$, which is complete as a finite-dimensional space over $F$.
