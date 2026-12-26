# Arthur's measures for `Sp_{2n}` and `SO_{2n+1}` under conjugation by Tits lifts

The module proves `SplitBCArthurMeasureTransportStatement`
(`Langlands.Endoscopy.GenericIntertwining.SplitBCArthurMeasureStatement`) as
`splitBCArthurMeasureTransport`. Let `G = SplitBC.points b n F` be the group of `F`-points of
`Sp_{2n}` or `SO_{2n+1}` over a p-adic field `F`, and let `x : Lift (std c) (std d)` be a Weyl lift
whose representative `x̃` reads as the Tits matrix `ClassicalTits.matrix (BC.kind b) F a` of a
signed permutation `a`. Let `x` carry `Q, Q'` to `R, R'`. Then for functions `Φ` and `Φ'` with
values in `[0, ∞]` and `Φ(y) = Φ'(x̃ y x̃⁻¹)`, the integral of `Φ` against
`splitBCArthurMeasure F b n μF Q Q'` equals the integral of `Φ'` against
`splitBCArthurMeasure F b n μF R R'`.

The membership of `Q` and `Q'` in `parabolicsWithLevi` is not used.

## Auxiliary result

`measurable_cosetOf_expMat hN' Y`. Let `G` be a locally compact, second countable group of
invertible `D × D` matrices over a second countable Hausdorff topological field `L`, let `N'` be
a closed subgroup of `G`, and let `Y_q` be finitely many matrices. Then the map
`t ↦ cosetOf (expMat (∑_q t_q Y_q))` from `L^S` to `(N ∩ N') \ N'` is measurable for the Borel
σ-algebras.

Proof: `N'` is locally compact (closed in `G`), second countable and Hausdorff, so it is a
Polish space (`QuotientIntegration.polishSpace_of_locallyCompact_group`). The continuous
injective map `y ↦` (matrix of `y`) from `N'` to the matrices is therefore a measurable embedding
(`Continuous.measurableEmbedding`, the Lusin–Souslin theorem). The map
`t ↦ expMat (∑_q t_q Y_q)` is continuous, hence measurable, since `L^S` is second countable
(`Continuous.measurable`). The quotient map `N' → (N ∩ N') \ N'` is continuous. `cosetOf` sends
a matrix to the class of the element of `N'` with that matrix, and to the base point if there
is none. This is the shape of `ArthurMeasure.measurable_dite_choose`, which gives the
measurability.

## Source

J. Arthur, *The endoscopic classification of representations: orthogonal and symplectic
groups*, AMS Colloquium Publications 61 (2013), §2.3. There the measures on the unipotent
radicals come from the Chevalley basis of the splitting, and the intertwining operators are
compatible with conjugation by the representatives of Weyl elements that the splitting
determines.

## Proof of `splitBCArthurMeasureTransport`

Let `W` be the matrix of `x̃` and `W'` that of `x̃⁻¹`, so `W W' = 1`. Since `x̃` lies in
`UnitaryGroup.ofForm (AlgHom.id F F) (gram b n F)`, `Wᵀ J W = J` for the Gram matrix `J`
(`UnitaryGroup.mem_ofForm_iff`). Split on the family `b`. The frame reads `x̃` as `W` itself, so
the hypothesis on `x` says that `W` is the Tits matrix: `W_{kl} = coeff l` if `row l = k` and
`0` otherwise. The coefficients have the form `± 2^{e(row j) − e(j)}` (`tits_coeff_sp`,
`tits_coeff_oddSO` in `SplitBCRootConjugation`). Hence `exists_conj_rootVector` gives a
permutation `σ` of `roots b n` and signs `ε_q = ±1` with `W X_q W' = ε_q X_{σ q}`.

Multiplication by `ε_q` preserves the Haar measure `μF`: for `ε_q = 1` it is the identity, and
for `ε_q = −1` it is negation, which preserves `μF` because a regular Haar measure on a
commutative locally compact group is invariant under inversion
(`Measure.measurePreserving_neg`, through the instance
`IsAddHaarMeasure.isNegInvariant_of_regular`). The factors of `splitBCArthurMeasure` are all
`1`, so `c (σ q) = c q`. The measurability hypothesis is `measurable_cosetOf_expMat`, applied to
the closed subgroup `Q'.N` (`LeviParabolic.closed`). Here `F` is second countable
(`LocalFieldTopology.secondCountableTopology`), and so is `G`, as a subspace of `GL_N(F)`
(`LocalFieldTopology.generalLinear_secondCountableTopology`). `G` is locally compact, as a
closed subgroup of `GL_N(F)`. The general transport theorem `arthurMeasure_lintegral_conj`
(`ArthurMeasureConjugation`) then gives the equality of the integrals.
