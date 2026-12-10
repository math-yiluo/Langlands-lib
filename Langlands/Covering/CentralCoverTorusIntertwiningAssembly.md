# Smooth torus intertwining continuation from compact-finite sections

Let `π : E → G(𝔸)` be a finite central covering with rational lift `σ`, `P` and
`Q` parabolic subgroups with Levi data conjugate by a rational point `w`, `K` a
maximal compact subgroup in Iwasawa position for both, and
`M(w, λ)` the intertwining operator of
`Langlands.Covering.CentralCoverEisensteinSeries`. Fix split torus inducing data
`(H, χ)` for `P` and `(H', χ')` for `Q`.

This module is the analogue for `M(w, λ)` of
`Langlands.Covering.CentralCoverTorusEisensteinAssembly`. From

- for each smooth torus section `φ` for `(H, χ)`, a continuation `c₁(φ)` of
  `M(w, λ) φ` with its own domain `D₁(φ)`, locally a meromorphic family in
  spaces of uniform moderate growth without left invariance (the spaces
  `UniformGrowthFrechetSpace` for the trivial lift `1`), with center-finite
  values, and
- for the compact-finite torus sections, continuations with one common domain
  `D` and values among the smooth torus sections for `(H', χ')`
  (`CoverSmoothIntertwiningMeromorphicContinuationFor` of
  `Langlands.Covering.CentralCoverSmoothEisensteinStatements`),

it produces continuations for all smooth torus sections with the common domain
`D` and values among the smooth torus sections for `(H', χ')`.

## Averages

Here `B` is a compact subgroup of `E` with a finite measure and
`A_a u(x) = ∫_B a(k) u(xk) dk`.

- `coverRightCompactKernelAverage_leftMul`: `A_a` commutes with left
  translations, `A_a (u(y ·))(x) = A_a u (y x)`.
- `coverRightCompactKernelAverage_const_mul`: `A_a (z u) = z A_a u` for a
  constant `z`.
- `mem_coverSmoothTorusSections_of_forall_compactAverage`: let `ν` be a
  left-invariant probability measure on `B`, positive on open sets. A
  continuous, smooth, center-finite function `u` of moderate growth all of
  whose isotypic averages `A_τ u` (for the weights `isotypicWeight τ` of
  continuous matrix representations `τ` of `B`) are smooth torus sections is
  itself a smooth torus section. Left invariance under `Γ` and the
  equivariance `u(h g) = χ(h) δ^{1/2}(π h) u(g)` for `h ∈ H` (with the
  half-modulus power of the Iwasawa height) hold for the
  averages; since averaging commutes with left translation and constants, both
  sides of each identity have the same isotypic averages, hence are equal
  (`eq_of_continuous_of_forall_compactAverage_isotypicWeight_eq` of
  `Langlands.Covering.CentralCoverTorusEisensteinAssembly`).

## Assembly

- `coverRightCompactKernelAverage_intertwiningContinuation_eq_of_mem`: if
  `π(B) ⊆ K`, `c₁` continues `M(w, λ) φ` with local germs in spaces of uniform
  moderate growth and domain `D₁`, and `c₂` continues `M(w, λ) (A_a φ)` with
  domain `D₂`, then `A_a (c₁ λ) = c₂ λ` on `D₁ ∩ D₂`. The proof is that of
  `coverRightCompactKernelAverage_continuation_eq_of_mem`
  (`Langlands.Covering.CentralCoverTorusEisensteinExtension`), with the
  interchange of averaging and `M(w, λ)` in the regular region from
  `exists_regular_compactAverage_intertwiningOperator`
  (`Langlands.Covering.CentralCoverIntertwiningCompactAverage`).
- `exists_coverTorusIntertwiningContinuation`: the statement described above.

Proof. As in `exists_coverTorusEisensteinContinuation`, with
`B = π⁻¹(K∞)` and its normalized Haar measure. For `λ ∈ D` the value
`E'(φ)(λ)` is the unique continuous function whose isotypic averages are the
values `M₂(A_τ φ)(λ)` of the common-domain continuation; for `λ ∉ D` it is
`c₁(φ)(λ)`.

1. Local germs with domain `D` are obtained from those of `c₁(φ)` by
   `Langlands.Analysis.IsMeromorphicOn.exists_isMeromorphicOn_of_observations`,
   with the isotypic averages at points as separating continuous linear forms
   (`Langlands.Covering.CentralCoverUniformGrowthCompactObservation`) and the
   previous lemma to match the observations on `D₁(φ) ∩ D`. The germs also
   record that the isotypic averages of their values are the values
   `M₂(A_τ φ)(λ)`.
2. Agreement with `M(w, λ) φ` for sufficiently regular `λ`: outside `D` from
   `c₁(φ)`; in `D` by continuity of the germ and of `M(w, λ) φ(g)` in `λ`
   on the regular region (`exists_regular_compactAverage_intertwiningOperator`)
   and density of `D₁(φ)`.
3. Center-finiteness holds on `D₁(φ) ∩ D`, where `E'(φ) = c₁(φ)`, hence on all
   of `D` (`forall_isCenterFinite_of_frechetGerms` of
   `Langlands.Covering.CentralCoverTorusCenterFinite`, for the trivial lift).
4. At `λ ∈ D`, the value `E'(φ)(λ)` is the value of a germ, hence continuous,
   smooth and of moderate growth
   (`UniformGrowthFrechetSpace.isSmoothFunction_toFun`,
   `UniformGrowthFrechetSpace.hasModerateGrowth_toFun`), center-finite by
   step 3, and its isotypic averages `M₂(A_τ φ)(λ)` are smooth torus sections
   for `(H', χ')` because the `A_τ φ` are compact-finite torus sections
   (`coverRightCompactKernelAverage_mem_coverCompactFiniteTorusSections` of
   `Langlands.Covering.CentralCoverCompactAverageSmooth`). By
   `mem_coverSmoothTorusSections_of_forall_compactAverage` it is a smooth torus
   section for `(H', χ')`.
