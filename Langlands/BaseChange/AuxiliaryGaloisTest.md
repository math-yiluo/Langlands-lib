# Galois sums of tests on `GL_m(E)`

Let `E` be a topological field with an algebra structure over a field `F`, and
assume the group `Aut_F(E)` is finite. For weights `w_τ ∈ ℂ` and a function `f₁` on
`GL_m(E)`, the Galois sum is the function `f(h) = Σ_τ w_τ f₁(τ h)`. Here `τ` acts
entrywise (`entrywiseAut τ m`). The test on `GL_m(E)` in
`AuxiliaryMatchingInput.galoisSum` has this form. This module transfers properties from
`f₁` to `f`. These are the properties required of the test on `GL_m(E)` in
Henniart–Herb, *Automorphic induction for GL(n)*, Theorem 7.9 (printed p. 172). The
source's test is displayed in Appendix A.2 (printed p. 186), with a single cutoff on the
union of the Galois windows; the Galois sum used here is a variant, described in
`Langlands.BaseChange.AuxiliaryMatchingAssembly`.

## Statements

* `isRegularElliptic_conj_iff`: `a b a⁻¹` is regular elliptic exactly when `b` is.
* `isLocallyConstant_galoisSum`: if every `entrywiseAut τ m` is continuous and `f₁` is
  locally constant, so is `f`.
* `galoisSum_fieldScalar_mul`: if `f₁(c g) = χ(c) f₁(g)` for the scalars `c ∈ Fˣ`
  (`fieldScalar m c`), then `f(c g) = χ(c) f(g)`.
* `isRegularElliptic_of_galoisSum_ne_zero`: for an `F`-basis `b` of `E`, suppose the
  restriction `restrictionEmbedding b m h` is regular elliptic wherever `f₁(h) ≠ 0`.
  Then the same holds wherever `f(h) ≠ 0`.
* `isCompact_quotientSupport_galoisSum`: assume `GL_m(E)` is a topological group and
  every `entrywiseAut τ m` is continuous. Assume `f₁` vanishes outside
  `x₀ Fˣ U` for some `x₀` and some compact set `U`. Assume `f` is locally constant and
  satisfies `f(c g) = χ(c) f(g)` for the scalars `c ∈ Fˣ` with `χ(c) ≠ 0`. Then the
  image of the support of `f` in the quotient by the scalars of `Fˣ`
  (`Hecke.CentralCharacterTest.quotientSupport`) is compact.
* `galoisSum_mem_span`: if every `entrywiseAut τ m` is continuous and `f₁` lies in the
  complex span of the supercuspidal coefficients (`IsSupercuspidalCoefficient`), so
  does `f`.

## Proof

* `isRegularElliptic_conj_iff`: conjugate matrices have the same characteristic
  polynomial (`Matrix.charpoly_units_conj`).
* Local constancy: each summand is `f₁` composed with a continuous map, then multiplied
  by a constant. A finite sum of locally constant functions is locally constant.
* Scalars: `entrywiseAut τ m` is multiplicative and fixes the scalars of `Fˣ`
  (`entrywiseAut_fieldScalar`).
* Regular ellipticity: if `f(h) ≠ 0`, then some summand is nonzero, so
  `ι(τ h)` is regular elliptic. By `restrictionEmbedding_entrywiseAut_galoisMatrixHom`,
  `ι(τ h) = s_τ ι(h) s_τ⁻¹` with `s_τ` the Galois matrix, so `ι(h)` is regular
  elliptic.
* Compactness: if `f(h) ≠ 0`, then `f₁(τ h) ≠ 0` for some `τ`. So
  `τ h = x₀ c k` with `c ∈ Fˣ` and `k ∈ U`. Scalars are central and fixed by `τ⁻¹`,
  so `h = τ⁻¹(x₀ k) c`, and `h` has the same image in the quotient as `τ⁻¹(x₀ k)`. The
  projected support therefore lies in the finite union over `τ` of the images of `U`
  under the continuous maps `k ↦ τ⁻¹(x₀ k)` followed by the quotient map, which is
  compact. The projected support is also closed. The support of `f` is clopen since `f`
  is locally constant. It is saturated, because `f(c g) = χ(c) f(g)` with
  `χ(c) ≠ 0`. So it is the preimage of the projected support, and the quotient map is
  a quotient map. A closed subset of a compact set is compact.
* Span: precomposition with `entrywiseAut τ m` is linear. It maps supercuspidal
  coefficients to supercuspidal coefficients (`isSupercuspidalCoefficient_comp`). Its
  inverse is `entrywiseAut τ⁻¹ m`, and it preserves the unipotent radicals of the
  standard parabolic subgroups (`entrywiseAut_mem_unipotentSubgroup_iff`). So it maps
  the span into itself. `f` is a linear combination of such compositions.
