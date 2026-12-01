# Clozel's involution as a semilinear map over the CM field

The Library defines Clozel's involution of the division group,
`Langlands.Shimura.HarrisClozel.divisionAdelicInvolution D` (module
`Langlands.Shimura.Unitary.HarrisClozelInvolutionStabilityStatement`), as
`x ↦ σ(x)⁻¹`, where `σ` is the second-kind involution of
`D : CentralSimpleUnitaryData E₀ E A n` extended `𝔸_{E₀}`-linearly to
`𝔸_{E₀} ⊗_{E₀} A` and transported to `𝔸_E ⊗_E A`. This module rewrites it as
an instance of the construction of the module
`Langlands.GroupScheme.FiniteAlgebraSemilinearInvolution`, over `E` and the
conjugation of the adeles of `E`. That form exhibits its local components
and its continuity.

## Declarations

Throughout, `E/E₀` is a quadratic extension of a totally real number field by
a totally complex one and `cmConjugation E₀ E` is its complex conjugation
(module `Langlands.Shimura.Unitary.CMData`).

- `semilinearInvolution D : SemilinearInvolution E A` has `conj` the
  conjugation `cmConjugation E₀ E` and underlying map `D.involution`. It is
  `conj`-semilinear over `E`: for `e : E`,
  `σ(e a) = σ(a) σ(e) = σ(e) σ(a) = c(e) σ(a)`, using that `σ` reverses
  products, restricts to `c` on the centre `E` (`D.onCenter`), and that
  scalars are central.
- `adelesConj E₀ E : 𝔸_E ≃+* 𝔸_E` is the adelic map
  `adeleEquiv` of `cmConjugation E₀ E`. `isConjCompatible_adelesConj` says
  it is compatible: on the diagonal copy of `E` it is `c`.
  `adelesConj_adeleInclusion` says it fixes the image of `𝔸_{E₀}` (adelic
  Galois descent, `IdeleGaloisDescentProof.adeleEquiv_adeleInclusion`).
- `divisionTensorAdelesEquiv E₀ E A : 𝔸_{E₀} ⊗_{E₀} A ≃ₐ[E₀] 𝔸_E ⊗_E A` is
  the comparison built from the balanced tensor identifications and the
  canonical isomorphism `E ⊗_{E₀} 𝔸_{E₀} ≃ 𝔸_E`
  (`numberFieldAdeleTensorEquiv`). It is the same composite as the private
  comparison used in the definition of `divisionAdelicInvolution`, written
  here as a public definition. `divisionTensorAdelesEquiv_tmul` gives
  `x ⊗ a ↦ ι(x) ⊗ a`, with `ι : 𝔸_{E₀} → 𝔸_E` the adelic inclusion.
- `divisionTensorAdelesEquiv_baseChange`: the comparison carries the
  `𝔸_{E₀}`-linear extension of `σ` to the semilinear tensor map
  `y ⊗ a ↦ c̄(y) ⊗ σ a` over `E`, with `c̄ = adelesConj E₀ E`. On
  `x ⊗ a` both sides are `ι(x) ⊗ σ(a)`, since `c̄` fixes `ι(x)`.
- `divisionAdelicInvolution_apply` and `divisionAdelicInvolution_eq`: when
  `A` is finite-dimensional over `E`,

  `divisionAdelicInvolution D = (semilinearInvolution D).pointsEquiv (Module.finBasis E A) (adelesConj E₀ E) _`.

  Both sides send a point with unit `u` of `𝔸_E ⊗_E A` to the point with unit
  `Ψ(u⁻¹)`, `Ψ` the semilinear tensor map; this follows from the previous
  item.

## Origin

Clozel 1991, §3.1, Corollary 3.4 (p. 108) uses the automorphism of `D^×(𝔸)`
given by the action of the nontrivial element of `Gal(E/E₀)` attached to the
unitary form; this module identifies the Library's definition with that
semilinear description.
