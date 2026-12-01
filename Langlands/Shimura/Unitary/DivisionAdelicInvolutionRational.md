# Clozel's involution preserves `A_G G(E)`

Let `θ = divisionAdelicInvolution D` be Clozel's involution of `G(𝔸_E)`, where
`G = divisionGroup (E := E) (A := A)` is the unit group scheme of `A` over the
CM field `E` and `D : CentralSimpleUnitaryData E₀ E A n`. This module proves
the properties of `θ` needed to pull functions on the canonical quotient
`[G] = A_G G(E) \ G(𝔸_E)` back along it (module
`Langlands.Shimura.Unitary.CanonicalL2Automorphism`).

## Results

- `divisionAdelicInvolution_involutive`: `θ (θ x) = x`. In the definition,
  `θ` is conjugate to `u ↦ σ(u)⁻¹` on units of `𝔸_{E₀} ⊗_{E₀} A`, which is an
  involution because `σ` is.
- `continuous_divisionAdelicInvolution`: `θ` is continuous for the
  topology of `G(𝔸_E)`. By `divisionAdelicInvolution_eq` (module
  `Langlands.Shimura.Unitary.DivisionAdelicInvolutionSemilinear`) `θ` is a
  `pointsEquiv` for the conjugation of the adeles, which is continuous
  (`continuous_adeleEquiv`), so `continuous_pointsEquiv` applies.
- `divisionAdelicInvolutionContinuous`: `θ` as an automorphism `≃ₜ*` of the
  topological group `G(𝔸_E)`; its inverse is `θ` itself.
- `divisionAdelicInvolution_rational`: `θ` maps the principal rational point
  of `x ∈ G(E)` to the principal rational point of the image of `x` under the
  `pointsEquiv` of the conjugation `c` of `E` (`isConjCompatible_conj`). This
  is naturality of `pointsEquiv` (`affinePointMap_pointsEquiv`) for the
  diagonal embedding `E → 𝔸_E`, which intertwines `c` and the conjugation of
  the adeles.
- `adelesConj_positiveReal`: the conjugation of `𝔸_E` fixes the positive real
  ideles `PositiveRealIdeles.full E a`, as these come from `𝔸_{E₀}`
  (`AdeleGalois.adeleInclusion_positiveReal`).
- `divisionAdelicInvolution_of_mem_canonicalSubgroup`: if `A` is nonzero and
  every nonzero element of `A` is a unit, then `θ g = g⁻¹` for `g` in the
  split-centre subgroup `A_G = canonicalSubgroup E G`.
- `divisionAdelicInvolution_mem_canonicalRationalSubgroup` and its `_iff`
  form: under the same hypotheses, `θ x ∈ A_G G(E) ↔ x ∈ A_G G(E)`, where
  `A_G G(E) = canonicalRationalSubgroup E G`.

## Proof of `θ g = g⁻¹` on `A_G`

By `canonicalSubgroup_eq_imageSubgroup`, `g` is the image of a point `h` of
the canonical split torus `T ≅ 𝔾_m^J` of the centre whose coordinates `t_j`,
computed through a splitting, are positive real ideles (characterization
`PositiveRealTorus.mem_intrinsicSubgroup_iff` applied to the coordinate
characters). Let `u` be the unit of `𝔸_E ⊗_E A` corresponding to `g`. The
module `Langlands.GroupScheme.FiniteAlgebraDivisionSplitTorusCentral`
provides an exponent `m` and a nonzero element `y ∈ A` with
`(1 ⊗ y) u⁻¹ = c_m (1 ⊗ y)`, where `c_m = ∏_j t_j^{m_j}` is an idele
(`torusCoefficientElement_eigen_affine`, `exists_torusCoefficientElement_ne_zero`).
Since `A` is a division algebra, `y` and hence `1 ⊗ y` are units, so
`u⁻¹ = c_m ⊗ 1` is a scalar. Each `t_j` is fixed by the conjugation of the
adeles, hence so is `c_m`. The unit of `θ g` is `Ψ(u⁻¹)` with `Ψ` the
semilinear tensor map, and
`Ψ(c_m ⊗ 1) = c̄(c_m) ⊗ σ(1) = c_m ⊗ 1 = u⁻¹`, which is the unit of `g⁻¹`.

Given this, `θ` maps `A_G` into `A_G` (by inversion) and `G(E)` into `G(E)`
(by `divisionAdelicInvolution_rational`), so the comap of
`A_G G(E) = A_G ⊔ G(E)` under `θ` contains `A_G G(E)`. The converse inclusion
follows because `θ` is an involution.

## Origin

That the involution inverts the split centre and preserves rational points
is part of the expected argument for Clozel 1991, Corollary 3.4 (p. 108),
recorded in `HarrisClozelInvolutionStabilityStatement.md`: `θ` is an
involution preserving the rational points, the Haar measure and the positive
diagonal split centre, inverting each of its elements.
