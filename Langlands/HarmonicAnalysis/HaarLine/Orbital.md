# Orbital integrals in the line of quotient measures, and `HaarFrame`

This module applies the quotient line `Mes G ⊗ Mes(H)^*` of
`Langlands.HarmonicAnalysis.HaarLine.Quotient` to local orbital integrals. An orbital integral
integrates over the centralizer quotient `H \ G` against a quotient measure compatible with a
Haar measure on the ambient group `G` and a Haar measure on the centralizer `H`. The module
proves how it changes when either measure changes, reads it as one functional on the
quotient line that depends on no choice of Haar measures, and proves the coordinate
cancellation. The last section compares the line `Mes G` with the Library's
`Langlands.Endoscopy.SimultaneousTransfer.HaarFrame` and `Tests.withMeasure`.

All declarations are in `Langlands.HarmonicAnalysis.HaarLine`.

## Source

Mœglin and Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1 (2016).
I.2.4 (p. 35): `Mes(G(F))` is the complex line carried by a Haar measure on `G(F)`, and
transfer is a choice-free map `I(G̃(F), ω) ⊗ Mes(G(F)) → SI(G̃'(F)) ⊗ Mes(G'(F))`. V.1.3
(pp. 474–475): the weighted orbital integral `I(γ, f)` is defined for
`γ ∈ D_orb(M̃(R)) ⊗ Mes(M(R))^*` and `f ∈ C_c^∞(G̃(R)) ⊗ Mes(G(R))`. For the orbital integral
of an element with centralizer `G_γ`, the measure on `G_γ \ G` is the quotient of a measure on
`G` by a measure on `G_γ`, so the orbital integral pairs naturally with
`Mes(G) ⊗ Mes(G_γ)^*`. This module proves this for the orbital integrals of the Library.

## Setting

`G` is a topological group, locally compact and second countable, with its Borel
σ-algebra; `B : TwistedSpace G X` is a twisted space and `p : X` a point. The quotient
`H \ G` carries the measurable space and Borel structure that the Library's
`Langlands.Endoscopy.TwistedSpace` attaches to it. Two orbital integrals of the Library
appear:

- `B.orbitalIntegral p ν f = ∫_{H\G} f(g⁻¹ · p · g) dν(H g)` for the full centralizer
  `H = B.centralizer p`, where `g⁻¹ · p · g = B.conj g p` is the twisted conjugate;
- `orbital B p h m ω f = ∫ weightedOrbit B p h ω f dm.ν` (in
  `Langlands.Endoscopy.SimultaneousTransfer.Centralizer`), for a subgroup `H` of the
  centralizer (`h : H ≤ B.centralizer p`), a character `ω`, and an orbit measure
  `m : OrbitMeasure dg H`: a proof that `H` is closed, a right invariant Haar measure `m.dh`
  on `H` and a quotient measure `m.ν` compatible with `(dg, m.dh)`.

Write `c(μ', μ) = haarScalarFactor μ' μ` for the factor with `μ' = c(μ', μ) μ`. As in the
quotient module, the Haar measures on the centralizer are assumed right invariant, as
explicit instance hypotheses or through `OrbitMeasure`.

## Results

- **`orbitalIntegral_haar_change`**: if `H = B.centralizer p` is closed, `ν` is compatible
  with `(μG, μH)` and `ν'` with `(μG', μH')`, then for every `f`,
  `B.orbitalIntegral p ν' f = (c(μG', μG) / c(μH', μH)) · B.orbitalIntegral p ν f`.
  `orbitalIntegral_ambient_change` (only the measure on `G` changes) gives the factor
  `c(μG', μG)`; `orbitalIntegral_centralizer_change` (only the measure on `H` changes) gives
  the factor `c(μH', μH)⁻¹`.
- **`orbital_haar_change`**: for orbit measures `m` for `dg` and `m'` for `dg'`,
  `orbital B p h m' ω f = (c(dg', dg) / c(m'.dh, m.dh)) · orbital B p h m ω f`.
- **`orbitalLine B p h m ω f : Module.Dual ℂ (QuotLine G H)`**, the orbital integral as a
  functional on `Mes G ⊗ Mes(H)^*`: `quotIntegralOf dg m.dh m.ν` of the weighted orbit
  function. `orbitalLine_quotVec`: its value at `quotVec dg m.dh` is `orbital B p h m ω f`.
  **`orbitalLine_eq`**: it does not depend on `dg` or on `m`.
  `orbitalLine_quotVec_of`: read in `m`, its value at the quotient vector of another orbit
  measure `m'` is `orbital B p h m' ω f`.
- **`orbital_mul_quotCoord_eq`** (coordinate cancellation): for every `x` in the quotient
  line, `orbital B p h m' ω f · quotCoord dg' m'.dh x = orbital B p h m ω f · quotCoord dg m.dh x`.
  The factor of `orbital_haar_change` cancels against the transition law `quotCoord_eq_mul`.

Comparison with `HaarFrame` (a `HaarFrame` is a complex line `Line` with a coordinate
isomorphism `coord : Line ≃ₗ[ℂ] ℂ`, in which the chosen Haar measure has coordinate one; the
Library's `measureFrame` has `Line = ULift ℂ`):

- `haarFrame G μ : HaarFrame`, the line `Mes G` with the coordinate of the Haar measure `μ`;
  `haarFrame_coord_vec_self`: `μ` has coordinate one; `haarFrame_coord_eq_mul`: the
  coordinates of two such frames satisfy the transition law `coord_μ = c(μ', μ) · coord_μ'`.
- `toMeasureFrame μ : (haarFrame G μ).Line ≃ₗ[ℂ] measureFrame.Line` intertwines the
  coordinates (`measureFrame_coord_toMeasureFrame`) and sends `vec μ` to the unit
  (`measureFrame_coord_toMeasureFrame_vec`); `toMeasureFrame_eq_smul`:
  `toMeasureFrame μ x = c(μ', μ) • toMeasureFrame μ' x`.
- For a family of tests `A : Tests` whose frame line is identified with `Mes G` by
  `e : A.haar.Line ≃ₗ[ℂ] Mes G` so that `A.haar.coord = coord G μ ∘ e`:
  `withMeasure_eq_testCoord`, `A.withMeasure f y` is the test coordinate of `μ` applied to the
  pure tensor `[f] ⊗ e y` of `A.Q ⊗ Mes G`; `withMeasure_symm_vec`, the test `f` with the Haar
  measure `μ'`, `A.withMeasure f (e⁻¹ (vec μ'))`, is `c(μ', μ) • [f]`. So `Tests.withMeasure`,
  which works in a fixed trivialization of the measure line, is the coordinate expression of
  the choice-free tensor `[f] ⊗ vec μ'` of `Langlands.HarmonicAnalysis.HaarLine.Basic`.

## Proofs

The change laws are `IsCompatible.integral_haar_change` of the quotient module applied to
the orbit function, with `haarScalarFactor_self` for the one-sided versions; for `orbital`
the compatibility comes from the fields `closed` and `compat` of `OrbitMeasure`.
`orbitalLine_eq` is `quotIntegralOf_eq`, and the cancellation is `orbitalLine_eq` evaluated at
`x`. The frame statements unfold `haarFrame`, `measureFrame` and `Tests.withMeasure` and use
the transition laws `coord_eq_mul` and `coord_vec` of the basic module.
