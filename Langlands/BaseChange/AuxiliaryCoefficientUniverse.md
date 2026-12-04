# Supercuspidal coefficients in every carrier universe

The span `supercuspidalMatrixCoefficientSpan.{u, uV} K n` of
`Langlands.BaseChange.CyclicInductionAuxiliaryMatchingStatement` uses
supercuspidal representations whose carriers lie in a prescribed universe
`uV`. The representations built by compact induction in
`Langlands.BaseChange.AuxiliarySupercuspidalCoefficient` have carriers in the
universe `u` of the field. This module moves their coefficients to any
carrier universe.

## Statements

* `exists_smoothDual_matrixCoefficient_eq`: for an equivalence `e` from a
  representation `ρ` to a representation `σ` of a topological group `G`, a
  smooth functional `ℓ` for `ρ` and a vector `w`, there is a smooth
  functional `ℓ'` for `σ` with `g ↦ ℓ'(σ(g) e(w))` equal to
  `g ↦ ℓ(ρ(g) w)`.
* `mem_supercuspidalMatrixCoefficientSpan`: for an actual p-adic field `F`
  (with its canonical topology), a function on `GL_N(F)` satisfying
  `ResidueRigidity.IsSupercuspidalCoefficient` lies in
  `supercuspidalMatrixCoefficientSpan.{u, uV} F N` for every carrier
  universe `uV`.
* `span_isSupercuspidalCoefficient_le`: the same for the complex span of
  such functions.

## Proof

1. Put `ℓ' = ℓ ∘ e⁻¹`. If `ℓ` is fixed by the contragredient action of an
   open subgroup `M`, then for `k ∈ M`,
   `ℓ'(σ(k⁻¹) x) = ℓ(ρ(k⁻¹) e⁻¹(x)) = ℓ(e⁻¹(x))`, since `e⁻¹` intertwines `σ`
   and `ρ`; so `ℓ'` is smooth. Similarly
   `ℓ'(σ(g) e(w)) = ℓ(ρ(g) e⁻¹(e(w))) = ℓ(ρ(g) w)`.
2. Given an irreducible smooth supercuspidal `ρ`, the Library theorem
   `padicIrreducibleSmoothSmallRealization` gives an irreducible smooth `σ`
   with carrier in the universe `uV` and an equivalence `ρ ≃ σ`.
   Supercuspidality passes to `σ` by
   `GeneralLinear.isSupercuspidal_of_equiv`, and step 1 moves the
   coefficient to `σ`.

The topology on `F` used here is `F.canonicalTopologicalData.topology`, the
topology used in the Library statement.
