# Compact support of the invariant integral

Module `Langlands.Representation.RealReductive.InvariantIntegralCompactSupport`.

## Main result

`RealReductiveGroup.hasCompactSupport_invariantIntegral`: let `R` have connected real points,
`𝔥` a θ-stable Cartan subalgebra with Cartan subgroup `H`, `P` a finite set of linear forms on
`𝔥` (for instance a positive system), `ν` any measure on `H\⁰G`, and `f : ⁰G → ℂ` with compact
support. Then Harish-Chandra's invariant integral `R.invariantIntegral 𝔥 P ν f` has compact
support on the ρ-cover `R.rhoCover 𝔥 P`.

This is clause (b) of `InvariantIntegralRegularityStatement` (Wallach 1988, 7.4.10, printed
p. 250); the Schwartz condition on `f` is not needed.

## Proof

Let `C ⊆ G` be the image of the support of `f`, and `K ⊆ H` the compact set of
`exists_isCompact_cartanSubgroup_of_conj_mem` (inner type follows from connected real points,
`connectedRealPointsInnerType`). For `h ∉ K` the orbit integrand `H x ↦ f(x⁻¹ h x)`
(`centralizingOrbitFunction`; `H` is commutative, `commute_of_mem_cartanSubgroup`) vanishes
identically, so `cartanOrbitalIntegral 𝔥 ν h f = 0` and `F_f(h, z) = 0`.

On the cover, `z² = ξ_{2ρ}(h)` (`rhoSquareCharacter`, continuous by
`continuous_rhoSquareCharacter` from `RhoCoverProduct`). For `h ∈ K` both `|ξ_{2ρ}(h)|` and `|ξ_{2ρ}(h)|⁻¹` are
bounded, so `|z|` lies in a closed annulus `a ≤ |z| ≤ b` with `a > 0`, which is compact in `ℂˣ`
(`isCompact_units_annulus`). The ρ-cover is closed in `H × ℂˣ` (`isClosed_rhoCover`), so the
points `(h, z)` of the cover with `h ∈ K` and `z` in the annulus form a compact set outside of
which `F_f` vanishes.

## Auxiliary results

- `norm_le_max_of_sq_le`: `|w|² ≤ M` implies `|w| ≤ max M 1`.
- `isCompact_units_annulus`, `continuous_rhoSquareCharacter`, `isClosed_rhoCover` as above.
