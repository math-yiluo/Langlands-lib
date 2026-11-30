# Quotient jumps of a multipliable root and affine roots

Lean module: `Langlands.Geometry.Building.MultipliableRootQuotientJumps`.

Let `P : ParahoricBuildingData G` satisfy the apartment axioms (`P.SatisfiesApartmentAxioms`),
let `a` be a relative root with `2a` a relative root, and let `x` be a point of the apartment.
The main result, `exists_affineRoot_mul_mem`, says the following. Every
`g ∈ U_{a,x,t}` outside `U_{2a}(F)` has a multiple `g w`, `w ∈ U_{2a}(F)`, in an affine root group
`U_ψ` with derivative `a` and `ψ(x) ≥ t`. So the filtration of `U_a(F)/U_{2a}(F)` only jumps at
values of affine roots. This reflects KP Definition 6.3.4 (Kaletha–Prasad, *Bruhat–Tits Theory:
A New Approach* (2023), printed p. 218): an extended affine root `ψ` with derivative `a` is an
affine root iff `U_ψ ⊄ U_{ψ+} U_{2a}(F)`. The formulation and proof are internal to the Library.

## Affine root systems

Namespace `AffineRootSystem`, for a set `Ψ` of affine functions with
`IsAffineRootSystemWithRankZero Ψ`:

- `IsAffineRootSystemWithRankZero.finite_apply_mem_Icc`: only finitely many affine roots with a
  given derivative take values in a bounded interval at a point (`finite_bounded`).

The proof below also uses `IsAffineRootSystemWithRankZero.exists_le_apply` from the module
`Langlands.Geometry.Building.ParahoricNonnegativeRootGenerators`: the values at a point of the
affine roots with a given derivative are unbounded above.

## Building data

Namespace `ParahoricBuildingData`:

- `doubleRootGroupPoints_of_two_nsmul_mem`: if `2a` is a relative root, then
  `doubleRootGroupPoints P.i a = U_{2a}(F)`.
- `affineFunctional_mem_extendedAffineRoots`: if `g ∈ U_a(F)` has value `c ∈ ℝ` at `x`, the affine
  functional `ψ` with derivative `a` and value `c` at `x` is an extended affine root:
  `U_ψ ≠ U_{ψ+}`, since `g ∈ U_ψ` and `g ∉ U_{ψ+}`.
- `exists_affineRoot_mul_mem hP x α h2a hg hgW`: the main result. The apartment axioms `hP`
  make the affine roots and the extended affine roots affine root systems in the sense of
  `IsAffineRootSystemWithRankZero` and identify the derivatives of the affine roots with the
  relative roots (the fields `isAffineRootSystem_affineRoots`,
  `isAffineRootSystem_extendedAffineRoots` and `derivativeRoots_affineRoots` of
  `SatisfiesApartmentAxioms`). The relative root `α` makes both systems nonempty here: some affine
  root has derivative `α`, and every affine root is an extended affine root
  (`affineRoots_subset_extendedAffineRoots`).

## Proof of the main result

Let `t'` be the least value at `x`, at least `t`, of an affine root `ψ_s` with derivative `a`. It
exists by `exists_le_apply` and `finite_apply_mem_Icc`. It suffices to find `w ∈ U_{2a}(F)` with
`x_a(g w) ≥ t'`, since then `g w ∈ U_{ψ_s}`. Suppose not. The values `x_a(g w) ≥ t`, for
`w ∈ U_{2a}(F)`, are then real numbers below `t'`. They are values at `x` of extended affine
roots, so they form a finite set. Let `c_s = x_a(g w_s)` be the largest. The extended affine root
`ψ_c` with value `c_s` at `x` is not an affine root, since `t ≤ c_s < t'`. So
`U_{ψ_c} ⊆ U_{ψ_c+} U_{2a}(F)`. Writing `g w_s = g' w'` with `g' ∈ U_{ψ_c+}` and
`w' ∈ U_{2a}(F)` gives the element `g (w_s w'⁻¹) = g'`, whose value exceeds `c_s`. This
contradicts the maximality of `c_s`.
