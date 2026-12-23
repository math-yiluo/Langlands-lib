# Rigid classes of `SL₂` with trivial restriction to `u`

Module: `Langlands.Endoscopy.Rigid.SL2PairingCohomology`, namespace `Langlands.Endoscopy.Rigid`.

A class in `H¹(u → W, Z → G)` (T. Kaletha, *Rigid inner forms of real and p-adic groups*,
Ann. of Math. 184 (2016), §3) whose restriction to `u` is trivial is inflated from a locally
constant cocycle of `Γ = Gal(K/F)`; when every such cocycle is a coboundary, as for `G ≅ SL_n`
by Hilbert 90, the class is trivial. The restrictions to `u` of the cocycle of a rigid inner
twist and of Kaletha's invariant `inv(δ, δ')` (§5.1) are trivial together. Used by
`Langlands.Endoscopy.Rigid.SL2FactorProof`.

## General rigid cocycles

For a group `G` with an action of `Γ` and a subgroup `Z`:

- `rigidH1_mk_eq_trivial_of_restrictCocycle_eq_one`: if every locally constant `1`-cocycle
  `Γ → G` is a coboundary and `res_u z = 1`, then `[z]` is the trivial class. Proof: choose a
  continuous section `s` of `W → Γ` (`Global.LocalSection.nonempty`); since `z` is trivial on
  `u = ker(W → Γ)`, `z(w) = z(s(proj w))` (the cocycle identity with `w = s(proj w) · x`,
  `x ∈ u`), so `c = z ∘ s` is a locally constant cocycle of `Γ`, `c(σ) = a σ(a)⁻¹`, and `a`
  makes `z` cohomologous to `1`.
- `restrictCocycle_eq_one_iff_of_rel`: cohomologous rigid cocycles have conjugate, hence
  simultaneously trivial, restrictions to `u` (elements of `u` act trivially).
- `restrictCocycle_eq_one_of_rigidH1_mk_eq_trivial`: the restriction of a cocycle of the
  trivial class is trivial.
- `restrictCocycle_mapRigidCocycle_eq_one_iff`: for an injective equivariant homomorphism `f`,
  `res_u (f ∘ z) = 1` iff `res_u z = 1`.

## The invariant

- `restrictCocycle_invariantCocycle_eq_one_iff`: the cocycle `w ↦ g⁻¹ z(w) w(g)` of
  `invariantCocycle` has trivial restriction to `u` iff the cocycle `z` of the rigid inner twist
  does (the restriction is conjugated by `g`, since `u` maps to `1` in `Γ`).
- `restrictCocycle_eq_one_iff_of_map_eq_invariant`: if an injective equivariant
  `κ : A → G(K)_δ` carries `[z_c]` to `invariant hz hsurj d`, then `res_u z_c = 1` iff
  `res_u t.cocycle = 1` (the image of `z_c` is cohomologous to the invariant cocycle in the
  centralizer).

## `SL_n`

- `specialLinearPointsEquiv`: for `φ : G ≅ SL_n` over `F`, the group isomorphism
  `G(K) ≃ SL_n(K)` (`SpecialLinear.affinePointsEquiv` after `φ`), and
  `specialLinearPointsEquiv_smul`: it carries the Galois action on `G(K)` to the action on
  matrix entries (`Corepresented.affinePointsEquiv_naturality`).
- `exists_coboundary_of_iso_specialLinear`: for `G ≅ SL_n` (`n` nonempty), every locally
  constant `1`-cocycle `Γ → G(K)` is a coboundary, by transport of
  `Langlands.LinearAlgebra.SpecialLinearGalois.exists_coboundary`.
