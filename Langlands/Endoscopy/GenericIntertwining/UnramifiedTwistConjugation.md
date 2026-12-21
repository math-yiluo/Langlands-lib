# Unramified twists under Weyl lifts

This module proves that transporting a representation along a Weyl lift commutes with
unramified twisting. For `x : Lift D E` with representative `x̃ = x.rep`, the transported
representation `x.act π` of `E.M` is `π ∘ (m' ↦ x̃⁻¹ m' x̃)` on the same space
(module [Models](Models.md)), and `unramifiedTwist π H q s` is the twist
`π_s(m) = q^{-∑_i s_i H(m)_i} π(m)` (module [UnramifiedTwist](UnramifiedTwist.md)).
Mathematically, the conjugate of the twist `π ⊗ χ` is the twist of the conjugate of `π` by the
conjugate of `χ`. Here the conjugate character is the character of the transported block
valuation `H ∘ (m' ↦ x̃⁻¹ m' x̃)`. This is the form in which conjugation of a family of
twists `s ↦ π_s` enters Arthur's conjugation property of normalized intertwining operators
(J. Arthur, *The endoscopic classification of representations: orthogonal and symplectic
groups*, AMS Colloquium Publications 61 (2013), §2.3, (2.3.8)).

## Results

- `unramifiedCharacter_comp`: for a homomorphism `f : M' →* M`,
  `unramifiedCharacter (H.comp f) q s = (unramifiedCharacter H q s).comp f`.
- `unramifiedTwist_comp`: `(unramifiedTwist π H q s).comp f =
  unramifiedTwist (π.comp f) (H.comp f) q s`.
- `Lift.act_unramifiedTwist`: `x.act (unramifiedTwist π H q s) =
  unramifiedTwist (x.act π) (H.comp x.levi.symm.toMonoidHom) q s`.
- `Lift.act_comp_unramifiedTwist`: the same for the whole family,
  `(fun s => x.act (unramifiedTwist π H q s)) =
  unramifiedTwist (x.act π) (H.comp x.levi.symm.toMonoidHom) q`.
- `Lift.comp_levi_symm_apply`: the transported block valuation at `m' ∈ E.M` is
  `H (x.levi.symm m')`.
- `Lift.levi_symm_apply_coe`: the element `x.levi.symm m'` of `D.M` is `x̃⁻¹ m' x̃` in `G`.

## Proofs

The first four hold by definition (`rfl`). A twist `Langlands.twist χ π` acts by
`g ↦ χ(g) • π(g)`, and both sides of each equation unfold to the same function.
`Lift.comp_levi_symm_apply` is likewise definitional. For `Lift.levi_symm_apply_coe`, the
equivalence `x.levi` is conjugation `m ↦ x̃ m x̃⁻¹` by definition. Applying it to
`x.levi.symm m'` gives `m'`, so `x̃ (x.levi.symm m') x̃⁻¹ = m'` in `G`, and the `group` tactic
solves for `x.levi.symm m'`.
