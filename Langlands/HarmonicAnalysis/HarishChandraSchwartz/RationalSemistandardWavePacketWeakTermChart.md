# The regularized Weyl fiber from clearing presentations

The density-free Weyl coefficient `commonLeviRegularizedWeakIntertwiningTerm`
(module `RationalSemistandardWavePacketWeakIntertwiningTerm`) is the
regularized Weyl fiber `regularizedWeakIntertwiningFiber C n A hi v m ε` at a
representative `A` of the orbit point. In Waldspurger, *La formule de
Plancherel pour les groupes p-adiques (d'après Harish-Chandra)*, VI.4.1(ii),
printed pp. 312–313 (`waldspurger-2003-plancherel`), the intertwining
operators near a point of the orbit are multiplied by root factors that make
them holomorphic, and the vectors are read in coordinates attached to the base
representative. This module writes the regularized Weyl fiber in that form.

## Setting

`n` is a compact lift of a Weyl transporter from the component `t` to the
index `q`, `nbar = oppositeLift C n` the compact lift of the opposite
comparison to the opposite index `qbar`, `gb` its point of the compact
subgroup, and `χgb` the conjugated anchor cocharacter. `DynGb A` is the
conjugated inducing object of a representative `A`, `A₀b` that of the base
representative, `P₁b` the target parabolic presentation of the opposite
comparison and `P'` the target parabolic presentation of the comparison.
`zεb ε` is the regularized operator parameter: the conjugated trivial unitary
parameter times the regularizing modulus power `modulusParameter … ε`.
`mχb m` is the point `m` of the Levi of `q`, seen in the dynamic Levi of
`χgb`. `γ` is the real constant `SourceConstants.gammaReal`.

## Statements

- `regularizedWeakIntertwiningFiber_eq_opposite`: the regularized Weyl fiber
  of `A` is

  ```text
  γ⁻¹ · oppositeCoefficient_{P₁b → P'}(DynGb A, zgb 1, zεb ε, comparedOppositeValue C n A v, mχb m).
  ```

  This holds by definition: the compact lift point of `n` used in the
  definition and the point `gb` of `nbar` are definitionally equal.

- `regularizedWeakIntertwiningFiber_eq_cleared`: let `A` be a representative
  with an isomorphism `e` from the literal twist `Az (zsb z)` of the target
  coordinate `z`, and `Etw` an identification of the twists of the conjugated
  inducing objects by the trivial unitary parameter. Let `τ` be the
  conjugated unitary parameter of the twist (`τb z`) and `W(z)` the base
  target chart of the target compact picture of the opposite comparison of
  `v` at the literal twist (`Wvec z`). Let `c₀ · num = den · N₀` and
  `c₁ · num = den · N₁` be clearing presentations
  (`UnramifiedOperatorFamily.IsClearing`) of full-domain continuations of the
  compact integrals from `P₁b` to `P'` on `A₀b` and on its smooth dual, with
  nonempty open subsets of their domains, `c₀`, `c₁` nonzero and `N₀`, `N₁`
  polynomial. If `c₀(τ zεb ε) ≠ 0` and `c₁(τ⁻¹ (zgb 1)⁻¹) ≠ 0`, then

  ```text
  fiber(A, ε) = γ⁻¹ · τ(mχb m) · (c₀(τ zεb ε) · c₁(τ⁻¹ (zgb 1)⁻¹))⁻¹
                 · coefficient at mχb m of (N₀(τ zεb ε) ⊗ N₁(τ⁻¹ (zgb 1)⁻¹)) W(z).
  ```

  (In Lean the scalar is written as the product `c₀(τ zεb ε)⁻¹ · c₁(τ⁻¹ (zgb 1)⁻¹)⁻¹` of
  the two reciprocals.)

  Proof: rewrite the fiber with `regularizedWeakIntertwiningFiber_eq_opposite`,
  compute the compact chart of the compared opposite value with
  `unitaryChart_comparedOppositeValue` (module
  `RationalSemistandardWavePacketWeakTermVector`), and apply
  `oppositeCoefficient_eq_of_unitaryChart` (module
  `RationalSemistandardWavePacketWeakClearedOperator`).
