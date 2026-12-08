# Smooth induction across group and module isomorphisms

This module is an internal tool. It transports smooth induction, Haar moduli of
closed semidirect decompositions and normalized parabolic induction along an
isomorphism of topological groups together with an isomorphism of the inducing
modules. The groups and the modules may lie in different universes; the
transport results of `Langlands.Representation.Aubert.General.GroupTransport`
take both groups in one universe. The statements are formal consequences of the definitions in
`Langlands.Representation.Induction.ClosedSemidirect` and its imports; no source
is cited for them.

## Smooth induction

Let `θ : H ≃ₜ* G` be an isomorphism of topological groups, `P ≤ G` and `Q ≤ H`
subgroups, `e : Q ≃* P` with `e q = θ q` in `G`, and `σ`, `τ` representations of
`P` on `V` and of `Q` on `W`. A linear isomorphism `L : W ≃ₗ[R] V` with
`σ (e q) (L w) = L (τ q w)` is a `Q`-equivariant identification of the inducing
modules.

- `Induction.transportSmoothFunctionEquiv` sends a smooth `P`-covariant function `f`
  on `G` to `x ↦ L⁻¹ (f (θ x))` on `H`. Covariance follows from the
  intertwining hypothesis, and an open right stabilizer of `f` pulls back along
  the homeomorphism `θ` to an open right stabilizer of the new function.
- `Induction.transportSmoothInducedEquiv` is the resulting isomorphism of
  representations of `H` between the smooth induction of `σ`, made an `H`-action
  through `θ`, and the smooth induction of `τ`; its inverse is
  `h ↦ (x ↦ L (h (θ⁻¹ x)))`. The evaluation formulas
  `transportSmoothInducedEquiv_eval` and `transportSmoothInducedEquiv_symm_eval`
  hold by definition.

## Closed semidirect triples

- `ClosedSemidirect.transportSubgroupEquiv θ h`: for `θ : G ≃ₜ* H` and subgroups
  `A ≤ G`, `B ≤ H` with `x ∈ A ↔ θ x ∈ B`, the restriction of `θ` is an
  isomorphism of topological groups `A ≃ₜ* B`.
- `ClosedSemidirect.closedRestrictCharacter_transport`: if `θ` matches closed
  subgroups `U ↔ U'` and `M ↔ M'`, where `M` normalizes `U` and `M'` normalizes
  `U'`, the Haar modulus of conjugation by `θ m` on `U'` equals that of `m` on
  `U`. The conjugation automorphism of `U` by `m` is the conjugate of the one of
  `U'` by `θ m` under the restriction `U ≃ₜ* U'`, and the Haar character of a
  continuous automorphism is invariant under such conjugation
  (`Aubert.General.mulEquivHaarChar_trans_symm`).

For two closed semidirect triples `T` (in `G`) and `T'` (in `H`) whose Levi
subgroups, radicals and parabolic subgroups correspond under `θ : G ≃ₜ* H`:

- `Triple.projection_transport`: the projections `P → M` and `P' → M'`
  correspond, checked on the products `u * m`, which exhaust `P`.
- `Triple.trivialRadicalCharacter_inflation`: the inflation to `P` of the trivial
  radical character is trivial.
- `Triple.halfModulus_transport`: the half moduli correspond, since the Haar
  moduli do.
- `Triple.trivialNormalizedInductionTransport`: for smooth representations `A`
  of `T.M` and `A'` of `T'.M` and a linear isomorphism `L : A ≃ₗ[ℂ] A'` with
  `L (A m v) = A' (θ m) (L v)`, normalized induction of `A'` with the trivial
  radical character, made a `G`-action through `θ`, is isomorphic to normalized
  induction of `A`. It is `Induction.transportSmoothInducedEquiv` applied to the
  inducing representations `p ↦ δ_P(p)^{1/2} A(p)` and `p' ↦ δ_{P'}(p')^{1/2} A'(p')`,
  which `L` intertwines by the three lemmas above. Its evaluation formula
  `trivialNormalizedInductionTransport_eval` holds by definition: the image of
  `f` is `x ↦ L⁻¹ (f (θ x))`.
