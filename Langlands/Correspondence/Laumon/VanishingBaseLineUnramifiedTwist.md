# The unramified twist at a rational point from a system of twists

The module `Langlands.Correspondence.Laumon.VanishingBaseLineUnramifiedTwist` proves
`IsChartUnramifiedTwist` (module `Langlands.Correspondence.Laumon.LocalFourierBaseChange`) for a
functorial and equivariant system `S` of maps on the vanishing cycles of a chart over the end
trait of a finite field, with a system `θ` of twists by complexes from `Spec k`
(`IsVanishingBaseLineSystem`), assuming `UnramifiedStrictLineStatement` (module
`Langlands.Correspondence.Laumon.VanishingBaseLineReductionStatement`). Notation is that of that
module.

## Stalk lemmas

- `pointStalkAction_comp`: the stalk action `pointStalkAction` of maps `act σ ≫ e σ`, for
  endomorphisms `e σ` of the complex, is the stalk action of `act` followed by the stalk map
  `pointComplexMap (Lx^* (e σ))`. Proof: the semilinear transport of `pointStalkAction` ends with
  `Lx^*(act σ)` (`pointStalkSemilinearTransport_eq`), and the adjunction bijection is natural in its
  target (`Adjunction.homEquiv_naturality_right`).
- `rationalPointStalkAction_map_eq`: if `h : C ⟶ C'` satisfies
  `act σ ≫ h = L(s_σ)^* h ≫ act' σ ≫ e σ`, then at the lift of a rational point
  `rationalPointStalkAction C act σ ≫ P h = P h ≫ rationalPointStalkAction C' act' σ ≫ P (e σ)`,
  where `P` is the stalk map. Proof: `pointStalkAction_naturality`
  (`Langlands.Correspondence.Laumon.VanishingStalkFromNearby`) for the maps `act' ≫ e`, then
  `pointStalkAction_comp`.
- `isTwistedIntertwining_of_comp`: if `a ≫ e = e ≫ b ≫ s` and `H s` multiplies every element by
  `c`, then `H e` intertwines `H a` with `H b` up to `c` (`IsTwistedIntertwining`), for a functor
  `H` to modules.

## The twist

- `isTwistedIntertwining_baseLineTrivialization`: for `S`, `θ` as in
  `act_comp_map_baseLineTrivialization` (module `VanishingBaseLineTwistSquare`), a rational point
  `x₀`, `σ`, a degree `n` and a scalar `c` by which the stalk map of
  `ρ⁻¹ ≫ Φ(B) ◁ specialBaseLineActionScalar ≫ ρ` acts on the `n`-th stalk cohomology, the stalk map of
  `S.map (κ ≫ strictBaseLineTrivialization B t)` intertwines the actions of `σ` on the `n`-th stalk
  cohomology of `Φ(B')` and `Φ(B)` up to `c`. It combines `act_comp_map_baseLineTrivialization`,
  `rationalPointStalkAction_map_eq` and `isTwistedIntertwining_of_comp`.
- `isChartUnramifiedTwist_of`: under `UnramifiedStrictLineStatement`, for a functorial and
  equivariant `S` with a system of twists `θ`, every rational point `x₀` and every family
  `κ i : B' i ≅ B i ⊗ L|_X`, `IsChartUnramifiedTwist ℓ f χ S x₀ hx₀ B B' κ` holds. The
  unramified line complex is dualizable and its pullback to the strict chart is trivial
  (clauses 1 and 2 of the premise), so `IsVanishingBaseLineSystem` gives twists of `B i`
  compatible with trivializations. For a trivialization `t`, the map of stalk complexes is
  invertible because `S.map` of an isomorphism is one (`VanishingCyclesMaps.isIso_map`). The
  intertwining with the scalar `χ(σ')` is `isTwistedIntertwining_baseLineTrivialization` for
  `σ = completionRestriction k σ'`, with the scalar given by clause 3 of the premise.
