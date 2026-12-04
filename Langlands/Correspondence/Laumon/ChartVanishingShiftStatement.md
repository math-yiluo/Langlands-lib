# Shift comparison of the chosen vanishing cycles compatible with the arithmetic action

Module `Langlands.Correspondence.Laumon.ChartVanishingShiftStatement`. It states one proposition and
proves nothing.

## Statement

`ChartVanishingShiftStatement` asserts the following for every commutative condensed coefficient
ring `Λ`, every field `k`, every ring map `ι : A →+* endStrictRing k`, every strict chart
`f : X ⟶ Spec A`, every complex `B` on `X` (in the derived category of pro-étale `Λ`-modules) and
every even `n : ℤ`. Write `B^nr = strictChartPullback Λ ι f B` for the pullback of `B` to the strict
chart along its projection `p`, `Φ(K) = chartVanishingCycles Λ f K` for the chosen vanishing cycles
(module `Langlands.Correspondence.Laumon.VanishingCycles`), and `cs : (B[n])^nr ⟶ (B^nr)[n]` for
the shift compatibility `(L(p)^*.commShiftIso n).hom.app B`. There is a morphism
`θ : Φ((B^nr)[n]) ⟶ Φ(B^nr)[n]` such that

1. `IsChartVanishingShift Λ f B^nr n θ` (module
   `Langlands.Correspondence.Laumon.LocalFourierComparison`): `θ` is an isomorphism and the third
   component of a morphism from the vanishing-cycles triangle of `(B^nr)[n]` to the shift of that
   of `B^nr` whose first two components are the shift compatibilities of `Li^*` and of the nearby
   cycles (`chartNearbyShiftIso`);
2. for every `σ` in the Galois group of the chosen separable closure of the generic point of the
   end trait with `(strictRingGalois σ).comp ι = ι`, writing `s_σ = strictChartSpecialGalois f σ hσ`
   for the automorphism of the special fibre, `Φ(-)` also for the map of chosen vanishing cycles
   `transportMap` of the functorial specialization cone
   `chartSpecializationCone Λ f strictTraitGenericPointsWeaklyEtale`, and `act(B)` for the action
   `L(s_σ)^* Φ(B^nr) ⟶ Φ(B^nr)` obtained as `transportHom` of the third component of
   `chartActTriangle` (module `Langlands.Correspondence.Laumon.ChartConeActionLaws`):

   `L(s_σ)^* (Φ(cs) ≫ θ) ≫ (L(s_σ)^*.commShiftIso n).hom ≫ act(B)[n] = act(B[n]) ≫ Φ(cs) ≫ θ`.

The shift `n` is required to be even. Mathlib's shift of triangles (`Triangle.shiftFunctor`)
multiplies the arrows of the shifted triangle by `(-1)^n`, whereas clause 1 prescribes the unsigned
shift compatibilities of `Li^*` and of the nearby cycles as the first two components. For odd `n`
the first square of such a morphism would force the specialization map `Li^* B^nr ⟶ Ψ(B^nr)` to
equal its negative, which is false in general (for instance for the tensor unit on the identity
chart with coefficients in which `2` is invertible). For even `n` the sign is `1`.

The maps `Φ(-)` and `act` are those of `VanishingCyclesConeSystem.toMaps` for the system
`chartConeSystem` (module `Langlands.Correspondence.Laumon.ChartConeActionLaws`), whose cone is
`chartSpecializationCone` and whose action is the third component of `chartActTriangle`.

## Origin

The vanishing cycles functor is a triangulated functor compatible with the action of the Galois
group of the generic point (SGA 7 XIII (1.4.2)–(1.4.2.2) and (2.1.2), printed pp. 97–100): every
functor in its construction (pullback to the special fibre, pullback and pushforward along the
geometric generic fibre, and the cone of the specialization map) commutes with shifts, and the
Galois automorphisms act through pullbacks that commute with shifts. In the Library the vanishing
cycles are chosen third vertices, so the comparison `θ` with the shift is a choice; the statement
asks for a choice compatible with the shift compatibilities of the first two vertices and with the
arithmetic action. Laumon 1987, Lemme (2.4.2.1), printed p. 162, compares the vanishing cycles of
the global Fourier kernel with those of the local kernel shifted by `[2]`; the Library's statement
`LocalFourierChartComparisonStatement` asks for such a `θ` with `n = 2`, an even shift, and the
second clause is the part of its equivariance clause that concerns the shift.
