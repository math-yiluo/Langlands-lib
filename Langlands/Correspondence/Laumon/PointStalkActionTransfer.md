# Equivariance of point stalk cohomology along shifts and pullbacks

## Setting

`Λ` is a commutative condensed ring object, `k` a field, and `A` a ring with a
map `ι` to the strict henselization of the end ring of `k`. For a scheme `X`
over `Spec A` with strict special fibre `strictChartSpecial ι f`, every Galois
automorphism `σ` of `endGenericClosure k` over `endField k` with
`(strictRingGalois σ).comp ι = ι` acts on the strict special fibre by
`strictChartSpecialGalois f σ hσ`. A complex `C` on the strict special fibre
comes with maps `act σ hσ : L(s_σ)^* C ⟶ C`. At a point
`x : Spec F ⟶ strictChartSpecial ι f` and a ring endomorphism `τ` of `F` with
`x ≫ s_σ = Spec τ ≫ x`, the Library defines the semilinear transport
`pointStalkSemilinearTransport` (`PointStalkGalois`) and the induced
endomorphism `pointStalkAction` of the stalk coefficient complex
(`NearbyCycleContinuity`). Their cohomology is the action on the point stalk
cohomology `pointStalkCohomology`.

`PointStalkPullbackShift` defines three isomorphisms of point stalk
cohomology: `pointStalkCohomologyMapIso` (along an isomorphism of complexes),
`pointStalkCohomologyPullbackIso` (along pullback by a map of strict special
fibres) and `pointStalkCohomologyShiftIso` (along a shift). This module proves
that all three intertwine the actions.

## Contents

Abstract category theory:

- `adjointSemilinearEndo_naturality`: for an adjunction `G ⊣ R`, an
  endofunctor `E` and `c : G ⟶ G ⋙ E`, a map `e : P ⟶ P'` intertwining
  `a : E P ⟶ P` and `a' : E P' ⟶ P'` intertwines (through `R e`) the
  endomorphisms of `R P` and `R P'` adjoint to `G R P ⟶ E G R P ⟶ E P ⟶ P`
  and its analogue for `P'`.
- `adjointSemilinearEndo_shift`, `adjointSemilinearEndo_shift_of_comp`: if
  `G`, `R`, the adjunction, `E` and `c` are compatible with the shifts, the
  adjoint endomorphism of `R (P[n])` for the shifted map
  `E(P[n]) ≅ (E P)[n] ⟶ P[n]` is the shift of the adjoint endomorphism of
  `R P`. The second version adds a further functor `Γ` compatible with the
  shifts and a map `P' ⟶ P[n]` intertwining the maps.
- `natTrans_comp_map_shift`: a map `φ : P ⋙ T ⟶ Q ⋙ P` compatible with the
  shifts carries the shifted map `Q(C[n]) ⟶ C[n]` of `a : Q C ⟶ C` to the
  shift of `φ_C ≫ P a`.
- `transport_family_shift`: the same statement for a family of maps
  `t D a = φ_D ≫ P (ev D a)` indexed by all objects `D`.
- `transport_family_pullback`: for `e : Py ≅ M ⋙ Px` and isomorphisms
  `ψ`, `φx`, `φy` whose inverses satisfy a vertical pasting law, families
  `t₁ D a = φx_D ≫ Px (ev₁ D a)` and `t₂ D a = φy_D ≫ Py (ev₂ D a)` are
  intertwined by `e⁻¹_C` whenever `ev₁ (M C) act₁ = ψ_C ≫ M (ev₂ C act)`.
- The instance `commShift_leftDerivedUpperStarCompOfEq_hom`: the composition
  isomorphism of derived pullbacks transported along an equation `p ≫ q = pq`
  commutes with the shifts.

Shifts and isomorphisms of complexes, at a point `x`:

- The definition `shiftedActionMaps Λ C act n σ hσ` is the map
  `L(s_σ)^*(C[n]) ≅ (L(s_σ)^* C)[n] ⟶ C[n]`: the commutation isomorphism
  `(L(s_σ)^*).commShiftIso n` at `C`, followed by `(act σ hσ)[n]`. These are
  the maps the shifted complex carries.
- `pointStalkSemilinearTransport_shift`: for
  `act' σ hσ = (L(s_σ)^*).commShiftIso n ≫ (act σ hσ)[n]`, the semilinear
  transport of `C[n]` is the shift of the semilinear transport of `C`, through
  the shift isomorphisms of `L(x)^*` and `L(Spec τ)^*`.
- `pointStalkAction_shift`: the isomorphism `pointStalkShiftIso` (from
  `LocalFourierComparison`) intertwines the action on the stalk coefficient
  complex of `C[n]` with the shift of the action for `C`.
- `pointStalkCohomologyShiftIso_hom_comm`: for `a + n = n'`, the isomorphism
  from the stalk cohomology of `C[a]` in degree `n` to that of `C` in degree
  `n'` intertwines the actions.
  `pointStalkCohomologyShiftIso_hom_comm_shiftedActionMaps` is the case
  `act' = shiftedActionMaps Λ C act a`, where the hypothesis on `act'` holds
  by definition.
- `pointStalkCohomologyMapIso_hom_comm`: an isomorphism `e : C ≅ C'` with
  `act σ hσ ≫ e.hom = L(s_σ)^* e.hom ≫ act' σ hσ` gives an isomorphism of
  stalk cohomology intertwining the actions.

Pullbacks: let `m` be a map of strict special fibres with a commutative square
`sq : m ≫ s_σ = s_σ ≫ m`, `act₁ σ hσ` the maps on `Lm^* C` obtained from
`act σ hσ` through the comparison `pullbackSquareComparison Λ sq`, and
`x`, `y` points with `x ≫ m = y` that are both compatible with `τ`.

- The definition `pulledBackActionMaps Λ m sqs C act σ hσ`, for a family
  `sqs` of such squares indexed by `σ` and `hσ`, is the map
  `L(s_σ)^* Lm^* C ⟶ Lm^* L(s_σ)^* C ⟶ Lm^* C`: the comparison
  `pullbackSquareComparison Λ (sqs σ hσ)` at `C`, followed by `Lm^*` of
  `act σ hσ`. These are the maps the pulled-back complex carries.
- `pointStalkSemilinearTransport_pullback`: the composition isomorphism
  `L(x)^* Lm^* ≅ L(y)^*` intertwines the semilinear transport of `Lm^* C` at
  `x` with that of `C` at `y`.
- `pointStalkAction_pullback`: the induced map of stalk coefficient complexes
  intertwines the actions.
- `pointStalkCohomologyPullbackIso_hom_comm`: the isomorphism
  `pointStalkCohomologyPullbackIso` from the stalk cohomology of `Lm^* C` at
  `x` to that of `C` at `y` intertwines the actions, in every degree.
  `pointStalkCohomologyPullbackIso_hom_comm_pulledBackActionMaps` is the case
  `act₁ = pulledBackActionMaps Λ m sqs C act`, where the hypothesis on `act₁`
  holds by definition.

## Proofs

By `pointStalkAction_eq_transport`, the stalk action is the image under the
derived coefficient sections of the endomorphism adjoint to the semilinear
transport, for the adjunction between derived pullback and pushforward along
`Spec F ⟶ Spec ℤ`. The shift statements therefore reduce to
`adjointSemilinearEndo_shift_of_comp` with `E = L(Spec τ)^*`, and the
pullback statements to `adjointSemilinearEndo_naturality`.

For the semilinear transports, `pointStalkSemilinearTransport_eq` writes the
transport at a complex `D` as the comparison `pullbackSquareComparison` of the
square `x ≫ s_σ = Spec τ ≫ x` at `D` followed by `L(x)^*` of the action.

- Shift: `transport_family_shift` uses that this comparison commutes with the
  shifts (`NatTrans.CommShift`, from `LocalizingBaseChange`).
- Pullback: `transport_family_pullback` uses the vertical pasting law of the
  comparisons, `pullbackSquareComparison_hom_app_paste_of_eq` for the
  transposed squares of `x`, `sq` and `y`. `pullbackSquareComparison_flip`
  identifies the comparisons of the transposed squares with the inverses of
  the original ones. In the Weil conjectures package the pasting lemma is
  declared in `WeilConjectures.SixFunctors.NearbyCycles.HomComp` and the flip
  lemma in
  `WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.SquareComparisonCoherence`.

Implementation note: the two family lemmas take the equations
`pointStalkSemilinearTransport_eq` for all complexes at once, as the function
`fun D a => pointStalkSemilinearTransport_eq Λ D a x σ hσ τ hx`. The
comparison isomorphism is then applied only to a variable complex. The family
lemmas specialize the resulting transport equation to the shifted or
pulled-back complex.

## Source

Laumon (1987), Proposition (2.5.3.1), printed pp. 165–167, describes local
Fourier transforms as representations of the inertia and Galois groups. Its
proof on printed p. 166 identifies local vanishing cycles with global ones
through Lemme (2.4.2.1), printed p. 162, and reads off stalks in shifted
degrees. These identifications must respect the Galois actions, and this
module proves that the formal isomorphisms used for them do. The statements
themselves are formal properties of derived pullback and of the semilinear
transports.
