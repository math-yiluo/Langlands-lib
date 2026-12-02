# Conductor bounds and fixed vectors for the summands of `L²([G'])` at a division place

Module `Langlands.Automorphic.DivisionMemberGammaDivisionLevel`, namespace
`Langlands.Automorphic.DivisionHeckeClass`.

Let `E` be a number field, `A` a central division algebra of dimension `(r + 1)²` over `E`,
`G' = Aˣ` with `hG'` the connected reductivity of its unit group scheme, and `w` a finite place at
which `B = E_w ⊗[E] A` is a division algebra. The theorem `divisionMemberGammaLevel_of_division`
proves, at such a place, the conclusion of `DivisionMemberGammaLevelStatement` (module
`Langlands.Automorphic.DivisionMemberGammaLevelStatement`): for every nontrivial unitary character
`ψ` of `E_w`,

1. there is `c : ℤ` with `c ≤ orderAtZero gam` whenever `T` is an irreducible closed invariant
   subspace of `L²([G'])` and `gam ≠ 0` satisfies `IsMemberGammaFactor hG' w ψ (r + 1) T gam`;
2. for every `N : ℤ` there is an open subgroup `U` of `G'(E_w)` such that every such `T` with
   `orderAtZero gam ≤ N` has a nonzero vector fixed by `R'(ofPlace (.inr w) b)` for all `b ∈ U`.

## Auxiliary results

* `isNormalizedAbs_topologicalData`: the normalized absolute value of `E_w`
  (`CompletionPadic.topologicalData w`) satisfies `IsNormalizedAbs` for the residue cardinality,
  with the valuative relation and local-field structure of that topological data.
* `ofPlace_inr_eq_ofFinite_finite`, `exists_open_ofPlace_inr_finite_mem`,
  `exists_placeFixed_of_irreducible`: a point of `G(F_v)` at a finite place is the inclusion of its
  finite adelic part, and an irreducible closed invariant subspace of `L²([G])` has a nonzero
  vector fixed by an open subgroup of `G(F_v)` (from `exists_fixed_openSubgroup`, module
  `Langlands.Global.AdelicL2CommonLevel`), for any affine `G` with `IsConnectedReductive G`.
* `placeUnitRepresentation hG' w`: the right action `u ↦ R'(ofPlace (.inr w) (placeUnitChart w).symm u)`
  of `Bˣ` on `L²([G'])`, unitary (`inner_placeUnitRepresentation`). Its coefficients are the
  functions `placeCoefficient` of `Langlands.Automorphic.DivisionMemberGammaFactor`.
* `placeUnitChart_homeomorph`: the chart `placeUnitChart w : G'(E_w) ≃* Bˣ` and its inverse are
  continuous for the module topology of `B`, by `FiniteAlgebraUnits.affinePointsContinuousEquiv`.

## Proof of `divisionMemberGammaLevel_of_division`

`B` is a central division algebra over `E_w` (`CentralSimple.isCentral_baseChange`) of reduced
degree `r + 1`, and `E_w` has characteristic `0`. Let `π = placeUnitRepresentation hG' w` and fix
`m₁` by `exists_traceBicharacter_trivial`.

* A vector of `L²([G'])` is smooth at `w` (`IsPlaceSmooth`) exactly when it is fixed by
  `π(unitLattice E_w B k)` for some `k`: the chart is a homeomorphism and the subgroups
  `unitLattice E_w B k` form a basis of neighbourhoods of `1` in `Bˣ`
  (`exists_unitLattice_subset`, `isOpen_unitLattice`).
* For a smooth `z ∈ T`, `unitCoefficient π z z = placeCoefficient hG' w z z` belongs to
  `memberCoefficients hG' w T`.
* Given `T` irreducible, `exists_placeFixed_of_irreducible` gives a nonzero smooth `z ∈ T`. A
  member gamma factor `gam` is a gamma factor (`IsSimpleGammaFactor`) for an additive Haar measure
  on `B` and the set `memberCoefficients hG' w T`; `one_sub_le_orderAtZero` (module
  `Langlands.Automorphic.DivisionMemberGammaOrder`) gives `1 - m₁ ≤ orderAtZero gam`. So
  `c = 1 - m₁`.
* Given `N`, let `ℓ = max(0, N + m₁)` and `U` the preimage of `unitLattice E_w B ℓ` under the chart.
  If `T` had no nonzero vector fixed by `U`, then `T` (invariant under `G'(𝔸)`, hence under `π`)
  would have no nonzero vector fixed by `π(unitLattice E_w B ℓ)`, and
  `le_orderAtZero_of_no_fixed` would give `orderAtZero gam ≥ ℓ + 2 - m₁ > N`.

The irreducibility of `T` is used only to obtain a nonzero smooth vector of `T` at `w`.

## Remark on elaboration

The statement involves the group scheme `FiniteAlgebraUnits.groupScheme (Module.finBasis E A)` as
elaborated in this module and, inside `IsPlaceSmooth`, `placeCoefficient` and
`IsMemberGammaFactor`, as elaborated in `Langlands.Automorphic.DivisionMemberGammaFactor`; the two
carry different instance proofs, and identifying them makes the elaborator unfold the group
scheme. The theorem is therefore checked with a raised, finite heartbeat limit.

## Sources

* P. Deligne, D. Kazhdan, M.-F. Vignéras, *Représentations des algèbres centrales simples
  p-adiques*, in Bernstein–Deligne–Kazhdan–Vignéras, *Représentations des groupes réductifs sur
  un corps local*, Hermann, 1984, B.1.d, printed pp. 79–80 (retained source
  `bdkv-1984-representations-local-field`): the conductor criterion for `D^×`, of which the two
  bounds are the form used here.
* R. Godement, H. Jacquet, *Zeta Functions of Simple Algebras*, LNM 260, 1972, §3 (retained
  source `godement-jacquet-1972-zeta-simple-algebras`): the zeta integrals and the functional
  equation encoded by `IsMemberGammaFactor`.
