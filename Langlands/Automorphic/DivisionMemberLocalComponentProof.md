# The local component at a finite place of an irreducible summand of `L²([G'])`: proof

The module `Langlands.Automorphic.DivisionMemberLocalComponentProof` proves
`Langlands.Automorphic.DivisionHeckeClass.DivisionMemberLocalComponentStatement` as the theorem
`Langlands.Automorphic.DivisionHeckeClass.divisionMemberLocalComponent`. It adds no hypothesis.

In words: for a number field `E`, a finite-dimensional `E`-algebra `A` whose unit group scheme
`G'` is connected reductive, an irreducible closed invariant subspace `T` of `L²([G'])` and a
finite place `w` of `E`, there is an irreducible admissible representation `π` of
`(E_w ⊗[E] A)ˣ` such that the restriction to the units of every coefficient of `T` at `w`
(`memberCoefficients`) lies in the span of the coefficients of `π` with smooth functionals and
smooth vectors (`biSmoothMatrixCoefficients`).

The proof does not use three hypotheses of the statement: that `A` is central over `E`, that its
dimension is `(r + 1)²`, and that its nonzero elements are units. It does not go through the
tensor product factorization `T ≅ T_w ⊗̂ T^w` sketched on the statement's page. It uses one
occurrence of an irreducible admissible representation of `G'(E_w)` in `T` and the Hilbert sum
decomposition of `T` into closures of such occurrences.

## Notation

`G' = FiniteAlgebraUnits.groupScheme (Module.finBasis E A)`. `R'` is the right regular
representation `RestrictionSplitCentre.canonicalL2RightAction E G' centralSplitTorusCharacter hG'`
on `L²([G'])`. `ofPlace E G' (.inr w) : G'(E_w) →* G'(𝔸_E)` includes the local points at `w`.
`E_w ⊗[E] A` has its module topology over `E_w`. `placeUnitChart w : G'(E_w) ≃* (E_w ⊗[E] A)ˣ`
and `placeCoefficient`, `IsPlaceSmooth`, `memberCoefficients` are defined in
`Langlands.Automorphic.DivisionMemberGammaFactor`.

## Declarations

All in the namespace `Langlands.Automorphic.DivisionHeckeClass`.

| Declaration | Kind |
| --- | --- |
| `placeChart_refl_symm_apply` | theorem |
| `placeCoefficient_of_isUnit` | theorem |
| `placeCoefficient_coe_unit` | theorem |
| `summand_inner_mem` | theorem |
| `localComponent_of_factor` | theorem |
| `exists_localComponent` | theorem |
| `divisionMemberLocalComponent` | theorem (proves the statement) |

- `placeChart_refl_symm_apply`: for any topology on `E_w ⊗[E] A` that is its module topology,
  the inverse of `FiniteAlgebraUnits.PlaceChart.placeChart A w AlgEquiv.refl`, an isomorphism
  of topological groups `(E_w ⊗[E] A)ˣ ≃ₜ* G'(E_w)` (module
  `Langlands.GroupScheme.FiniteAlgebraSplitLocalChart`), agrees with `(placeUnitChart w).symm`.
  Both charts are `FiniteAlgebraUnits.affinePointsEquiv` (`placeChart_apply`).
- `placeCoefficient_of_isUnit`: at a unit `x`, `placeCoefficient hG' w y z x` is
  `⟪y, R'(ofPlace ((placeUnitChart w).symm x)) z⟫`, where `x` is read as a unit; this is the
  definition.
- `placeCoefficient_coe_unit`: for `u ∈ (E_w ⊗[E] A)ˣ`, `placeCoefficient hG' w y z u` is
  `⟪y, R'(ofPlace (e u)) z⟫` with `e` the inverse of `placeChart A w AlgEquiv.refl`. The unit
  attached to `u` by `IsUnit` is `u` itself (`Units.ext`).
- `summand_inner_mem`: let `T` be complete, `ρ` an admissible irreducible representation of
  `G'(E_w)` on `V` and `j : V →ₗ[ℂ] T` nonzero with `j (ρ g v) = R'(ofPlace g) (j v)`. For `y`,
  `z ∈ T` with `IsPlaceSmooth hG' w y` and `IsPlaceSmooth hG' w z`, the function
  `g ↦ ⟪y, R'(ofPlace g) z⟫` on `G'(E_w)` is in `biSmoothMatrixCoefficients ρ`.
- `localComponent_of_factor`: with `ρ` and `j` as in `summand_inner_mem`, the representation
  `π = ρ ∘ e` of `(E_w ⊗[E] A)ˣ` satisfies the conclusion of the statement for `T` and `w`.
- `exists_localComponent`: the conclusion of the statement for `hG'`, `w`, `T` and
  `IsIrreducibleSubrepresentation R' T`, for every finite-dimensional `E`-algebra `A`.
- `divisionMemberLocalComponent`: applies `exists_localComponent`.

The module also declares three local instances: `G'(E_w)` is totally disconnected
(`FiniteAlgebraUnits.PlaceChart.totallyDisconnectedSpace`), and the unit group scheme of a
finite algebra over a field is affine and smooth (`FiniteAlgebraUnits.groupScheme_isAffine`,
`FiniteAlgebraUnits.groupScheme_smooth`). After the first three theorems the module makes
`FiniteAlgebraUnits.groupScheme` locally irreducible, so that unification compares the
arguments of the group scheme instead of unfolding it; the local instances supply the affine
and smooth instances under this setting.

## Proof

Let `T` be an irreducible closed invariant subspace of `L²([G'])` and `w` a finite place.

1. **An occurrence at `w`.** `T` is closed, hence complete. With `G'(E_w)` totally
   disconnected, `Langlands.TraceFormula.L2Factorization.exists_finite_factor` (module
   `Langlands.TraceFormula.L2Factorization.FiniteClauses`), applied to the theorem
   `Langlands.finitePlaceFactorOccurrence` (module
   `Langlands.Representation.Unitary.FinitePlaceFactorOccurrenceProof`), gives an admissible
   irreducible representation `ρ` of `G'(E_w)` on a space `V` and a nonzero linear map
   `j : V → T` with `j (ρ g v) = R'(ofPlace g) (j v)`, where `R'` acts on `T` by restriction
   (`Langlands.TraceFormula.IsotypicTrace.restrictAction`).
2. **The coefficients at `w` (`summand_inner_mem`).** Let `y`, `z ∈ T` be fixed by `R'(ofPlace k)`
   for `k` in open subgroups `Ky`, `Kz` of `G'(E_w)`. The theorem
   `Langlands.TraceFormula.IsotypicTrace.inner_mem_biSmoothMatrixCoefficients` (module
   `Langlands.TraceFormula.IsotypicTrace.OccurrenceCoefficients`) is applied with the Hilbert
   space `T`, the restricted action of `G'(𝔸_E)` on `T`, the inclusion `ofPlace E G' (.inr w)`,
   `ρ` and `j₀ = j`. Its hypotheses come from `FiniteClauses`: the restricted action preserves
   inner products (`summand_restrict_inner`), has continuous orbits on `G'(E_w)`
   (`summand_restrict_continuous_place`) and has no closed invariant subspaces other than `⊥`
   and `⊤` (`summand_restrict_irreducible`). Every adelic point is a point of `G'(E_w)` times a
   point commuting with `G'(E_w)` (`Langlands.TraceFormula.IsotypicTrace.exists_split`). The
   inner product on `T` is that of `L²([G'])`, so the conclusion is
   `(g ↦ ⟪y, R'(ofPlace g) z⟫) ∈ biSmoothMatrixCoefficients ρ`.
3. **Transport to `(E_w ⊗[E] A)ˣ` (`localComponent_of_factor`).** Let `e` be the inverse of
   `placeChart A w AlgEquiv.refl`, an isomorphism of topological groups
   `(E_w ⊗[E] A)ˣ ≃ₜ* G'(E_w)`, and `π = ρ ∘ e`. Then `π` is admissible
   (`Langlands.isAdmissible_comp_continuousMulEquiv`) and irreducible
   (`Langlands.CuspidalSupport.isIrreducible_comp_mulEquiv_iff`). For
   `f = placeCoefficient hG' w y z ∈ memberCoefficients hG' w T`, step 2 and
   `Langlands.GodementJacquet.biSmoothMatrixCoefficients_comp` give
   `(u ↦ ⟪y, R'(ofPlace (e u)) z⟫) ∈ biSmoothMatrixCoefficients π`, and this function is
   `u ↦ f u` by `placeCoefficient_coe_unit`.
4. **Conclusion (`exists_localComponent`).** The existential of step 1 is unpacked in term mode
   and passed to `localComponent_of_factor`. `divisionMemberLocalComponent` applies
   `exists_localComponent` to the data of the statement.

The theorem `divisionMemberLocalComponent` depends on the standard axioms `propext`,
`Classical.choice` and `Quot.sound` only.
