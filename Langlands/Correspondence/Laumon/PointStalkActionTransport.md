# Stalk actions: naturality, shifts and transport of continuity

The module `Langlands.Correspondence.Laumon.PointStalkActionTransport` studies the construction
behind `pointStalkAction` (module `Langlands.Correspondence.Laumon.NearbyCycleContinuity`). On a point
`π : Spec F ⟶ Spec ℤ`, a semilinear transport `t : L(T_τ)^* D ⟶ D` of a complex `D`, for a ring
endomorphism `τ` of `F` and `T_τ = Spec τ`, induces an endomorphism of the stalk coefficient
complex `RΓ(Spec ℤ, Rπ_* D)`. The module isolates this endomorphism as `semilinearStalkEndo`,
proves that it is natural in the pair `(D, t)` and compatible with the shifts, and proves that
being a continuous `ℓ`-adic representation with a finite model (`IsContinuousFiniteModelStalk`)
is invariant under isomorphisms intertwining the actions. It is a supporting module of
`LocalFourierConcentrationReductionProof`.

## Declarations

All declarations are in the namespace `Langlands.Henniart.Laumon`.

General category theory, for an adjunction `adj : F ⊣ G`, a functor `H` and a transformation
`e : F ⟶ F ⋙ H`:

- `homEquiv_semilinear_naturality`: the adjoint `adj.homEquiv (e ≫ H(ε_Y) ≫ t)` of a map
  `t : H Y ⟶ Y` is natural in the pair `(Y, t)`: a map `φ : Y ⟶ Y'` with `t ≫ φ = H(φ) ≫ t'`
  intertwines the two adjoints after `G`.
- `map_homEquiv_semilinear_naturality`: its image under a further functor `R`.
- `homEquiv_semilinear_shift`: when `F`, `G`, `adj`, `H` and `e` commute with the shifts, the
  adjoint for `Y⟦n⟧` and the shifted map `H(Y⟦n⟧) ≅ (H Y)⟦n⟧ ⟶ Y⟦n⟧` is the conjugate, by the shift
  isomorphism of `G`, of the shift of the adjoint for `Y` and `t`.
- `map_homEquiv_semilinear_shift`: its image under a further functor `R` commuting with the
  shifts.

Derived pullbacks and stalks:

- the instance `commShift_leftDerivedUpperStarCompOfEq_hom`: the composition isomorphism
  `leftDerivedUpperStarCompOfEq Λ h` of derived pullbacks along a factorization `p ≫ q = pq`
  commutes with the shifts.
- `semilinearStalkEndo Λ τ D t`: the derived sections, under the right derived functor of
  `condensedRingCoefficientSections Λ specZ`, of the adjoint under `Lπ^* ⊣ Rπ_*` of
  `Lπ^* Rπ_* D ≅ L(T_τ)^* Lπ^* Rπ_* D ⟶ L(T_τ)^* D ⟶ D`.
- `pointStalkAction_eq_semilinearStalkEndo`: `pointStalkAction Λ f C act x σ hσ τ hx` is
  `semilinearStalkEndo` of `pointStalkSemilinearTransport`; this holds by definition.
- `semilinearStalkEndo_naturality`: a map `φ : D ⟶ D'` with `t ≫ φ = L(T_τ)^*(φ) ≫ t'` satisfies
  `semilinearStalkEndo t ≫ pointComplexMap φ = pointComplexMap φ ≫ semilinearStalkEndo t'`.
- `pointSectionsShiftIso Λ D n`: the stalk coefficient complex of `D⟦n⟧` is the shift of that of
  `D`, through the shift isomorphisms of `Rπ_*` and of the derived sections.
- `semilinearStalkEndo_shift`: the endomorphism for `D⟦n⟧` and the shifted transport is the
  conjugate, by `pointSectionsShiftIso`, of the shift of the endomorphism for `D`.

Continuity:

- `IsContinuousFiniteModelStalk.of_iso ℓ e h hM`: if `e : M ≅ M'` is an isomorphism of
  `Γ ℚ̄_ℓ`-modules with `ρ g ≫ e.hom = e.hom ≫ ρ' g` for all `g`, and `M` with `ρ` is a continuous
  representation with a finite model, so is `M'` with `ρ'`.

## Proofs

**Naturality.** Both sides are adjoints under `adj.homEquiv`; by its naturality on the left and on
the right it suffices to compare `e ≫ H(ε_Y) ≫ t ≫ φ` with `F(G φ) ≫ e ≫ H(ε_{Y'}) ≫ t'`. This
follows from `t ≫ φ = H(φ) ≫ t'`, the naturality of `e` and the naturality of the counit.

**Shifts.** Write the adjoint through the unit (`Adjunction.homEquiv_unit`). The key identity
rewrites the shifted composite `e ≫ H(ε) ≫ (H.commShiftIso n) ≫ t⟦n⟧` at `Y⟦n⟧` as
`F((G.commShiftIso n).hom) ≫ (F.commShiftIso n).hom ≫ (e ≫ H(ε) ≫ t)⟦n⟧`. It uses the
shift compatibility of `e` (`NatTrans.shift_app_comm`), the compatibility of the counit with the
shifts (`Adjunction.commShiftIso_hom_app_counit_app_shift`) and the naturality of the shift
isomorphism of `H`. The compatibility of the unit with the shifts (`adj.shift_unit_app`) and the
naturality of the shift isomorphisms then give the statement. The two stalk statements are these
lemmas for the adjunction `derivedUpperStarLowerStarAdjunction Λ (toSpecZ (Spec F))`, the functor
`L(T_τ)^*`, the transformation `leftDerivedUpperStarCompOfEq`, and `R` the derived sections.

**The composition isomorphism.** After substituting `h`, `leftDerivedUpperStarCompOfEq` is
`leftDerivedUpperStarComp`, whose shift compatibility is found by instance search.

**Continuity.** A continuous finite-model structure on `M` is a finite-dimensional
`ℚ̄_ℓ`-representation `V` that is `IsLadicContinuous` and `IsLadicDefinedOverFiniteExtension`,
with an additive isomorphism `e₀ : V ≃+ M` compatible with the scalars through
`Profinite.PadicAlgCl.constRingHom` and with the actions. The same `V`, with `e₀` followed by the
additive isomorphism of `e`, is such a structure on `M'`: the scalars because `e` is linear, and
the actions by `h`.
