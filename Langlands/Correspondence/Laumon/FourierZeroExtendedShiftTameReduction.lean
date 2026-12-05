import Langlands.Correspondence.Laumon.LocalFourierExchangedDoubleTransformReduction
import Langlands.Correspondence.Laumon.LocalFourierGlobalMonodromyReduction
import Langlands.Correspondence.Laumon.LocalFourierInfinityFactors
import Langlands.Correspondence.Laumon.LocalFourierSlopeVanishing
import Langlands.Correspondence.Laumon.LocalFourierZeroInfinityGlobalReduction
import Langlands.Correspondence.Laumon.LocalTameFourier
import Langlands.Correspondence.Laumon.StationaryPhaseProof

/-!
# Tameness at infinity of the transform of `j_!F[1]`, reduced to the chart comparisons

Laumon (1987), (2.5.5), printed pp. 168–169, second case: let `F` be a lisse sheaf on `𝔾_m`,
tame at `0`, whose restriction to the punctured trait at `∞` has all slopes `< 1`. Then
`𝓗⁻¹(𝓕ψ(j_!F[1]))|η_∞` is tame (`FourierZeroExtendedShiftTameStatement`).

By the stationary phase (2.3.3.1) (iii), printed p. 161, the generic monodromy at infinity of
the transform is the product of the stalks of the vanishing cycles of the kernel at the two
singular points `(0, ∞')` and `(∞, ∞')`. By Lemme (2.4.2.1), printed p. 162, these stalks are
`F^(0,∞')(F|η₀)` and `F^(∞,∞')(F|η_∞)`. The second vanishes by (2.5.4), printed p. 167, since
all slopes of `F|η_∞` are `≤ 1`; the first is tame by (2.5.3), printed pp. 165–167.

`FourierZeroExtendedShiftTameReductionStatement` states that the following imply
`FourierZeroExtendedShiftTameStatement`:

* `InfiniteFourierTargetMonodromyStatement` (SGA 7 XIII (2.1.4); (2.3.3.1)): the generic
  monodromy at infinity of the transform is its nearby stalk, equivariantly;
* `InfiniteFourierGmSingularPointsStatement`: the singular points of `𝔾_m` on the chart at
  infinity are the images of `(0, ∞')` and `(∞, ∞')`;
* `LocalFourierZeroInfinityGlobalStalkStatement` (Lemme (2.4.2.1) (i)): the stalk at `(0, ∞')`
  is `F^(0,∞')(F|η₀)`, equivariantly;
* `LocalFourierChartComparisonStatement` (Lemme (2.4.2.1)), used for the stalk at `(∞, ∞')`;
* `LocalFourierTameVanishingStatement` ((2.5.3));
* `LocalFourierInfinityInfinityVanishingStatement` ((2.5.4)).

The stationary phase itself is the theorem `fourierInfinityStationaryPhase` of the module
`StationaryPhaseProof`. `fourierZeroExtendedShiftTameReduction` proves the reduction.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Functor CategoryTheory.Obj

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived
attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian
attribute [local instance] Langlands.LocalField.Laurent.valuativeRel

namespace Langlands.Henniart.Laumon

section InfinityInfinity

variable {k : Type u} [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]

local notation "Λ" => Profinite.padicAlgClRingObj ℓ
local notation "s̄" => Spec (CommRingCat.of (strictResidueRing k))

set_option maxHeartbeats 600000 in
/-- Lemme (2.4.2.1) at the closed pair `(∞, ∞')`: for a lisse sheaf `F` on `𝔾_m`, degree `-1`
of the stalk at the image of `(∞, ∞')` of the global vanishing cycles of the shifted kernel of
`j_!F[1]` is isomorphic to `F^(∞,∞')(F|η_∞)`. -/
theorem nonempty_infinityInfinityGlobalStalk_iso_of_chartComparison
    (hChart : LocalFourierChartComparisonStatement.{u}) (ψ : AddChar k (PadicAlgCl ℓ))
    (F : ProEtale.LisseSheaf ℓ (gmOpen k)) :
    Nonempty (pointStalkCohomology Λ (LocalFourierPhase.globalChart k .infinityInfinity)
        (localFourierGlobalVanishingCycles ℓ ψ .infinityInfinity (zeroExtendedShift k ℓ F))
        (localFourierGlobalStrictPoint k .infinityInfinity) (-1) ≅
      localFourierInfinityInfinity ℓ ψ (F.upperStar ℓ (puncturedEndToGm k .infinity))) := by
  let K := zeroExtendedShift k ℓ F
  let V := F.upperStar ℓ (puncturedEndToGm k .infinity)
  let e : LocalFourierRepresentative ℓ K V .infinityInfinity :=
    zeroExtendedShift_puncturedInfinityIso ℓ F
  obtain ⟨_, S, T, bc, _, hExchange⟩ := hChart k ℓ ψ .infinityInfinity
  obtain ⟨t, _, hCompare⟩ := hExchange K
  obtain ⟨θ, _, hΘ, _⟩ := hCompare V e
  let Θ := localFourierChartComparison ℓ ψ .infinityInfinity T bc K (e.shiftedSourceIso ℓ).hom t θ
  have : IsIso Θ := hΘ
  let G := R((toSpecZ s̄)_*⟦Λ⟧) ⋙ (condensedRingCoefficientSections Λ specZ).rightDerivedFunctor
  let e₁ := (leftDerivedUpperStarCompOfEq Λ (localFourierStrictPoint_comp k .infinityInfinity)).app
      (localFourierGlobalVanishingCycles ℓ ψ .infinityInfinity K) ≪≫
    L((localFourierStrictPoint k)^*⟦Λ⟧).mapIso (asIso Θ)
  let e₂ := pointStalkShiftIso Λ (localFourierChart k)
    (localFourierVanishingCycles ℓ ψ .infinityInfinity (localFourierInput ℓ V))
    (localFourierStrictPoint k) 2
  exact ⟨(DerivedCategory.homologyFunctor _ (-1)).mapIso (G.mapIso e₁ ≪≫ e₂) ≪≫
    ((DerivedCategory.homologyFunctor _ 0).shiftIso (2 : ℤ) (-1) 1 (by norm_num)).app _⟩

/-- For a lisse sheaf `F` on `𝔾_m` whose restriction to `η_∞` has all slopes `≤ 1`, degree `-1`
of the stalk at `(∞, ∞')` of the vanishing cycles on the chart of the stationary phase of
`j_!F[1]` vanishes: by Lemme (2.4.2.1) it is `F^(∞,∞')(F|η_∞)`, which vanishes by (2.5.4). -/
theorem isZero_infiniteFourierChartStalk_infinityInfinity_of_slopes
    (hChart : LocalFourierChartComparisonStatement.{u})
    (hVan : LocalFourierInfinityInfinityVanishingStatement.{u})
    {ψ : AddChar k (PadicAlgCl ℓ)} (hψ : ψ ≠ 1) (F : ProEtale.LisseSheaf ℓ (gmOpen k))
    (hF : localFourierInputSlopes (e := .infinity) (F.upperStar ℓ (puncturedEndToGm k .infinity)) ⊆
      Set.Iic 1) :
    IsZero (pointStalkCohomology Λ
      (fourierTraitProjection (infiniteFourierProjection k) (infiniteFourierTargetTrait k))
      (infiniteFourierChartVanishingCycles ℓ ψ (zeroExtendedShift k ℓ F))
      (localFourierGlobalStrictPoint k .infinityInfinity) (-1)) := by
  obtain ⟨i⟩ := nonempty_infinityInfinityGlobalStalk_iso_of_chartComparison ℓ hChart ψ F
  exact isZero_infiniteFourierChartStalk_infinityInfinity (((hVan k ℓ ψ hψ).1 _ hF).of_iso i)

end InfinityInfinity

section Identification

variable {ℓ : ℕ} [Fact ℓ.Prime]

/-- If an identification intertwines the action of `σ` on a representation with the identity of
the stalk, then `σ` acts trivially on the representation. -/
theorem IsLocalFourierStalkIdentification.representation_apply_eq_self {G : Type u} [Group G]
    {M : ModuleCat.{u + 1} (MonObj.Γ (Profinite.padicAlgClRingObj.{u} ℓ))} {act : G → (M ⟶ M)}
    {W : FiniteRepresentation.{0, u, u + 1} (PadicAlgCl ℓ) G}
    {θ : W ≃ₗ[PadicAlgCl ℓ] (localFourierStalkScalars ℓ).obj M}
    (h : IsLocalFourierStalkIdentification ℓ act W θ) {σ : G} (hσ : act σ = 𝟙 M) (v : W) :
    W.representation σ v = v := by
  apply θ.injective
  rw [h σ v, hσ, CategoryTheory.Functor.map_id]
  rfl

end Identification

section Assembly

variable {k : Type u} [Field k] [Fintype k] {ℓ : ℕ} [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]

omit [Fintype k] [Fact (ringChar k ≠ ℓ)] in
/-- The field monodromy representation of a lisse sheaf on the punctured trait at an end acts
by `fieldMonodromy`. -/
theorem fieldMonodromyRepresentation_puncturedEnd_apply {e : FourierEnd}
    (G : ProEtale.LisseSheaf ℓ (puncturedEnd k e)) (σ : Gal(endGenericClosure k/endField k))
    (v : ProEtale.LisseMonodromy.StalkSpace (fieldGeometricPoint (endField k) (endGenericClosure k))
      G) :
    (fieldMonodromyRepresentation ℓ (endField k) (endGenericClosure k) G).representation σ v =
      fieldMonodromy ℓ (endField k) (endGenericClosure k) G σ v := by
  unfold fieldMonodromyRepresentation
  rfl

/-- A lisse sheaf on the punctured trait at `∞` whose field monodromy is identified, for the
action of a system `T`, with `F^(0,∞')(V)` is tame when the wild inertia acts trivially on
`F^(0,∞')(V)` through `T`. -/
theorem isTameEndLisse_of_localFourierZeroInfinityIdentification {ψ : AddChar k (PadicAlgCl ℓ)}
    {V : ProEtale.LisseSheaf ℓ (puncturedEnd k .zero)} (T : LocalFourierSystem k)
    (G : ProEtale.LisseSheaf ℓ (puncturedEnd k .infinity))
    (θ : fieldMonodromyRepresentation ℓ (endField k) (endGenericClosure k) G ≃ₗ[PadicAlgCl ℓ]
      (localFourierStalkScalars ℓ).obj (localFourierZeroInfinity ℓ ψ V))
    (hθ : IsLocalFourierStalkIdentification ℓ (localFourierZeroInfinityAction ℓ ψ T V)
      (fieldMonodromyRepresentation ℓ (endField k) (endGenericClosure k) G) θ)
    (hwild : ∀ σ ∈ endWildInertia k, localFourierZeroInfinityAction ℓ ψ T V σ = 𝟙 _) :
    IsTameEndLisse k ℓ G := fun σ hσ v =>
  (fieldMonodromyRepresentation_puncturedEnd_apply G σ v).symm.trans
    (hθ.representation_apply_eq_self (hwild σ hσ) v)

/-- From the stationary phase, the singular points of `𝔾_m` and the vanishing in degree `-1` of
the stalk at `(∞, ∞')`: a system `S₀` on the chart at `∞'`, with the stationary phase for
`j_!F[1]`, for which the restriction to the stalk at `(0, ∞')` is an isomorphism in degree
`-1`. -/
theorem exists_stationaryPhase_isIso_zeroInfinity_of_isZero
    (hB2 : InfiniteFourierGmSingularPointsStatement.{u})
    {ψ : AddChar k (PadicAlgCl ℓ)} (hψ : ψ ≠ 1) (F : ProEtale.LisseSheaf ℓ (gmOpen k))
    (hz : IsZero (pointStalkCohomology (Profinite.padicAlgClRingObj ℓ)
      (fourierTraitProjection (infiniteFourierProjection k) (infiniteFourierTargetTrait k))
      (infiniteFourierChartVanishingCycles ℓ ψ (zeroExtendedShift k ℓ F))
      (localFourierGlobalStrictPoint k .infinityInfinity) (-1))) :
    ∃ S₀ : VanishingCyclesMaps (endStrictRingHom k)
        (fourierTraitProjection (infiniteFourierProjection k) (infiniteFourierTargetTrait k)),
      S₀.IsSystem ∧ IsInfiniteFourierStationaryPhase ℓ ψ S₀ (zeroExtendedShift k ℓ F) ∧
        IsIso ((DerivedCategory.homologyFunctor _ (-1)).map
          (pointComplexMap (Profinite.padicAlgClRingObj ℓ)
            (infiniteFourierStalkRestriction ℓ ψ (zeroExtendedShift k ℓ F)
              (localFourierGlobalStrictPoint k .zeroInfinity)
              (localFourierGlobalStrictPoint_zeroInfinity_comp k)))) := by
  have hSP' := (fourierInfinityStationaryPhase k ℓ ψ hψ).2
  obtain ⟨S₀, hS₀, hS⟩ := hSP'
  have hK := hS (zeroExtendedShift k ℓ F)
  have hfan := (hK.2.1 (gmOpen k) (isAdicLisseSheaf_zeroExtendedShift k ℓ F)).2
  obtain ⟨hlim⟩ := hfan
  exact ⟨S₀, hS₀, hK, isIso_homology_infiniteFourierStalkRestriction_zeroInfinity hB2 hlim hz⟩

/-- The generic monodromy at `∞` of `𝓗⁻¹(𝓕ψ(j_!F[1]))` is tame when `F` is tame at the origin
and the stalk at `(∞, ∞')` vanishes in degree `-1`: it is identified with `F^(0,∞')(F|η₀)`,
which is tame by (2.5.3). -/
theorem isTameEndLisse_infinityEndLisseSheaf_of_isZero
    (hB1 : InfiniteFourierTargetMonodromyStatement.{u})
    (hB2 : InfiniteFourierGmSingularPointsStatement.{u})
    (hQ0 : LocalFourierZeroInfinityGlobalStalkStatement.{u})
    (hTame : LocalFourierTameVanishingStatement.{u})
    {ψ : AddChar k (PadicAlgCl ℓ)} (hψ : ψ ≠ 1) (F : ProEtale.LisseSheaf ℓ (gmOpen k))
    (hF0 : IsTameEndLisse k ℓ (F.upperStar ℓ (puncturedEndToGm k .zero)))
    (hz : IsZero (pointStalkCohomology (Profinite.padicAlgClRingObj ℓ)
      (fourierTraitProjection (infiniteFourierProjection k) (infiniteFourierTargetTrait k))
      (infiniteFourierChartVanishingCycles ℓ ψ (zeroExtendedShift k ℓ F))
      (localFourierGlobalStrictPoint k .infinityInfinity) (-1))) :
    IsTameEndLisse k ℓ (e := .infinity) (infinityEndLisseSheaf k ℓ
      ((boundedConstructibleArithmeticFourier k ℓ ψ).obj (zeroExtendedShift k ℓ F)) (-1)) := by
  obtain ⟨S₀, hS₀, hK, hiso⟩ := exists_stationaryPhase_isIso_zeroInfinity_of_isZero hB2 hψ F hz
  have hQ0' := hQ0 k ℓ ψ hψ F (F.upperStar ℓ (puncturedEndToGm k .zero)) ⟨Iso.refl _⟩
  obtain ⟨S₁, T, d, hS₁, hd⟩ := hQ0'
  have hcan := localFourierGlobalStalkAction_zeroInfinity_eq S₀ S₁ hS₀.2.1 hS₁.2.1
    (zeroExtendedShift k ℓ F) hK.1
  have hB1' := hB1 k ℓ ψ (zeroExtendedShift k ℓ F) (-1)
  obtain ⟨θ₁, hθ₁⟩ := hB1'
  have hid := exists_localFourierZeroInfinityIdentification_of_restriction T T
    (W := fieldMonodromyRepresentation ℓ (endField k) (endGenericClosure k)
      (infinityEndLisseSheaf k ℓ
        ((boundedConstructibleArithmeticFourier k ℓ ψ).obj (zeroExtendedShift k ℓ F)) (-1)))
    (Representation.Equiv.refl _) θ₁ hθ₁
    (zeroInfinityStalkRestrictionIso hiso) (zeroInfinityStalkRestrictionIso_comm hK hcan hiso) d hd
  obtain ⟨θ, hθ⟩ := hid
  exact isTameEndLisse_of_localFourierZeroInfinityIdentification T _ θ hθ
    ((hTame k ℓ ψ hψ T).1 _ hF0).2.2

end Assembly

/-- **Reduction of the tameness of the first transform at infinity** (Laumon (1987), (2.5.5),
printed pp. 168–169, second case, from Proposition (2.3.3.1) (iii), printed p. 161, Lemme
(2.4.2.1), printed p. 162, (2.5.3), printed pp. 165–167, and (2.5.4), printed p. 167). The
identification of the generic monodromy at infinity with the nearby stalk, the singular points
of `𝔾_m` at infinity, the equivariant identification of the stalk at `(0, ∞')` with
`F^(0,∞')`, the chart comparison of Lemme (2.4.2.1), the tame local transforms (2.5.3) and the
vanishing of `F^(∞,∞')` for slopes at most one (2.5.4) imply
`FourierZeroExtendedShiftTameStatement`. -/
def FourierZeroExtendedShiftTameReductionStatement : Prop :=
  InfiniteFourierTargetMonodromyStatement.{u} →
    InfiniteFourierGmSingularPointsStatement.{u} →
    LocalFourierZeroInfinityGlobalStalkStatement.{u} →
    LocalFourierChartComparisonStatement.{u} →
    LocalFourierTameVanishingStatement.{u} →
    LocalFourierInfinityInfinityVanishingStatement.{u} →
    FourierZeroExtendedShiftTameStatement.{u}

/-- **Proof of the reduction.** Put `K = j_!F[1]`. Slopes `< 1` are slopes `≤ 1`, so the stalk
of the vanishing cycles at `(∞, ∞')` vanishes in degree `-1`
(`isZero_infiniteFourierChartStalk_infinityInfinity_of_slopes`). Then the generic monodromy at
`∞` of `𝓗⁻¹(𝓕ψ(K))` is tame (`isTameEndLisse_infinityEndLisseSheaf_of_isZero`), and this lisse
sheaf is the restriction of `𝓗⁻¹(𝓕ψ(K))` to `η_∞` in the statement. -/
theorem fourierZeroExtendedShiftTameReduction :
    FourierZeroExtendedShiftTameReductionStatement.{u} := by
  intro hB1 hB2 hQ0 hChart hTame hVan k _ _ ℓ _ _ ψ hψ F hF0 hFinf
  have hslope : localFourierInputSlopes (e := .infinity)
      (F.upperStar ℓ (puncturedEndToGm k .infinity)) ⊆ Set.Iic 1 :=
    fun μ hμ => Set.mem_Iic.2 (le_of_lt (Set.mem_Iio.1 (hFinf hμ)))
  have hz := isZero_infiniteFourierChartStalk_infinityInfinity_of_slopes ℓ hChart hVan hψ F hslope
  have hT := isTameEndLisse_infinityEndLisseSheaf_of_isZero hB1 hB2 hQ0 hTame hψ F hF0 hz
  exact isTameEndLisse_of_iso
    (ObjectProperty.isoMk (adicLisseSheaf ℓ (puncturedEnd k .infinity))
      (X := (lineEndCohomologyFunctor k ℓ .infinity (-1)).obj
        ((gmFourierZeroExtendedShift k ℓ ψ).obj F))
      (Y := infinityEndLisseSheaf k ℓ
        ((boundedConstructibleArithmeticFourier k ℓ ψ).obj (zeroExtendedShift k ℓ F)) (-1))
      (Iso.refl _)) hT

end Langlands.Henniart.Laumon
