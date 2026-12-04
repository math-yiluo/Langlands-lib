import Langlands.Correspondence.Laumon.CanonicalExtensionLisse
import Langlands.Correspondence.Laumon.FourierInfinityNearbyRank
import Langlands.Correspondence.Laumon.FourierZeroExtensionRankAtMostOne
import Langlands.Correspondence.Laumon.LisseMonodromyRankProof
import Langlands.Correspondence.Laumon.LocalFourierSlopeVanishing
import Langlands.Correspondence.Laumon.LocalTameFourier
import Langlands.Correspondence.Laumon.ProductFactorRank

/-! # Reduction of the infinity-to-infinity local Fourier vanishing -/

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

private theorem derivedHomology_additive (C : Type*) [Category C] [Abelian C]
    [HasDerivedCategory C] (n : ℤ) :
    (DerivedCategory.homologyFunctor C n).Additive :=
  Functor.additive_of_preserves_binary_products _

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
private theorem ordinaryCoefficientCohomology_additive
    (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]
    {X Y : Scheme.{u}} (a : X ⟶ Y) (n : ℤ) :
    (condensedRingOrdinaryCohomology Λ a n).Additive := by
  let pushforward := CondensedRing.lowerStar Λ a
  let sections := condensedRingCoefficientSections Λ Y
  let cohomology := DerivedCategory.homologyFunctor
    (ModuleCat.{u + 1} (MonObj.Γ Λ)) n
  have : pushforward.rightDerivedFunctor.Additive :=
    Functor.additive_rightDerivedFunctor (CondensedRing.lowerStar Λ a)
  have : sections.rightDerivedFunctor.Additive :=
    Functor.additive_rightDerivedFunctor (condensedRingCoefficientSections Λ Y)
  have : cohomology.Additive :=
    derivedHomology_additive (ModuleCat.{u + 1} (MonObj.Γ Λ)) n
  change ((pushforward.rightDerivedFunctor ⋙ sections.rightDerivedFunctor) ⋙ cohomology).Additive
  infer_instance

section Stalks

variable {k : Type u} [Field k] (ℓ : ℕ) [Fact ℓ.Prime]

local notation "Λ" => Profinite.padicAlgClRingObj ℓ
local notation "s̄" => Spec (CommRingCat.of (strictResidueRing k))

private abbrev fourierPointCohomology (n : ℤ) :
    DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology s̄) Ab.{u + 1})
      (condensedRingObj Λ s̄)) ⥤
        ModuleCat.{u + 1} (MonObj.Γ (Profinite.padicAlgClRingObj.{u} ℓ)) :=
  condensedRingOrdinaryCohomology Λ (toSpecZ s̄) n

variable [Fintype k] [Fact (ringChar k ≠ ℓ)]

/-- Degree `−1` of the vanishing stalk of the shifted extended Fourier kernel. -/
abbrev infiniteFourierVanishingStalk (ψ : AddChar k (PadicAlgCl ℓ))
    (K : Dᵇc((fourierLine k).left)⟦Λ⟧) (x : infiniteFourierSingularPoints k (gmOpen k)) :=
  pointStalkCohomology Λ
    (fourierTraitProjection (infiniteFourierProjection k) (infiniteFourierTargetTrait k))
    (infiniteFourierChartVanishingCycles ℓ ψ K) x.1 (-1)

set_option maxHeartbeats 600000 in
/-- A lisse isomorphism of local inputs gives an isomorphism on the degree-one Fourier
stalk via a compatible system on the vanishing cycles. -/
private def localFourierStalkIsoOfLisseIso
    (ψ : AddChar k (PadicAlgCl ℓ)) (φ : LocalFourierPhase) (S : LocalFourierSystem k)
    {V W : ProEtale.LisseSheaf ℓ (puncturedEnd k .zero)} (e : V ≅ W) :
    localFourierStalk ℓ ψ φ (localFourierInput ℓ V) ≅
      localFourierStalk ℓ ψ φ (localFourierInput ℓ W) := by
  let η := puncturedEnd k .zero
  let c := localFourierChart k
  let eη : localFourierInput ℓ V ≅ localFourierInput ℓ W :=
    (DerivedCategory.singleFunctor _ 0).mapIso
      ((adicSheafEquivCondensedMod ℓ η).functor.mapIso ((ObjectProperty.ι _).mapIso e))
  let G := localFourierKernel ℓ ψ φ ⋙
    L((strictChartProjection (endStrictRingHom k) c)^*⟦Λ⟧)
  let eK := G.mapIso eη
  let eΦ : chartVanishingCycles Λ c (G.obj (localFourierInput ℓ V)) ≅
      chartVanishingCycles Λ c (G.obj (localFourierInput ℓ W)) :=
    { hom := S.1.map Λ eK.hom
      inv := S.1.map Λ eK.inv
      hom_inv_id := (S.2.1.2.2 Λ eK.hom eK.inv).symm.trans
        ((congrArg (fun f => S.1.map Λ f) eK.hom_inv_id).trans (S.2.1.2.1 Λ _))
      inv_hom_id := (S.2.1.2.2 Λ eK.inv eK.hom).symm.trans
        ((congrArg (fun f => S.1.map Λ f) eK.inv_hom_id).trans (S.2.1.2.1 Λ _)) }
  exact (L((localFourierStrictPoint k)^*⟦Λ⟧) ⋙
    fourierPointCohomology (k := k) ℓ 1).mapIso eΦ

end Stalks

set_option maxHeartbeats 600000 in
/-- The two module comparisons from the local chart step in Laumon (2.5.4) for `j_! F[1]`.
Distinct factors in the stationary phase product over the complement of `𝔾_m` identify in
degree `−1` with the degree-one local Fourier stalks of the restrictions at zero and infinity.
The local system supplies functoriality on the local stalks and the datum for tame rank. -/
def LocalFourierInfinityFactorsStatement : Prop :=
  ∀ (k : Type u) [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
    (ψ : AddChar k (PadicAlgCl ℓ)), ψ ≠ 1 →
    Nonempty (LocalFourierSystem k) ∧
      ∃ (x₀ xInfinity : infiniteFourierSingularPoints k (gmOpen k)), x₀ ≠ xInfinity ∧
        ∀ F : ProEtale.LisseSheaf ℓ (gmOpen k),
          let K := zeroExtendedShift k ℓ F
          Nonempty (infiniteFourierVanishingStalk ℓ ψ K x₀ ≅
            localFourierZeroInfinity ℓ ψ (F.upperStar ℓ (puncturedEndToGm k .zero))) ∧
          Nonempty (infiniteFourierVanishingStalk ℓ ψ K xInfinity ≅
            localFourierInfinityInfinity ℓ ψ (F.upperStar ℓ (puncturedEndToGm k .infinity)))

/-- The generic rank formula, stationary phase, the degree comparison on the local charts and
the tame rank formula imply infinity-to-infinity vanishing in both directions. -/
def LocalFourierInfinityInfinityVanishingReductionStatement : Prop :=
  FourierLocalRankStatement.{u} →
    FourierInfinityStationaryPhaseStatement.{u} →
    LocalFourierInfinityFactorsStatement.{u} →
    LocalFourierTameVanishingStatement.{u} →
    LocalFourierInfinityInfinityVanishingStatement.{u}

set_option maxHeartbeats 1000000 in
/-- Laumon's vanishing for slopes at most one, reduced to stationary phase and the two ranks. -/
theorem localFourierInfinityInfinityVanishingReduction :
    LocalFourierInfinityInfinityVanishingReductionStatement.{u} := by
  intro hRank hPhase hFactors hTame k _ _ ℓ _ hChar ψ hψ
  let Λ := Profinite.padicAlgClRingObj.{u} ℓ
  let R := MonObj.Γ Λ
  let := (isField_padicAlgClCoefficientSections.{u} ℓ).toField
  obtain ⟨⟨T⟩, x₀, xInfinity, hDistinct, hCompare⟩ := hFactors k ℓ ψ hψ
  obtain ⟨hConcentrated, _, _, hStationary⟩ := hPhase k ℓ ψ hψ
  have hVanishing (V : ProEtale.LisseSheaf ℓ (puncturedEnd k .infinity))
      (hV : localFourierInputSlopes (e := .infinity) V ⊆ Set.Iic 1) :
      IsZero (localFourierInfinityInfinity ℓ ψ V) := by
    obtain ⟨F, ⟨eV⟩, ht⟩ :=
      exists_lisse_upperStar_puncturedEndToGm k ℓ (Ne.symm hChar.out) .infinity V
    let eMonodromy := (FiniteRepresentation.restrictFunctor (completionRestriction k)).mapIso
      ((fieldMonodromyFunctor ℓ (endField k) (endGenericClosure k)).mapIso eV)
    have hF : slopeSupport (MonoidHom.id _) (infinityLisseMonodromy k ℓ F) ⊆ Set.Iic 1 := by
      intro μ hμ
      exact hV (fun hBot => hμ ((slopeSummand_eq_bot_iff_of_iso k ℓ eMonodromy μ).2 hBot))
    let K := zeroExtendedShift k ℓ F
    have hK := isCurvePerverse_zeroExtendedShift k ℓ zeroExtensionPerverse F
    let H := fourierPointCohomology (k := k) ℓ (-1)
    have : H.Additive := ordinaryCoefficientCohomology_additive Λ (toSpecZ _) (-1)
    let N := L((finiteFourierTargetPoint k)^*⟦Λ⟧).obj (infiniteFourierTargetNearbyCycles ℓ ψ K)
    have hFinite : Module.Finite R (H.obj N) := (finite_finrank_infiniteFourierNearbyStalk ℓ ψ K (-1)).1
    have hN : Module.finrank R (H.obj N) = lisseRank ℓ (gmOpen k) F := by
      have hNeg := genericRank_eq_neg_infiniteFourierNearbyStalk_finrank ℓ ψ K
        (hConcentrated K hK).1
      have hGlobal := genericRank_fourier_zeroExtendedShift_of_tame_zero k ℓ hRank ψ hψ F ht hF
      exact_mod_cast (neg_inj.mp (hNeg.symm.trans hGlobal))
    obtain ⟨hProduct⟩ := ((hStationary K).2.1 (gmOpen k)
      (isAdicLisseSheaf_zeroExtendedShift_on_gm k ℓ F)).2
    obtain ⟨⟨e₀⟩, ⟨eInfinity⟩⟩ := hCompare F
    let V₀ := F.upperStar ℓ (puncturedEndToGm k .zero)
    have hV₀ : IsTameEndLisse k ℓ (e := .zero) V₀ := ht
    have hTameRank := ((hTame k ℓ ψ hψ T).1 V₀ hV₀).2.1
    have hOrigin : Module.finrank R (infiniteFourierVanishingStalk ℓ ψ K x₀) =
        Module.finrank R (H.obj N) :=
      e₀.toLinearEquiv.finrank_eq.trans (hTameRank.trans
        ((lisseMonodromyRank ℓ (gmOpen k) (endField k) (endGenericClosure k)
          (puncturedEndToGm k .zero) F).trans hN.symm))
    have hZero : IsZero (infiniteFourierVanishingStalk ℓ ψ K xInfinity) :=
      H.isZero_obj_of_finrank_eq_of_isLimitFan _ hProduct hDistinct hFinite hOrigin
    exact hZero.of_iso ((eInfinity ≪≫
      localFourierStalkIsoOfLisseIso ℓ ψ .infinityInfinity T eV).symm)
  exact ⟨hVanishing, hVanishing⟩

end Langlands.Henniart.Laumon
