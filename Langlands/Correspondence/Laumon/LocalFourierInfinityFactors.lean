import Langlands.Correspondence.Laumon.EndProjectiveStalk
import Langlands.Correspondence.Laumon.EndTraitBoundary
import Langlands.Correspondence.Laumon.FourierEndZeroExtension
import Langlands.Correspondence.Laumon.LocalFourierComparison
import Langlands.Correspondence.Laumon.LocalFourierInfinityInfinityVanishingReduction

/-! # The two local Fourier factors of stationary phase on the punctured line -/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Limits
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Functor CategoryTheory.Obj

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived
attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian

namespace Langlands.Henniart.Laumon

section Points

variable (k : Type u) [Field k]

local notation "p" => infiniteFourierProjection k
local notation "b" => infiniteFourierTargetTrait k
local notation "f" => fourierTraitProjection (infiniteFourierProjection k) (infiniteFourierTargetTrait k)
local notation "ρ" => Spec.map (CommRingCat.ofHom (strictResidueBaseHom k))

theorem endClosedPoint_eq_closedPoint (y : Spec (.of k)) :
    endClosedPoint k y = IsLocalRing.closedPoint (endRing k) := by
  have := y.isPrime
  apply PrimeSpectrum.ext
  ext x
  change endResidue k x ∈ y.asIdeal ↔ x ∈ IsLocalRing.maximalIdeal (endRing k)
  rw [Ideal.eq_bot_of_prime y.asIdeal, Ideal.mem_bot, mem_maximalIdeal_endRing_iff,
    endResidue_apply]

private theorem globalChartMap_source (φ : LocalFourierPhase) :
    localFourierGlobalChartMap k φ ≫ pullback.fst (φ.globalProjection k) (φ.globalTargetMap k) ≫
        ProjectiveSpace.map (ULift.{u} (Fin 2)) (φ.globalTarget k).hom =
      localFourierSource k ≫ endTraitToProjectiveLine k φ.sourceEnd := by
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ ProjectiveSpace.map (ULift.{u} (Fin 2)) (φ.globalTarget k).hom)
      (pullback.lift_fst _ _ _)).trans (IsPullback.lift_fst _ _ _ _))

private theorem globalPoint_comp_source (φ : LocalFourierPhase) :
    localFourierGlobalPoint k φ ≫ pullback.fst (φ.globalProjection k) (φ.globalTargetMap k) ≫
        ProjectiveSpace.map (ULift.{u} (Fin 2)) (φ.globalTarget k).hom =
      endClosedPoint k ≫ endTraitToProjectiveLine k φ.sourceEnd := by
  rw [localFourierGlobalPoint, Category.assoc, globalChartMap_source, ← Category.assoc]
  exact congrArg (· ≫ endTraitToProjectiveLine k φ.sourceEnd) (pullback.lift_fst _ _ _)

set_option maxHeartbeats 800000 in
private theorem rationalStrictPoint_comp_source (x : Spec (.of k) ⟶ pullback p b)
    (hx : x ≫ f = endClosedPoint k) :
    rationalStrictChartPoint x hx ≫ infiniteFourierSpecialToSource k =
      ρ ≫ x ≫ pullback.fst p b ≫
        ProjectiveSpace.map (ULift.{u} (Fin 2)) (fourierDualCompletion k).hom := by
  have e : infiniteFourierSpecialToSource k =
      (traitNearbyModel (endStrictRingHom k) f).i ≫ strictChartProjection (endStrictRingHom k) f ≫
        pullback.fst p b ≫ ProjectiveSpace.map (ULift.{u} (Fin 2)) (fourierDualCompletion k).hom :=
    (Category.assoc _ _ _).trans
      (congrArg ((traitNearbyModel (endStrictRingHom k) f).i ≫ ·) (Category.assoc _ _ _))
  rw [e]
  exact rationalStrictChartPoint_i_projection_assoc k x hx
    (pullback.fst p b ≫ ProjectiveSpace.map (ULift.{u} (Fin 2)) (fourierDualCompletion k).hom)

private theorem rationalStrictPoint_comp_target (x : Spec (.of k) ⟶ pullback p b)
    (hx : x ≫ f = endClosedPoint k) :
    rationalStrictChartPoint x hx ≫ infiniteFourierChartSpecialMap k =
      finiteFourierTargetPoint k := by
  apply pullback.hom_ext
  · simp only [infiniteFourierChartSpecialMap, finiteFourierTargetPoint, rationalStrictChartPoint,
      strictChartSpecialMap, strictChartMap, pullback.map, Category.assoc, pullback.lift_fst_assoc,
      pullback.lift_fst]
    apply pullback.hom_ext
    · simp only [Category.assoc, pullback.lift_fst_assoc, pullback.lift_fst, hx]
    · simp only [Category.assoc, pullback.lift_snd, Category.comp_id]
  · simp only [infiniteFourierChartSpecialMap, finiteFourierTargetPoint, rationalStrictChartPoint,
      strictChartSpecialMap, pullback.map, Category.assoc, pullback.lift_snd, Category.comp_id]

/-- The image in `D` of the geometric point over `(0, ∞')` is the origin `0` of `D`. -/
theorem infiniteFourierSpecialToSource_globalStrictPoint_zeroInfinity (y : Spec (.of (strictResidueRing k))) :
    infiniteFourierSpecialToSource k (localFourierGlobalStrictPoint k .zeroInfinity y) =
      endProjectivePoint k .zero := by
  rw [← Scheme.Hom.comp_apply, localFourierGlobalStrictPoint, rationalStrictPoint_comp_source]
  change (ρ ≫ (localFourierGlobalPoint k .zeroInfinity ≫
    pullback.fst _ _ ≫ ProjectiveSpace.map _ _)) y = _
  rw [globalPoint_comp_source, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply,
    endClosedPoint_eq_closedPoint]
  rfl

/-- The image in `D` of the geometric point over `(∞, ∞')` is the point `∞` of `D`. -/
theorem infiniteFourierSpecialToSource_globalStrictPoint_infinityInfinity (y : Spec (.of (strictResidueRing k))) :
    infiniteFourierSpecialToSource k (localFourierGlobalStrictPoint k .infinityInfinity y) =
      endProjectivePoint k .infinity := by
  rw [← Scheme.Hom.comp_apply, localFourierGlobalStrictPoint, rationalStrictPoint_comp_source]
  change (ρ ≫ (localFourierGlobalPoint k .infinityInfinity ≫
    pullback.fst _ _ ≫ ProjectiveSpace.map _ _)) y = _
  rw [globalPoint_comp_source, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply,
    endClosedPoint_eq_closedPoint]
  rfl

private theorem endProjectivePoint_infinity_not_mem_affineChart :
    endProjectivePoint k .infinity ∉ (ProjectiveLine.affineChart (Spec (.of k))).opensRange := by
  have h : endProjectivePoint k .infinity ∈
      Set.range (ProjectiveLine.infinity (Spec (.of k))).base :=
    ⟨IsLocalRing.closedPoint k, (endProjectivePoint_infinity k).symm⟩
  rw [ProjectiveLine.range_infinity] at h
  exact h

/-- The image of the closed pair `(0, ∞')` as a singular point of `𝔾_m` at `∞'`. -/
def gmOriginSingularPoint : infiniteFourierSingularPoints k (gmOpen k) :=
  ⟨localFourierGlobalStrictPoint k .zeroInfinity,
    rationalStrictPoint_comp_target k _ _, by
      intro y hy
      change infiniteFourierSpecialToSource k (localFourierGlobalStrictPoint k .zeroInfinity y) ∈
        Set.range ((gmOpen k).ι ≫ (fourierDualChart k).left).base at hy
      rw [infiniteFourierSpecialToSource_globalStrictPoint_zeroInfinity] at hy
      obtain ⟨q, hq⟩ := hy
      have h := (ProjectiveLine.affineChart (Spec (.of k))).isOpenEmbedding.injective
        (show ProjectiveLine.affineChart (Spec (.of k)) ((gmOpen k).ι q) =
            ProjectiveLine.affineChart (Spec (.of k))
              (endTraitToChart k .zero (IsLocalRing.closedPoint (endRing k))) from hq)
      exact endTraitToChart_closedPoint_not_mem_basicOpen k .zero (h ▸ q.2)⟩

/-- The image of the closed pair `(∞, ∞')` as a singular point of `𝔾_m` at `∞'`. -/
def gmInfinitySingularPoint : infiniteFourierSingularPoints k (gmOpen k) :=
  ⟨localFourierGlobalStrictPoint k .infinityInfinity,
    rationalStrictPoint_comp_target k _ _, by
      intro y hy
      change infiniteFourierSpecialToSource k (localFourierGlobalStrictPoint k .infinityInfinity y) ∈
        Set.range ((gmOpen k).ι ≫ (fourierDualChart k).left).base at hy
      rw [infiniteFourierSpecialToSource_globalStrictPoint_infinityInfinity] at hy
      obtain ⟨q, hq⟩ := hy
      exact endProjectivePoint_infinity_not_mem_affineChart k ⟨(gmOpen k).ι q, hq⟩⟩

private theorem originFactor_ne_infinityFactor : gmOriginSingularPoint k ≠ gmInfinitySingularPoint k := by
  intro h
  let := (isField_strictResidueRing (k := k)).toField
  let y : Spec (.of (strictResidueRing k)) := IsLocalRing.closedPoint (strictResidueRing k)
  have h' := congrArg (fun x : infiniteFourierSingularPoints k (gmOpen k) =>
    infiniteFourierSpecialToSource k (x.1 y)) h
  change infiniteFourierSpecialToSource k (localFourierGlobalStrictPoint k .zeroInfinity y) =
    infiniteFourierSpecialToSource k (localFourierGlobalStrictPoint k .infinityInfinity y) at h'
  rw [infiniteFourierSpecialToSource_globalStrictPoint_zeroInfinity, infiniteFourierSpecialToSource_globalStrictPoint_infinityInfinity] at h'
  exact endProjectivePoint_infinity_not_mem_affineChart k
    (h' ▸ ⟨endTraitToChart k .zero (IsLocalRing.closedPoint (endRing k)), rfl⟩)

end Points

section Comparison

variable {k : Type u} [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]

local notation "Λ" => Profinite.padicAlgClRingObj ℓ
local notation "s̄" => Spec (CommRingCat.of (strictResidueRing k))
local notation "A" => Over.left (fourierLine k)

set_option maxHeartbeats 600000 in
theorem nonempty_localFourierGlobalStalkIso_of_chartComparison (ψ : AddChar k (PadicAlgCl ℓ)) (φ : LocalFourierPhase)
    (hChart : LocalFourierChartComparisonStatement.{u}) :
    Nonempty (LocalFourierSystem k) ∧
      ∀ (K : Dᵇc(A)⟦Λ⟧) (V : ProEtale.LisseSheaf ℓ (puncturedEnd k .zero)),
        LocalFourierRepresentative ℓ K V φ →
        Nonempty (pointStalkCohomology Λ (φ.globalChart k)
          (localFourierGlobalVanishingCycles ℓ ψ φ K) (localFourierGlobalStrictPoint k φ) (-1) ≅
            localFourierStalk ℓ ψ φ (localFourierInput ℓ V)) := by
  obtain ⟨_, S, T, bc, _, hExchange⟩ := hChart k ℓ ψ φ
  refine ⟨⟨T⟩, fun K V e => ?_⟩
  obtain ⟨t, _, hCompare⟩ := hExchange K
  obtain ⟨θ, _, hΘ, _⟩ := hCompare V e
  let Θ := localFourierChartComparison ℓ ψ φ T bc K (e.shiftedSourceIso ℓ).hom t θ
  have : IsIso Θ := hΘ
  let G := R((toSpecZ s̄)_*⟦Λ⟧) ⋙ (condensedRingCoefficientSections Λ specZ).rightDerivedFunctor
  let e₁ := (leftDerivedUpperStarCompOfEq Λ (localFourierStrictPoint_comp k φ)).app
      (localFourierGlobalVanishingCycles ℓ ψ φ K) ≪≫
    L((localFourierStrictPoint k)^*⟦Λ⟧).mapIso (asIso Θ)
  let e₂ := pointStalkShiftIso Λ (localFourierChart k)
    (localFourierVanishingCycles ℓ ψ φ (localFourierInput ℓ V)) (localFourierStrictPoint k) 2
  exact ⟨(DerivedCategory.homologyFunctor _ (-1)).mapIso (G.mapIso e₁ ≪≫ e₂) ≪≫
    ((DerivedCategory.homologyFunctor _ 0).shiftIso (2 : ℤ) (-1) 1 (by norm_num)).app _⟩

end Comparison

/-- The chart comparison implies the two stationary-phase stalk identifications on `𝔾_m`. -/
def LocalFourierInfinityFactorsFromChartStatement : Prop :=
  LocalFourierChartComparisonStatement.{u} → LocalFourierInfinityFactorsStatement.{u}

/-- The chart comparison of Laumon (2.4.2.1) identifies the two stationary-phase factors
for `j_! F[1]` with their degree-one local Fourier stalks. -/
theorem localFourierInfinityFactors_of_chartComparison :
    LocalFourierInfinityFactorsFromChartStatement.{u} := by
  intro hChart k _ _ ℓ _ _ ψ _
  obtain ⟨hSystem, hOrigin⟩ := nonempty_localFourierGlobalStalkIso_of_chartComparison ℓ ψ .zeroInfinity hChart
  obtain ⟨_, hInfinity⟩ := nonempty_localFourierGlobalStalkIso_of_chartComparison ℓ ψ .infinityInfinity hChart
  refine ⟨hSystem, gmOriginSingularPoint k, gmInfinitySingularPoint k, originFactor_ne_infinityFactor k, fun F => ?_⟩
  exact ⟨hOrigin _ _ (zeroExtendedShift_originTraitIso ℓ F),
    hInfinity _ _ (zeroExtendedShift_puncturedInfinityIso ℓ F)⟩

end Langlands.Henniart.Laumon
