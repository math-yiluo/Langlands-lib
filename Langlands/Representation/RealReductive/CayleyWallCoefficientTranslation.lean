import Langlands.Representation.RealReductive.ParabolicSplitSpectrum
import Langlands.Representation.RealReductive.CayleyTranslatedWall
import Langlands.Representation.RealReductive.CayleyWallInducedExpansions
import Langlands.Representation.RealReductive.InnerCartanTransport
import Langlands.Representation.RealReductive.CompactCartanDominantParameter

/-! # Downward translation of the inducing representation on a Cayley wall -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Langlands.Archimedean Langlands.LinearLieGroup MeasureTheory
open scoped Classical Langlands.RealReductive
namespace Langlands.RealReductive
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
universe u v w
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G}

namespace RealReductiveGroup.RealCartanRootTriple
attribute [local instance] connectedComponentNormal wallLeviExtension_normal
attribute [local irreducible] ParabolicPair.normalizedInduction
variable {h : LieSubalgebra ℝ R.lieAlgebra} {α : h →ₗ[ℝ] ℂ}
  (C : R.RealCartanRootTriple h α) (hh : R.IsThetaStableCartan h) (hα : R.IsRealCartanRoot h α)
  (ht : R.IsCompactCartan (C.inverseCayleyCartan hh.1)) (Q : ParabolicPair R)
  (hQ : Q.splitPart = (h.toSubmodule ⊓ R.pSpace).map R.lieAlgebra.toSubmodule.subtype)
  {lam : C.inverseCayleyCartan hh.1 →ₗ[ℝ] ℂ}
  {Δ : Set (C.inverseCayleyCartan hh.1 →ₗ[ℝ] ℂ)}
local notation "t" => C.inverseCayleyCartan (And.left hh)
local notation "β" => C.inverseCayleyRoot (And.left hh)
local notation "μ" => simpleWallShift Δ β
local notation "N" => C.inverseCayleyNormal (And.left hh)
local notation "L" => C.wallLeviForm hh Q hQ
local notation "ι" => Q.zeroLeviCartanInclusion zeroLeviLieAlgebra hh hQ

include ht in
/-- The transported form of a wall parameter has zero split restriction. -/
theorem splitWallParameter_eq_join {γ : t →ₗ[ℝ] ℂ} (hz : γ N = 0) :
    C.splitWallParameter hh γ = ParabolicPair.joinCartanWeight (Q.attachedCartanSplitting hh hQ) 0
      (L γ) := by
  have he := Q.isCartanLeviSplitting_attached hh hQ
  ext1 X
  obtain ⟨⟨a,Y⟩,rfl⟩ := (Q.attachedCartanSplitting hh hQ).surjective X
  have ha : (a : A) ∈ Submodule.span ℝ ({((C.coroot : R.lieAlgebra) : A)} : Set A) :=
    (C.splitPart_eq_corootSpan_of_compact hh ht Q hQ).le a.property
  obtain ⟨r,hr⟩ := Submodule.mem_span_singleton.mp ha
  have hx : Q.attachedCartanSplitting hh hQ (a,Y) = r • C.coroot + ι Y :=
    Subtype.ext (Subtype.ext ((he a Y).trans (congrArg₂ (· + ·) hr.symm
      (Q.coe_zeroLeviLieInclusion zeroLeviLieAlgebra Y).symm)))
  rw [ParabolicPair.joinCartanWeight_apply, hx, map_add, map_smul, C.splitWallParameter_coroot,
    hz, mul_zero, smul_zero, zero_add, show (0 : Q.ComplexDual) a = 0 from rfl, add_zero]
  rfl

include ht in
private theorem zero_normal_of_pairing {γ : t →ₗ[ℝ] ℂ} (hi : ∀ X, (γ X).re = 0)
    (hz : R.rootPairing t γ β = 0) : γ N = 0 := by
  apply Complex.ext
  · exact hi _
  · rw [← C.corootGenerator_inverseCayleyRoot hh ht,
      ← R.compactCartanCorootEvaluation_eq_im_generator, R.compactCartanCorootEvaluation_apply,
      hz, mul_zero, Complex.zero_im]

include ht in
/-- Both the inducing parameter and the bottom weight have vanishing split part. -/
theorem isSplitCartanShift_simpleWallShift [ConnectedSpace G]
    (hΔ : R.IsPositiveSystem t Δ) (hs : IsSimpleRoot Δ β)
    (hz : R.rootPairing t lam β = 0) (hi : R.IsAnalyticallyIntegral t (lam - rho Δ)) :
    ParabolicPair.IsSplitCartanShift (Q.attachedCartanSplitting hh hQ) (C.splitWallParameter hh)
      lam μ 0 0 (L (lam + μ)) (L (-μ)) := by
  have hl := C.zero_normal_of_pairing hh ht (R.re_eq_zero_of_isAnalyticallyIntegral_sub_rho ht hΔ hi) hz
  have hm := C.zero_normal_of_pairing hh ht
    (R.re_eq_zero_of_isAnalyticallyIntegral ht (isAnalyticallyIntegral_simpleWallShift ht hΔ hs))
    (rootPairing_simpleWallShift_self ht hΔ hs)
  constructor
  · apply C.splitWallParameter_eq_join hh ht Q hQ
    rw [LinearMap.add_apply, hl, hm, zero_add]
  · apply C.splitWallParameter_eq_join hh ht Q hQ
    rw [LinearMap.neg_apply, hm, neg_zero]

/-- The two infinitesimal characters and comparison after translation in the
zero split weight of the finite factor, all on the zero Levi. -/
def IsWallCoefficientTranslation (lam ξ : t →ₗ[ℝ] ℂ) (F : HilbertRepresentation.{v,max u v w} G)
    (σ τ : HilbertRepresentation.{v,max u v w} Q.zeroLeviSubgroup) (hM : Q.zeroLevi.IsInnerType) : Prop :=
  HasInfinitesimalCharacterOnHarishChandraModule Q.zeroLevi σ.toFrechet
    (C.wallLeviParameterCharacter hh Q hQ (lam + ξ)) ∧
  HasInfinitesimalCharacterOnHarishChandraModule Q.zeroLevi τ.toFrechet
    (C.wallLeviParameterCharacter hh Q hQ lam) ∧
  ((hilbertGKModule Q.zeroLevi σ).translation (Q.splitWeightFactor F 0)
    (C.wallLeviParameterCharacter hh Q hQ lam) hM).IsEquivalent (hilbertGKModule Q.zeroLevi τ)

variable [ConnectedSpace G]
  {σ τ : HilbertRepresentation.{v,max u v w} Q.zeroLeviSubgroup}
  {F : HilbertRepresentation.{v,max u v w} G} {hM : Q.zeroLevi.IsInnerType}

set_option maxHeartbeats 2400000 in
/-- A zero Levi comparison in split weight zero induces the comparison on
all of the translated block of the wall induction. -/
theorem translation_normalizedInduction_wall (hΔ : R.IsPositiveSystem t Δ) (hs : IsSimpleRoot Δ β)
    (hd : R.IsDominant t Δ lam) (hz : R.rootPairing t lam β = 0)
    (hi : R.IsAnalyticallyIntegral t (lam - rho Δ)) (hF : R.IsHilbertBottomFactor Δ (-μ) F)
    (hσ : IsAdmissibleLC σ.action Q.zeroLevi.maximalCompact)
    (hτ : IsAdmissibleLC τ.action Q.zeroLevi.maximalCompact)
    (htr : C.IsWallCoefficientTranslation hh Q hQ lam μ F σ τ hM) :
    ((hilbertGKModule R (Q.normalizedInduction σ 0)).translation (hilbertGKModule R F)
      (R.compactCartanCentralCharacter ht hΔ lam) R.isInnerType_of_connectedSpace).IsEquivalent
        (hilbertGKModule R (Q.normalizedInduction τ 0)) := by
  let : FiniteDimensional ℂ F.Space := hF.1
  let : FiniteDimensional ℂ (hilbertGKModule R F).Space :=
    (R.finiteDimensionalHarishChandraEquiv F).symm.finiteDimensional
  have hf : R.IsCartanWeightTransport ht hΔ hh.1 (hilbertGKModule R F).lieAction
      (C.splitWallParameter hh) := by
    have htF := R.isCartanWeightTransport_inverseCayley ht hΔ hh.1 C
          (R.isCartanWeightTransport_id ht hΔ (hilbertGKModule R F).lieAction)
    rw [LinearMap.comp_id] at htF
    exact htF
  have hm := C.isSplitCartanShift_simpleWallShift hh ht Q hQ hΔ hs hz hi
  have he := Q.isCartanLeviSplitting_attached hh hQ
  have hB := Q.zeroLeviCartan_isCompactCartan zeroLeviLieAlgebra hh hQ
  obtain ⟨X, hX, -⟩ := Q.zeroLevi.exists_isDominant_positiveRootsOf hB 0
  have hD : Q.zeroLevi.IsPositiveSystem _ (Q.zeroLevi.positiveRootsOf _ X) := ⟨X, hX, rfl⟩
  have hχ (γ : t →ₗ[ℝ] ℂ) : C.wallLeviParameterCharacter hh Q hQ γ =
      Q.zeroLevi.compactCartanCentralCharacter hB hD (L γ) :=
    Q.zeroLevi.cartanSliceParameterCharacter_compact hB hD _
  have hsum : L (lam + μ) + L (-μ) = L lam := by
    rw [← map_add, add_assoc, add_neg_cancel, add_zero]
  obtain ⟨hup, hlo, hblock⟩ := htr
  rw [hχ] at hup
  rw [hχ, ← hsum] at hlo hblock
  have heq := he.translation_normalizedInduction (F := F) (hc := ht) (hΔ := hΔ) (hh := hh.1)
    (f := C.splitWallParameter hh) hB hD hf R.isInnerType_of_connectedSpace hM hm
    (R.re_eq_zero_of_isAnalyticallyIntegral_sub_rho ht hΔ hi) hd hF σ τ hσ hτ hup hlo hblock
  rwa [zero_add] at heq

include hα in
set_option maxHeartbeats 1400000 in
/-- For a connected ambient group the coefficient comparison and the shifted
wall series suffice for the Cayley decomposition at the original parameter. -/
theorem hasCayleyDecomposition_of_wallCoefficientTranslation [MeasurableSpace G] [BorelSpace G]
    [Fintype (Q.zeroLeviSubgroup ⧸ C.wallLeviExtension hh ht Q hQ)]
    {m : Measure Q.zeroLevi.zeroGroup} [m.IsHaarMeasure]
    (hR : R.IsConnectedRealPoints) (hΔ : R.IsPositiveSystem t Δ) (hs : IsSimpleRoot Δ β)
    (hd : R.IsDominant t Δ lam) (hz : R.rootPairing t lam β = 0)
    (hi : R.IsAnalyticallyIntegral t (lam - rho Δ)) (hr : R.IsRegularOnCompactRoots lam)
    (hw : C.IsWallLeviSeries hh ht Q hQ m (strictParameterRoots ht (lam + μ)) β (lam + μ) σ)
    (hσ : Q.zeroLevi.IsIrreducibleDiscreteSeries σ) (hF : R.IsHilbertBottomFactor Δ (-μ) F)
    (hτ : Q.zeroLevi.IsIrreducibleDiscreteSeries τ) (hu : τ.IsUnitary)
    (htr : C.IsWallCoefficientTranslation hh Q hQ lam μ F σ τ hM) :
    Q.HasCayleyDecomposition τ 0 := by
  apply Q.hasCayleyDecomposition_of_wallTranslation τ 0 hR hτ hu (fun _ => rfl)
  exact ⟨inferInstance, inferInstance, h, α, C, hh, hα, ht, hQ, lam, Δ, hΔ, inferInstance,
    m, inferInstance, σ, F, hs, hd, hz, hi, hr, hw, hσ, hF,
    C.translation_normalizedInduction_wall hh ht Q hQ hΔ hs hd hz hi hF hσ.2.1 hτ.2.1 htr⟩

end RealReductiveGroup.RealCartanRootTriple
end Langlands.RealReductive
