import Langlands.Representation.RealReductive.ParabolicSplitIsolatedLine
import Langlands.Representation.RealReductive.CayleyWallSplitSign

/-! # The connected coefficient of a translated wall induction -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Langlands.Archimedean Langlands.Algebra Langlands.LinearLieGroup MeasureTheory
open scoped Classical Langlands.RealReductive TensorProduct
namespace Langlands.RealReductive
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
universe u v w
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G}

namespace GKModule
variable {t : LieSubalgebra ℝ R.lieAlgebra} {Δ : Set (t →ₗ[ℝ] ℂ)}
  {ht : R.IsCompactCartan t} {hΔ : R.IsPositiveSystem t Δ}
  {F : GKModule.{u,v,w} R}
local notation "D" => R.identityComponent
local notation "e" => R.identityComponentCartanEquiv t
local notation "L" => R.identityComponentCartanFormEquiv t
local notation "T" => R.identityComponentCartanSubalgebra t
local notation "hT" => R.isCompactCartan_identityComponentCartanSubalgebra ht
local notation "hP" => R.isPositiveSystem_identityComponentCartanFormEquiv hΔ

theorem compactCartanWeightSpace_restrictComponent (F : GKModule.{u,v,w} R) (γ : t →ₗ[ℝ] ℂ) :
    (D).compactCartanWeightSpace F.restrictComponent.lieAction (L γ) =
      R.compactCartanWeightSpace F.lieAction γ := by
  have h (Y : t) : F.restrictComponent.lieAction ((1 : ℂ) ⊗ₜ[ℝ] (e Y : (D).lieAlgebra)) =
      F.lieAction ((1 : ℂ) ⊗ₜ[ℝ] (Y : R.lieAlgebra)) := by
    rw [← F.restrictComponent_lie, LieEnvelopingEquiv.complex_tmul]
    rfl
  ext1 x
  rw [(D).mem_compactCartanWeightSpace, R.mem_compactCartanWeightSpace]
  constructor
  · intro hx Y
    simpa only [h, R.identityComponentCartanFormEquiv_apply, LieEquiv.symm_apply_apply] using hx (e Y)
  · intro hx Z
    obtain ⟨Y,rfl⟩ := (e).surjective Z
    change F.restrictComponent.lieAction ((1 : ℂ) ⊗ₜ[ℝ] (e Y : (D).lieAlgebra)) x = L γ (e Y) • x
    rw [h, R.identityComponentCartanFormEquiv_apply, LieEquiv.symm_apply_apply]
    exact hx Y

private theorem compactCharacter_pullback
    (γ : t →ₗ[ℝ] ℂ) :
    R.compactCartanCentralCharacter ht hΔ γ = R.componentCharacterPullback
      ((D).compactCartanCentralCharacter hT hP (L γ)) := by
  have hr := R.representsCartanCharacter_identityComponent ht.1
    ((D).cartanSliceParameterCharacter_compact hT hP (L γ))
  have he : (L γ).comp (e).toLinearEquiv.toLinearMap = γ := by
    ext1 Y
    change γ ((e).symm (e Y)) = _
    rw [LieEquiv.symm_apply_apply]
  rw [he] at hr
  exact (R.cartanSliceParameterCharacter_compact ht hΔ γ).symm.trans hr

/-- Restricting to the identity component preserves the isolated line and
the character separation condition. -/
theorem IsIsolatedBottomLine.restrictComponent {seed η : t →ₗ[ℝ] ℂ}
    (h : F.IsIsolatedBottomLine ht hΔ seed η) :
    F.restrictComponent.IsIsolatedBottomLine hT hP (L seed) (L η) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply top_unique
    rw [← h.1]
    refine iSup_le fun γ => ?_
    rw [← F.compactCartanWeightSpace_restrictComponent γ]
    exact le_iSup _ (L γ)
  · rw [F.compactCartanWeightSpace_restrictComponent]
    exact h.2.1
  · rintro _ ⟨α,hα,rfl⟩
    rw [← map_neg, ← map_add, F.compactCartanWeightSpace_restrictComponent]
    exact h.2.2.1 α hα
  · intro γ
    obtain ⟨α,rfl⟩ := (L).surjective γ
    rw [F.compactCartanWeightSpace_restrictComponent, ← map_add, ← map_add]
    intro hn he
    apply congrArg (L)
    apply h.2.2.2 _ hn
    rw [compactCharacter_pullback (ht := ht) (hΔ := hΔ), compactCharacter_pullback (ht := ht) (hΔ := hΔ), he]

set_option maxHeartbeats 1000000 in
/-- Translating a discrete series with an isolated line gives a limit at
the target parameter, which may be singular. -/
theorem IsIsolatedBottomLine.exists_limit [ConnectedSpace G] [FiniteDimensional ℂ F.Space]
    {lam μ : t →ₗ[ℝ] ℂ} (h : F.IsIsolatedBottomLine ht hΔ (lam + μ) (-μ))
    (hd : R.IsDominant t Δ lam) (hdμ : R.IsDominant t Δ μ) (hiμ : R.IsAnalyticallyIntegral t μ)
    [MeasurableSpace R.zeroGroup] [BorelSpace R.zeroGroup] {m : Measure R.zeroGroup}
    {π : HilbertRepresentation.{v,w} G} (hπ : R.IsDiscreteSeriesOfParameter t (lam + μ) m π) :
    ∃ δ : HilbertRepresentation.{v,w} G, R.IsLimitOfDiscreteSeries t lam Δ δ ∧
      ((hilbertGKModule R π).translation F (R.compactCartanCentralCharacter ht hΔ lam)
        R.isInnerType_of_connectedSpace).IsEquivalent (hilbertGKModule R δ) := by
  have hp := R.positiveRootsOfForm_add_eq_of_dominant t ht hΔ hd hdμ hπ.2.2.1
  have hχ := R.hasSpecifiedInfinitesimalCharacter_of_isDiscreteSeriesOfParameter ht hΔ hπ hp
  have hu : π.IsUnitary := fun g => hπ.2.2.2.2.2.1.1
    ⟨g, (R.zeroGroup_eq_top_of_isCompactCartan ht).ge trivial⟩
  have ha := R.isAdmissible_of_isIrreducible_isUnitary π hπ.2.2.2.2.1 hu
  have hI := R.isInnerType_of_connectedSpace
  obtain ⟨E,hE,htr⟩ := h.exists_translation_factor (hilbertGKModule R π) hI hχ
  rw [add_assoc, add_neg_cancel, add_zero] at htr
  let : FiniteDimensional ℂ E.Space := hE.1
  obtain ⟨δ,-,he⟩ := exists_admissibleHilbertModel_translation π E ha hI
    (R.compactCartanCentralCharacter ht hΔ lam)
  exact ⟨δ, (RealReductiveGroup.isLimitOfDiscreteSeries_iff_downwardTranslation ht hΔ hd).mpr
    ⟨μ, hiμ, hdμ, inferInstance, inferInstance, m, π, hπ, E, hE, he.symm⟩, htr.trans he⟩

end GKModule

namespace RealReductiveGroup.RealCartanRootTriple
variable {h : LieSubalgebra ℝ R.lieAlgebra} {α : h →ₗ[ℝ] ℂ}
  (C : R.RealCartanRootTriple h α) (hh : R.IsThetaStableCartan h) (hα : R.IsRealCartanRoot h α)
  (ht : R.IsCompactCartan (C.inverseCayleyCartan hh.1)) (Q : ParabolicPair R)
  (hQ : Q.splitPart = (h.toSubmodule ⊓ R.pSpace).map R.lieAlgebra.toSubmodule.subtype)
  {S : Finset (C.inverseCayleyCartan hh.1 →ₗ[ℝ] ℂ)} {lam : C.inverseCayleyCartan hh.1 →ₗ[ℝ] ℂ}
local notation "T" => C.inverseCayleyCartan (And.left hh)
local notation "β" => C.inverseCayleyRoot (And.left hh)
local notation "Δ" => ((insert β S : Finset _) : Set (T →ₗ[ℝ] ℂ))
local notation "μ" => simpleWallShift Δ β
local notation "H" => Subgroup.connectedComponentOfOne Q.zeroLeviSubgroup
local notation "D" => Q.zeroLevi.identityComponent
local notation "B" => Q.zeroLeviCartan zeroLeviLieAlgebra h
local notation "t₁" => Q.zeroLevi.identityComponentCartanSubalgebra B
local notation "hB" => Q.zeroLeviCartan_isCompactCartan zeroLeviLieAlgebra hh hQ
local notation "h₁" => Q.zeroLevi.isCompactCartan_identityComponentCartanSubalgebra hB
local notation "L" => C.wallLeviConnectedParameter hh Q hQ
local notation "V" => (C.wallLeviPositiveRoots hh Q hQ S β : Set (B →ₗ[ℝ] ℂ))

/-- The chamber on the connected zero Levi obtained from the positive roots
orthogonal to the wall. -/
def wallLeviConnectedPositiveRoots (S : Finset (T →ₗ[ℝ] ℂ)) : Set (t₁ →ₗ[ℝ] ℂ) :=
  Q.zeroLevi.identityComponentCartanFormEquiv B ''
    (C.wallLeviPositiveRoots hh Q hQ S β : Set (B →ₗ[ℝ] ℂ))

include ht in
theorem isSplitPositiveLift_wallLevi (hΔ : R.IsPositiveSystem T Δ) :
    ParabolicPair.IsSplitPositiveLift (Q.attachedCartanSplitting hh hQ) (C.splitWallParameter hh) Δ V := by
  intro γ hγ
  obtain ⟨δ,hδ,rfl⟩ := Finset.mem_image.mp hγ
  obtain ⟨hp,hz⟩ := (C.mem_wallOrthogonalRoots_iff hh ht hΔ (C.corootGenerator_inverseCayleyRoot hh ht) δ).mp hδ
  exact ⟨δ,hp,C.splitWallParameter_eq_join hh ht Q hQ hz⟩

variable [ConnectedSpace G] {F : HilbertRepresentation.{v,max u v w} G}
local notation "Γ" => C.wallLeviConnectedPositiveRoots hh Q hQ S

include hα ht in
set_option maxHeartbeats 2500000 in
/-- The full connected coefficient block is a limit at the prescribed
parameter, even when that parameter is singular on the zero Levi. -/
theorem exists_limit_connectedWallCoefficientBlock
    (hΔ : R.IsPositiveSystem T Δ) (hs : IsSimpleRoot Δ β)
    (hd : R.IsDominant T Δ lam) (hz : R.rootPairing T lam β = 0)
    (hi : R.IsAnalyticallyIntegral T (lam - rho Δ)) (hF : R.IsHilbertBottomFactor Δ (-μ) F)
    (hM : Q.zeroLevi.IsInnerType)
    [MeasurableSpace (D).zeroGroup] [BorelSpace (D).zeroGroup] {m : Measure (D).zeroGroup}
    {σ : HilbertRepresentation.{v,max u v w} H}
    (hσ : (D).IsDiscreteSeriesOfParameter t₁ (L (lam + μ)) m σ) :
    ∃ τ : HilbertRepresentation.{v,max u v w} H, (D).IsLimitOfDiscreteSeries t₁ (L lam) Γ τ ∧
      (C.connectedWallCoefficientBlock hh Q hQ lam F σ hM).IsEquivalent (hilbertGKModule (D) τ) := by
  let : ConnectedSpace H := isConnected_iff_connectedSpace.mp isConnected_connectedComponent
  let : FiniteDimensional ℂ F.Space := hF.1
  let : FiniteDimensional ℂ (hilbertGKModule R F).Space :=
    (R.finiteDimensionalHarishChandraEquiv F).symm.finiteDimensional
  have hf : R.IsCartanWeightTransport ht hΔ hh.1 (hilbertGKModule R F).lieAction
      (C.splitWallParameter hh) := by
    have htF := R.isCartanWeightTransport_inverseCayley ht hΔ hh.1 C
      (R.isCartanWeightTransport_id ht hΔ (hilbertGKModule R F).lieAction)
    rw [LinearMap.comp_id] at htF
    exact htF
  have hinj : Function.Injective (C.splitWallParameter hh) :=
    Function.LeftInverse.injective (g := C.inverseCayleyForm hh.1) (C.inverseCayleyForm_splitWallParameter hh)
  have hg := C.corootGenerator_inverseCayleyRoot hh ht
  have hV := C.wallLeviPositiveRoots_isPositiveSystem hh hα ht Q hQ hΔ hg
  have hΓ : (D).IsPositiveSystem t₁ Γ := Q.zeroLevi.isPositiveSystem_identityComponentCartanFormEquiv hV
  have hm := C.isSplitCartanShift_simpleWallShift hh ht Q hQ hΔ hs hz hi
  have he := Q.isCartanLeviSplitting_attached hh hQ
  have hl := he.isIsolatedBottomLine_splitWeightFactor (F := F) hB hV hf hinj
    (C.isSplitPositiveLift_wallLevi hh ht Q hQ hΔ) hm
    (R.re_eq_zero_of_isAnalyticallyIntegral_sub_rho ht hΔ hi) hd hF
  have hl' := hl.restrictComponent
  have ha : L (lam + μ) = L lam + L μ := by unfold wallLeviConnectedParameter; rw [map_add, map_add]
  have hn : L (-μ) = -(L μ) := by unfold wallLeviConnectedParameter; rw [map_neg, map_neg]
  change (Q.splitWeightFactor F 0).restrictComponent.IsIsolatedBottomLine h₁ hΓ (L (lam + μ)) (L (-μ)) at hl'
  rw [ha, hn] at hl'
  rw [ha] at hσ
  have hd₀ : (D).IsDominant t₁ Γ (L lam) := Q.zeroLevi.isDominant_identityComponentCartanFormEquiv
    (And.left hB) (C.isDominant_wallLeviForm hh hα ht Q hQ hΔ hg hd)
  have hd₁ : (D).IsDominant t₁ Γ (L μ) := Q.zeroLevi.isDominant_identityComponentCartanFormEquiv
    (And.left hB) (C.isDominant_wallLeviForm hh hα ht Q hQ hΔ hg
      (isDominant_simpleWallShift ht hΔ hs R.isInnerType_of_connectedSpace))
  have hi₁ : (D).IsAnalyticallyIntegral t₁ (L μ) := Q.zeroLevi.isAnalyticallyIntegral_identityComponentCartanSubalgebra
    (C.isAnalyticallyIntegral_wallLeviForm hh hα ht Q hQ (isAnalyticallyIntegral_simpleWallShift ht hΔ hs))
  obtain ⟨τ,hτ,heq⟩ := hl'.exists_limit hd₀ hd₁ hi₁ hσ
  refine ⟨τ,hτ,?_⟩
  have hχ : C.connectedWallLeviCharacter hh Q hQ lam =
      (D).compactCartanCentralCharacter h₁ hΓ (L lam) :=
    (D).cartanSliceParameterCharacter_compact h₁ hΓ _
  unfold connectedWallCoefficientBlock
  rw [hχ]
  exact heq

end RealReductiveGroup.RealCartanRootTriple
end Langlands.RealReductive
