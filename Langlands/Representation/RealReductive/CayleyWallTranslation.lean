import Langlands.Representation.RealReductive.CayleySimpleWallShift
import Langlands.Representation.RealReductive.LimitTranslationComposition
import Langlands.Representation.RealReductive.CompactCartanSliceChamber
import Langlands.Representation.RealReductive.ConnectedCompactCartanReflection

/-! # A common translation for two limits along a simple wall -/

noncomputable section
set_option autoImplicit false
open Langlands.Archimedean
open scoped TensorProduct Langlands.RealReductive
namespace Langlands.RealReductive.RealReductiveGroup
attribute [local instance 100] LieRing.ofAssociativeRing
universe u v w
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G}
  {t : LieSubalgebra ℝ R.lieAlgebra} {Δ : Set (t →ₗ[ℝ] ℂ)}
  {lam μ β : t →ₗ[ℝ] ℂ} {π₁ π₂ F : HilbertRepresentation.{v,w} G}

open private exists_isSl2Triple_ellipticCartan from
  Langlands.Representation.RealReductive.EllipticCartanRootAlgebra

/-- A weight vector on the wall killed by the negative root space is also
killed by the positive root space in any finite-dimensional module. -/
theorem positive_root_apply_eq_zero_of_onWall (hI : R.IsInnerType) (ht : R.IsCompactCartan t)
    (hβ : R.IsRoot t β) (hz : μ (R.corootVector t β) = 0)
    {V : Type w} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {d : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ V} {x : V}
    (hx : x ∈ R.compactCartanWeightSpace d μ)
    (hk : ∀ Y ∈ R.rootSpace t (-β), d Y x = 0) (Y) (hY : Y ∈ R.rootSpace t β) :
    d Y x = 0 := by
  by_cases h0 : x = 0
  · simp [h0]
  obtain ⟨E, hE, D, hD, hs⟩ := exists_isSl2Triple_ellipticCartan R hI ht.isEllipticCartan hβ
  let : LieRingModule (Module.End ℂ V) V := LieRingModule.ofAssociativeModule
  let : LieModule ℂ (Module.End ℂ V) V := LieModule.ofAssociativeModule
  let : LieRingModule R.complexLieAlgebra V := LieRingModule.compLieHom V d
  let : LieModule ℂ R.complexLieAlgebra V := LieModule.compLieHom V d
  have hp : hs.symm.HasPrimitiveVectorWith x (0 : ℂ) := by
    refine ⟨h0, ?_, hk D hD⟩
    change d (-R.normalizedCartanCoroot β) x = _
    rw [map_neg, LinearMap.neg_apply, normalizedCartanCoroot, map_smul, LinearMap.smul_apply,
      R.mem_compactCartanWeightSpace.mp hx, hz, zero_smul, smul_zero, neg_zero]
  have hEx : d E x = 0 := by
    have h := hp.pow_toEnd_f_eq_zero_of_eq_nat (n := 0) (by simp)
    change (d E ^ (0 + 1)) x = 0 at h
    simpa using h
  have hsE : R.rootSpace t β = ℂ ∙ E :=
    eq_span_singleton_of_mem_of_finrank_eq_one
      (R.finrank_cartanRootSpace_eq_one ht.isThetaStableCartan hβ) hE hs.e_ne_zero
  rw [hsE] at hY
  obtain ⟨z, rfl⟩ := Submodule.mem_span_singleton.mp hY
  rw [map_smul, LinearMap.smul_apply, hEx, smul_zero]

/-- The adjacent set of roots obtained by reversing `β`. -/
def reversePositiveRoot {V : Type*} [Neg V] (Δ : Set V) (β : V) : Set V :=
  insert (-β) (Δ \ {β})

theorem IsDominant.reversePositiveRoot_of_zero (hd : R.IsDominant t Δ lam)
    (ht : R.IsCompactCartan t) (hz : R.rootPairing t lam β = 0) :
    R.IsDominant t (reversePositiveRoot Δ β) lam := by
  rintro γ (rfl | hγ)
  · rw [R.rootPairing_neg ht.2, hz, neg_zero]
  · exact hd γ hγ.1

variable [ConnectedSpace G]

/-- The same bottom vector works in both positive systems when its weight
vanishes on the coroot that changes sign. -/
theorem IsHilbertBottomFactor.reversePositiveRoot_of_zero
    (hF : R.IsHilbertBottomFactor Δ μ F) (ht : R.IsCompactCartan t)
    (hΔ : R.IsPositiveSystem t Δ) (hβ : β ∈ Δ)
    (hΔ' : R.IsPositiveSystem t (reversePositiveRoot Δ β)) (hz : μ (R.corootVector t β) = 0) :
    R.IsHilbertBottomFactor (reversePositiveRoot Δ β) μ F := by
  obtain ⟨hfd, hi, f, hf⟩ := hF
  have hw : f ∈ R.compactCartanWeightSpace (hilbertGKModule R F).lieAction μ :=
    hf.2.2.symm ▸ Submodule.mem_span_singleton_self f
  let : FiniteDimensional ℂ (hilbertGKModule R F).Space :=
    (R.finiteDimensionalHarishChandraEquiv F).symm.finiteDimensional
  refine ⟨hfd, hi, f, hf.1, R.compactCartanWeightSpaces_of_cyclic_lowestWeight ht hΔ' hw ?_
    (finiteDimensionalCyclicLieSubmodule_eq_top hi
      (isHarishChandraModuleOf_harishChandra R F.toFrechet) hf.1)⟩
  rintro γ (rfl | hγ)
  · rw [neg_neg]
    exact positive_root_apply_eq_zero_of_onWall R.isInnerType_of_connectedSpace ht
      (IsPositiveSystem.isRoot R t hΔ hβ) hz hw (hf.negative_root_apply hΔ β hβ)
  · exact hf.negative_root_apply hΔ γ hγ.1

/-- The block in a unitary translated limit may be taken using any positive
system, even if the limit itself uses a different one. -/
theorem IsUnitaryTranslatedLimit.equivalent_at
    {ht : R.IsCompactCartan t} {hΔ : R.IsPositiveSystem t Δ}
    {δ : HilbertRepresentation.{v,w} G} (h : R.IsUnitaryTranslatedLimit ht hΔ lam π₁ F δ)
    {Γ : Set (t →ₗ[ℝ] ℂ)} (hΓ : R.IsPositiveSystem t Γ) :
    (hilbertGKModule R δ).IsEquivalent ((hilbertGKModule R π₁).translation (hilbertGKModule R F)
      (R.compactCartanCentralCharacter ht hΓ lam) R.isInnerType_of_connectedSpace) := by
  rw [R.compactCartanCentralCharacter_eq_of_positiveSystems ht hΓ hΔ]
  exact h.2.2.2

/-- Simultaneously translate the two given limits along the wall by a single
tensor factor, assuming nondegeneracy of the two target data. -/
theorem exists_unitaryTranslatedLimits_of_adjacent
    (ht : R.IsCompactCartan t) (hΔ : R.IsPositiveSystem t Δ) (hβ : β ∈ Δ)
    (hd : R.IsDominant t Δ lam) (hz : R.rootPairing t lam β = 0)
    (hdμ : R.IsDominant t Δ μ) (hiμ : R.IsAnalyticallyIntegral t μ)
    (hzμ : μ (R.corootVector t β) = 0)
    (h₁ : R.IsLimitOfDiscreteSeries t (lam + μ) Δ π₁)
    (h₂ : R.IsLimitOfDiscreteSeries t (lam + μ) (reversePositiveRoot Δ β) π₂)
    (hn₁ : R.IsNondegenerateParameter t lam Δ)
    (hn₂ : R.IsNondegenerateParameter t lam (reversePositiveRoot Δ β)) :
    ∃ F δ₁ δ₂ : HilbertRepresentation.{v,w} G, R.IsHilbertBottomFactor Δ (-μ) F ∧
      R.IsUnitaryTranslatedLimit ht hΔ lam π₁ F δ₁ ∧
      R.IsUnitaryTranslatedLimit ht h₂.2.2.1 lam π₂ F δ₂ := by
  obtain ⟨F, hF⟩ := exists_hilbertBottomFactor.{u,v,w} ht hΔ hdμ hiμ
  have hΔ' := h₂.2.2.1
  have hF' := hF.reversePositiveRoot_of_zero ht hΔ hβ hΔ' (by rw [LinearMap.neg_apply, hzμ, neg_zero])
  have hdμ' := hdμ.reversePositiveRoot_of_zero ht (β := β) (by simp [rootPairing, hzμ])
  obtain ⟨δ₁, hh₁⟩ := exists_unitaryTranslatedLimit ht hΔ h₁ hd hn₁ hdμ hiμ hF
  obtain ⟨δ₂, hh₂⟩ := exists_unitaryTranslatedLimit ht hΔ' h₂
    (hd.reversePositiveRoot_of_zero ht hz) hn₂ hdμ' hiμ hF'
  exact ⟨F, δ₁, δ₂, hF, hh₁, hh₂⟩

/-- Move out along a single wall and translate both limits back to the
original parameter. Regularity on compact roots gives fine limits there. -/
theorem exists_fineTranslatedLimits_simpleWallShift
    (ht : R.IsCompactCartan t) (hΔ : R.IsPositiveSystem t Δ) (hs : IsSimpleRoot Δ β)
    (hd : R.IsDominant t Δ lam) (hz : R.rootPairing t lam β = 0)
    (hi : R.IsAnalyticallyIntegral t (lam - rho Δ)) (hr : R.IsRegularOnCompactRoots lam) :
    let μ := simpleWallShift Δ β
    ∃ (π₁ π₂ F δ₁ δ₂ : HilbertRepresentation.{v,w} G)
      (hΔ' : R.IsPositiveSystem t (reversePositiveRoot Δ β)),
      π₁.IsUnitary ∧ π₂.IsUnitary ∧ R.IsLimitOfDiscreteSeries t (lam + μ) Δ π₁ ∧
      R.IsLimitOfDiscreteSeries t (lam + μ) (reversePositiveRoot Δ β) π₂ ∧
      R.IsHilbertBottomFactor Δ (-μ) F ∧
      R.IsUnitaryTranslatedLimit ht hΔ lam π₁ F δ₁ ∧ R.IsUnitaryTranslatedLimit ht hΔ' lam π₂ F δ₂ ∧
      R.IsFineLimit δ₁ ∧ R.IsFineLimit δ₂ := by
  obtain ⟨π₁, π₂, hu₁, hu₂, h₁, h₂⟩ := exists_adjacent_limits_simpleWallShift.{u,v,w}
    ht hΔ hs hd hz hi (fun hc => hr β hc hz)
  obtain ⟨F, δ₁, δ₂, hF, hh₁, hh₂⟩ := exists_unitaryTranslatedLimits_of_adjacent ht hΔ hs.1 hd hz
    (isDominant_simpleWallShift ht hΔ hs R.isInnerType_of_connectedSpace)
    (isAnalyticallyIntegral_simpleWallShift ht hΔ hs) (simpleWallShift_apply_corootVector ht hΔ hs)
    h₁ h₂ (hr.nondegenerate _) (hr.nondegenerate _)
  exact ⟨π₁, π₂, F, δ₁, δ₂, h₂.2.2.1, hu₁, hu₂, h₁, h₂, hF, hh₁, hh₂,
    hr.isFineLimit hh₁.2.2.1 hh₁.2.1, hr.isFineLimit hh₂.2.2.1 hh₂.2.1⟩

end Langlands.RealReductive.RealReductiveGroup
