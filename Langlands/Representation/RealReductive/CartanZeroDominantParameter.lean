import Langlands.Representation.RealReductive.CartanRootCharacterExponential
import Langlands.Representation.RealReductive.CartanZeroCoverParameter
import Langlands.Representation.RealReductive.CartanZeroRoots
import Langlands.Representation.RealReductive.CompactCartanDominantParameter

set_option autoImplicit false

noncomputable section

namespace Langlands.RealReductive.RealReductiveGroup

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup A G) {h : LieSubalgebra ℝ R.lieAlgebra} (hI : R.IsInnerType)

local notation "S" => R.zeroReductive hI
local notation "h₀" => R.zeroCartanSubalgebra hI h
local notation "res" => R.zeroCartanRootRestriction hI h

open Classical in
/-- Lift a finite system on the zero Cartan by precomposition with the Cartan projection. -/
def liftZeroCartanPositiveSystem (hh : R.IsCartanSubalgebra h)
    (Q : Finset (h₀ →ₗ[ℝ] ℂ)) : Finset (h →ₗ[ℝ] ℂ) :=
  Q.image fun β => β.comp (R.zeroCartanProjection hI hh)

private theorem mem_liftZeroCartanPositiveSystem (hh : R.IsCartanSubalgebra h)
    {Q : Finset (h₀ →ₗ[ℝ] ℂ)} (hQ : (S).IsCartanPositiveSystem h₀ Q) (α : h →ₗ[ℝ] ℂ) :
    α ∈ R.liftZeroCartanPositiveSystem hI hh Q ↔ R.IsCartanRoot h α ∧ res α ∈ Q := by
  classical
  rw [liftZeroCartanPositiveSystem, Finset.mem_image]
  constructor
  · rintro ⟨β, hβ, rfl⟩
    rw [R.zeroCartanRootRestriction_comp_projection hI hh]
    exact ⟨(R.isCartanRoot_comp_zeroCartanProjection_iff hI hh β).mpr (hQ.isCartanRoot hβ), hβ⟩
  · rintro ⟨hα, hmem⟩
    exact ⟨res α, hmem, (R.cartanRoot_eq_comp_zeroCartanProjection hI hh hα).symm⟩

/-- Lifting a positive system from the zero Cartan preserves the positive system axioms. -/
theorem isCartanPositiveSystem_liftZeroCartanPositiveSystem (hh : R.IsCartanSubalgebra h)
    {Q : Finset (h₀ →ₗ[ℝ] ℂ)} (hQ : (S).IsCartanPositiveSystem h₀ Q) :
    R.IsCartanPositiveSystem h (R.liftZeroCartanPositiveSystem hI hh Q) := by
  have hm := R.mem_liftZeroCartanPositiveSystem hI hh hQ
  have hneg {α : h →ₗ[ℝ] ℂ} (hα : R.IsCartanRoot h α) : R.IsCartanRoot h (-α) := by
    rw [R.cartanRoot_eq_comp_zeroCartanProjection hI hh hα, ← LinearMap.neg_comp,
      R.isCartanRoot_comp_zeroCartanProjection_iff]
    apply (hQ.1 _).mpr
    simpa only [neg_neg, or_comm] using
      (hQ.1 _).mp (R.isCartanRoot_zeroCartanRootRestriction hI hh hα)
  refine ⟨fun α => ?_, fun α ha hn => ?_, fun α ha β hb hab => ?_⟩
  · rw [hm, hm, map_neg]
    constructor
    · intro hα
      rcases (hQ.1 _).mp (R.isCartanRoot_zeroCartanRootRestriction hI hh hα) with ha | ha
      · exact Or.inl ⟨hα, ha⟩
      · exact Or.inr ⟨hneg hα, ha⟩
    · rintro (ha | ha)
      · exact ha.1
      · simpa only [neg_neg] using hneg ha.1
  · exact hQ.2.1 _ ((hm _).mp ha).2 (by simpa only [map_neg] using ((hm _).mp hn).2)
  · refine (hm _).mpr ⟨hab, ?_⟩
    rw [map_add]
    apply hQ.2.2 _ ((hm _).mp ha).2 _ ((hm _).mp hb).2
    simpa only [map_add] using R.isCartanRoot_zeroCartanRootRestriction hI hh hab

/-- Restriction recovers the finite system lifted by the Cartan projection. -/
theorem zeroCartanPositiveSystem_liftZeroCartanPositiveSystem (hh : R.IsCartanSubalgebra h)
    (Q : Finset (h₀ →ₗ[ℝ] ℂ)) :
    R.zeroCartanPositiveSystem hI h (R.liftZeroCartanPositiveSystem hI hh Q) = Q := by
  classical
  rw [zeroCartanPositiveSystem, liftZeroCartanPositiveSystem, Finset.image_image]
  have he : res ∘ (fun β => β.comp (R.zeroCartanProjection hI hh)) = id :=
    funext (R.zeroCartanRootRestriction_comp_projection hI hh)
  rw [he, Finset.image_id]

variable {R}

open Classical in
/-- The change of positive half sum is the sum of the newly positive roots. -/
theorem rhoFunctional_sub_eq_sum_sdiff {P Q : Finset (h →ₗ[ℝ] ℂ)}
    (hP : R.IsCartanPositiveSystem h P) (hQ : R.IsCartanPositiveSystem h Q) :
    R.rhoFunctional h Q - R.rhoFunctional h P = ∑ α ∈ Q \ P, α := by
  have hp := prod_mul_prod_sdiff_sq hP hP hQ Multiplicative.ofAdd
    (fun α _ => ofAdd_neg α)
  have he : (∑ β ∈ P, β) + (2 : ℝ) • ∑ β ∈ Q \ P, β = ∑ β ∈ Q, β := by
    simpa only [toAdd_mul, toAdd_pow, toAdd_prod, toAdd_ofAdd,
      ofNat_smul_eq_nsmul] using congrArg Multiplicative.toAdd hp
  unfold rhoFunctional
  rw [← he, smul_add, inv_smul_smul₀ (by norm_num : (2 : ℝ) ≠ 0), add_sub_cancel_left]

/-- The positive-system shift character exponentiates the difference of the two half sums. -/
theorem rhoShiftCharacter_cartanZeroExp (hR : R.IsConnectedRealPoints) (hh : R.IsThetaStableCartan h)
    {P Q : Finset (h →ₗ[ℝ] ℂ)} (hP : R.IsCartanPositiveSystem h P)
    (hQ : R.IsCartanPositiveSystem h Q) (Y : R.cartanZeroLieAlgebra h) :
    (R.rhoShiftCharacter h P Q (R.cartanZeroExpToSubgroup hR hh.1 Y) : ℂ) =
      Complex.exp ((R.rhoFunctional h Q - R.rhoFunctional h P) (R.cartanZeroToCartan h Y)) := by
  classical
  rw [rhoShiftCharacter_apply, Units.coe_prod, rhoFunctional_sub_eq_sum_sdiff hP hQ,
    LinearMap.sum_apply, Complex.exp_sum]
  refine Finset.prod_congr rfl fun α ha => ?_
  exact R.cartanRootCharacter_cartanZeroExp hR hh (hQ.isCartanRoot (Finset.mem_sdiff.mp ha).1) Y

variable (R)

/-- Changing the positive system on the ambient Cartan preserves analytic integrality of
the restricted parameter shifted by the new half sum. -/
theorem isAnalyticallyIntegral_zeroCartan_shift_of_isRhoCoverDifferential
    (hR : R.IsConnectedRealPoints) (hh : R.IsThetaStableCartan h)
    {P Q : Finset (h →ₗ[ℝ] ℂ)}
    (hP : R.IsCartanPositiveSystem h P) (hQ : R.IsCartanPositiveSystem h Q)
    {η : R.rhoCover h P →* ℂˣ} {lam : h →ₗ[ℝ] ℂ}
    (hη : R.IsGenuineRhoCoverCharacter h P η) (hLam : R.IsRhoCoverDifferential h P η lam) :
    (S).IsAnalyticallyIntegral h₀ (res (lam - R.rhoFunctional h Q)) := by
  obtain ⟨ξ, hξ, hDiff⟩ := R.isAnalyticallyIntegral_zeroCartan_of_isRhoCoverDifferential
    hI hh.1 hη hLam
  have hB : (S).compactCartanSubgroup h₀ ≤ R.cartanSubgroup h := by
    rw [R.compactCartanSubgroup_zeroCartanSubalgebra hI hh.1]
    exact inf_le_left
  let i := Subgroup.inclusion hB
  have hi : Continuous i := continuous_subtype_val.subtype_mk _
  refine ⟨ξ * (R.rhoShiftCharacter h Q P).comp i,
    hξ.mul ((continuous_rhoShiftCharacter Q P).comp hi), ?_⟩
  intro X b hb
  have he : i b = R.cartanZeroExpToSubgroup hR hh.1
      (R.zeroCartanToCartanZeroLieAlgebra hI h X) := by
    apply Subtype.ext
    change (b : R.zeroGroup) = R.cartanZeroExp h _
    rwa [R.cartanZeroExp_zeroCartanToCartanZeroLieAlgebra]
  change (ξ b : ℂ) * (R.rhoShiftCharacter h Q P (i b) : ℂ) =
    Complex.exp (res (lam - R.rhoFunctional h Q) X)
  rw [hDiff X b hb, he, rhoShiftCharacter_cartanZeroExp hR hh hQ hP,
    R.cartanZeroToCartan_zeroCartanToCartanZeroLieAlgebra, ← Complex.exp_add]
  congr 1
  change (lam - R.rhoFunctional h P) (R.zeroCartanInclusion hI h X) +
    (R.rhoFunctional h P - R.rhoFunctional h Q) (R.zeroCartanInclusion hI h X) =
      (lam - R.rhoFunctional h Q) (R.zeroCartanInclusion hI h X)
  simp only [LinearMap.sub_apply]
  abel

/-- The restriction of a genuine differential on an elliptic Cartan has a dominant positive
system with integral shift, lifted from the zero Cartan to the ambient Cartan. -/
theorem exists_dominant_zeroCartan_of_isRhoCoverDifferential
    (hR : R.IsConnectedRealPoints) (hh : R.IsEllipticCartan h)
    {P : Finset (h →ₗ[ℝ] ℂ)} (hP : R.IsCartanPositiveSystem h P)
    {η : R.rhoCover h P →* ℂˣ} {lam : h →ₗ[ℝ] ℂ}
    (hη : R.IsGenuineRhoCoverCharacter h P η) (hLam : R.IsRhoCoverDifferential h P η lam) :
    ∃ (X : h₀) (Q : Finset (h →ₗ[ℝ] ℂ)),
      (S).IsRegularElement h₀ X ∧ (S).IsDominant h₀ ((S).positiveRootsOf h₀ X) (res lam) ∧
      R.IsCartanPositiveSystem h Q ∧
      (R.zeroCartanPositiveSystem hI h Q : Set (h₀ →ₗ[ℝ] ℂ)) = (S).positiveRootsOf h₀ X ∧
      (S).IsAnalyticallyIntegral h₀ (res lam - rho ((S).positiveRootsOf h₀ X)) := by
  have ht := R.isCompactCartan_zeroCartanSubalgebra hI hh
  obtain ⟨X, hX, hDom⟩ := (S).exists_isDominant_positiveRootsOf ht (res lam)
  let Q₀ := (S).compactCartanPositiveFinset ht X
  let Q := R.liftZeroCartanPositiveSystem hI hh.1.1 Q₀
  have hQ : R.IsCartanPositiveSystem h Q := R.isCartanPositiveSystem_liftZeroCartanPositiveSystem
    hI hh.1.1 ((S).isCartanPositiveSystem_compactCartanPositiveFinset ht hX)
  have hRes : R.zeroCartanPositiveSystem hI h Q = Q₀ :=
    R.zeroCartanPositiveSystem_liftZeroCartanPositiveSystem hI hh.1.1 Q₀
  have hRoots : (Q₀ : Set (h₀ →ₗ[ℝ] ℂ)) = (S).positiveRootsOf h₀ X :=
    (S).coe_compactCartanPositiveFinset ht X
  refine ⟨X, Q, hX, hDom, hQ, by rw [hRes, hRoots], ?_⟩
  rw [← hRoots, (S).rho_coe_finset_eq_rhoFunctional, ← hRes,
    R.rhoFunctional_zeroCartanPositiveSystem hI hh.1.1 hQ, ← map_sub]
  exact R.isAnalyticallyIntegral_zeroCartan_shift_of_isRhoCoverDifferential hI hR hh.1 hP hQ hη hLam

end Langlands.RealReductive.RealReductiveGroup
