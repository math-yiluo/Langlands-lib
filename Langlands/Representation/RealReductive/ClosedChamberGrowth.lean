import Langlands.Representation.RealReductive.CoefficientAsymptoticsStatement
import Langlands.Analysis.LogarithmicPolynomialGrowth
import Langlands.Representation.RealReductive.CoefficientFaceLogarithmicExpansion
import Langlands.Representation.RealReductive.ShiftedChamberGrowth
import Langlands.Representation.RealReductive.ChamberGrowthNecessity
import Batteries.Tactic.OpenPrivate

/-! # Closed chamber growth from the leading exponents -/

noncomputable section

open Set
open scoped Classical Topology ContDiff Manifold
open Langlands.Analysis Langlands.LinearLieGroup

set_option autoImplicit false

namespace Langlands.RealReductive

open private exists_uniform_compactTranslate_bound from
  Langlands.Representation.RealReductive.ShiftedChamberGrowth

namespace ParabolicPair

open CoefficientExpansion

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} (P : ParabolicPair R)
  {I : Type u} [Fintype I] (hmin : P.IsMinimal) (e : Module.Basis I ℝ P.centralSplitRange)


local notation "Δ" => P.simpleRestrictedRoots
local notation "K" => R.maximalCompact × R.maximalCompact
local notation "L" => P.chamberLogarithmicCoordinates hmin e
local notation "point[" k "," H "]" => ((k.1 : G) * (P.splitPartExp H : G) * (k.2 : G))

/-- The exponential growth weight with a polynomial in the full signed coordinate norm. -/
def logarithmicChamberGrowthWeight (h : P.IsMinimal) (b : Module.Basis I ℝ P.centralSplitRange)
    (η : Module.Dual ℝ P.splitPart) (d : ℕ) (H : P.splitPart) : ℝ :=
  (1 + ‖P.chamberLogarithmicCoordinates h b H‖) ^ d * Real.exp (η H)

private theorem closed_of_active_nonpositive (S : Set Δ) (x : I ⊕ S → ℝ)
    (hx : ∀ i, x (Sum.inr i) ≤ 0) :
    P.chamberFaceJointDirection S L x ∈ P.closedPositiveChamber := by
  apply P.mem_closedPositiveChamber_iff_simpleRestrictedRoots.mpr
  intro i
  rw [← neg_nonpos, ← P.chamberLogarithmicCoordinates_inr hmin e]
  by_cases hi : i ∈ S
  · exact (P.chamberFaceJointDirection_coord_active S L x ⟨i, hi⟩).le.trans (hx _)
  · exact (P.chamberFaceJointDirection_coord_compl S L x ⟨i, hi⟩).le

private theorem coordinate_norm_le {ι κ : Type*} [Fintype ι] [Fintype κ]
    (x : ι → ℝ) (y : κ → ℝ) (h : ∀ i, ∃ j, x i = y j) : ‖x‖ ≤ ‖y‖ := by
  refine (pi_norm_le_iff_of_nonneg (x := x) (norm_nonneg y)).mpr fun i => ?_
  obtain ⟨j, hj⟩ := h i
  rw [hj]
  exact norm_le_pi_norm y j

private theorem decompose_face_coordinates (S : Set Δ) (H : P.splitPart) :
    let x := Sum.elim (L H ∘ Sum.inl) (fun j : S => L H (Sum.inr j.val))
    let z := fun j : (Sᶜ : Set Δ) => L H (Sum.inr j.val)
    P.chamberFaceJointDirection S L x + P.chamberFaceOffset S L z = H ∧ ‖x‖ ≤ ‖L H‖ := by
  intro x z
  constructor
  · rw [P.chamberFaceJointDirection_add_offset]
    apply (L).injective
    funext i
    obtain ⟨i, rfl⟩ := (P.chamberFaceLogarithmicIndex (I := I) S).surjective i
    rw [P.chamberFaceSplitMap_coord]
    rcases i with (i | j) | j <;> rfl
  · refine coordinate_norm_le x (L H) ?_
    rintro (i | j)
    · exact ⟨Sum.inl i, rfl⟩
    · exact ⟨Sum.inr j.val, rfl⟩

variable {f : G → ℂ} {E : CoefficientExpansion P (R.maximalCompact × R.maximalCompact)}

set_option maxHeartbeats 800000 in
/-- Growth for a single pair of compact translates in signed coordinates. -/
theorem exists_logarithmicChamberGrowthBound
    (hR : R.IsInnerType) (hz : IsEnvelopingCenterFiniteFunction R f)
    (hK : IsKBifiniteFunction R f) (hE : E.IsChamberExpansion f)
    (hfin : E.HasFiniteLeadingExponents) (η : Module.Dual ℝ P.splitPart)
    (hη : ∀ ν ∈ E.leadingExponents, ∀ H ∈ P.closedPositiveChamber, (ν H).re - P.rho H ≤ η H)
    (k : K) :
    ∃ C : ℝ, 0 < C ∧ ∀ H ∈ P.closedPositiveChamber,
      ‖f (point[k, H])‖ ≤ C * P.logarithmicChamberGrowthWeight hmin e η E.degreeBound H := by
  let root (H : P.splitPart) (j : Δ) := L H (Sum.inr j)
  let w := P.logarithmicChamberGrowthWeight hmin e η E.degreeBound
  have hw (H) : 0 ≤ w H := by unfold w logarithmicChamberGrowthWeight; positivity
  suffices hh : ∃ C : ℝ, 0 < C ∧ ∀ H, (∀ j, root H j ≤ 0) → ‖f (point[k, H])‖ ≤ C * w H by
    obtain ⟨C, hC, hb⟩ := hh
    refine ⟨C, hC, fun H hH => hb H (fun j => ?_)⟩
    unfold root
    rw [P.chamberLogarithmicCoordinates_inr]
    exact neg_nonpos.mpr (P.mem_closedPositiveChamber_iff_simpleRestrictedRoots.mp hH j)
  apply exists_uniform_bound_of_logarithmic_face_bounds root (fun H => ‖f (point[k, H])‖) w hw
  intro S y hy
  let D := P.chamberFaceJointDirection S L
  let O := P.chamberFaceOffset S L
  obtain ⟨W, r, p, hW, hyW, _hr, hD, hS, _, hsum, hmaj⟩ :=
    P.exists_coefficientFaceLogarithmicExpansionWithBounds S hmin e hR hz hK hE hfin k y hy
  obtain ⟨δ, hδ, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hW.mem_nhds hyW)
  let B := Metric.closedBall y δ ∩ {z | ∀ j, z j ≤ 0}
  have hB : IsCompact B := by
    apply (isCompact_closedBall _ _).inter_right
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun j => isClosed_le (continuous_apply j) continuous_const
  have hη' := E.exponents_sub_rho_le_of_leadingExponents_le hfin η hη
  have hθ (z) (hz : z ∈ B) (θ) (hθ : p θ z ≠ 0) (u : I ⊕ S → ℝ) (hu : ∀ i, u (Sum.inr i) ≤ 0) :
      (logarithmicExponentEvaluation θ u).re ≤ η (D u) := by
    obtain ⟨ν, hν, rfl⟩ := hS z (hball hz.1) hz.2 hθ
    rw [logarithmicExponentEvaluation_affineLogarithmicWeight, Complex.sub_re, Complex.ofReal_re]
    exact hη' ν hν _ (P.closed_of_active_nonpositive hmin e S u hu)
  obtain ⟨C, hC, hb⟩ := hmaj.exists_growth_bound (show B ⊆ _ from fun _ hz => ⟨hball hz.1, hz.2⟩) hB
    E.degreeBound hD (η.comp D) hθ
  have hO : Continuous (fun z => η (O z)) := by
    let M := η.comp (P.chamberFaceSplitMap S L).toLinearMap
    refine M.continuous_of_finiteDimensional.comp (f := fun z : (Sᶜ : Set Δ) → ℝ => (Sum.elim (0 : I → ℝ) z, (0 : S → ℝ))) ?_
    apply Continuous.prodMk _ continuous_const
    refine continuous_pi fun i => ?_
    cases i with
    | inl i => exact continuous_const
    | inr j => exact continuous_apply j
  obtain ⟨M, hM⟩ := hB.exists_bound_of_continuousOn hO.continuousOn
  refine ⟨C * Real.exp M, fun i => r i - 1, Metric.closedBall y δ,
    Metric.closedBall_mem_nhds _ hδ, ?_⟩
  intro H hH ha hnear
  let x := Sum.elim (L H ∘ Sum.inl) (fun j : S => root H j.val)
  let z := fun j : (Sᶜ : Set Δ) => root H j.val
  have hzB : z ∈ B := ⟨hnear, fun j => hH j.val⟩
  have he : D x + O z = H ∧ ‖x‖ ≤ ‖L H‖ := P.decompose_face_coordinates hmin e S H
  have hs := (hsum z (hball hnear) hzB.2 x (fun i => (ha i).trans_lt (sub_lt_self _ zero_lt_one))).2
  have hg := hb z hzB x ha _ hs
  have hexp : Real.exp (η (D x)) ≤ Real.exp M * Real.exp (η H) := by
    rw [← Real.exp_add, Real.exp_le_exp, ← he.1, map_add]
    have hm : -η (O z) ≤ M := (neg_le_abs _).trans (hM z hzB)
    linarith
  change ‖f (point[k, D x + O z])‖ ≤ C * (1 + ‖x‖) ^ E.degreeBound * Real.exp (η (D x)) at hg
  rw [he.1] at hg
  refine hg.trans ?_
  calc
    _ ≤ C * (1 + ‖L H‖) ^ E.degreeBound * (Real.exp M * Real.exp (η H)) := by
      gcongr
      exact he.2
    _ = _ := by unfold w logarithmicChamberGrowthWeight; ring

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra

private theorem exists_logarithmicCoordinates_norm_le_length :
    ∃ D : ℝ, 0 < D ∧ ∀ H : P.splitPart,
      ‖L H‖ ≤ D * R.cartanLength (P.splitPartExp H : G) := by
  let coord := P.chamberLogarithmicCoordinates hmin e
  let i := (P.splitPart.inclusion P.splitPart_le).codRestrict R.pSpace
    (fun H => R.mem_pSpace.mpr (P.dagger_eq H H.property))
  let j := (i.comp coord.symm.toLinearMap).toContinuousLinearMap
  have hj : Function.Injective j := by
    intro x y heq
    apply coord.symm.injective
    apply Subtype.ext
    exact congrArg (fun z : R.pSpace => ((z : R.lieAlgebra) : 𝔸)) heq
  obtain ⟨D, hD, hnorm⟩ := R.exists_norm_le_mul_cartanLength_exp j hj
  have heH (H : P.splitPart) : R.exp (j (coord H) : R.lieAlgebra) = (P.splitPartExp H : G) := by
    rw [P.coe_splitPartExp]
    congr 1
    exact Subtype.ext (congrArg (fun Z : P.splitPart => (Z : 𝔸)) (coord.symm_apply_apply H))
  exact ⟨D, hD, fun H => by simpa only [heH] using hnorm (coord H)⟩

set_option maxHeartbeats 800000 in
/-- The two-sided growth criterion, including the walls and both compact factors. -/
theorem growthCriterion (hmin : P.IsMinimal) (hR : R.IsInnerType)
    (hz : IsEnvelopingCenterFiniteFunction R f) (hK : IsKBifiniteFunction R f)
    (hE : E.IsChamberExpansion f) (hfin : E.HasFiniteLeadingExponents) : E.GrowthCriterion f := by
  intro η
  refine ⟨fun hη => ?_, E.leadingExponents_sub_rho_le_of_closedChamber_bound hE hfin⟩
  have hf : Continuous f := by
    let : ChartedSpace R.lieAlgebra G := R.expChartedSpace
    obtain ⟨V, d, w, hw, hs, hd, hc⟩ := hz
    exact hw ▸ (hs w).continuous
  let J := ULift.{u} (Fin (Module.finrank ℝ P.centralSplitRange))
  let b : Module.Basis J ℝ P.centralSplitRange :=
    (Module.finBasis ℝ P.centralSplitRange).reindex Equiv.ulift.symm
  obtain ⟨m, a, A, hA, ha⟩ := exists_uniform_compactTranslate_bound hf hK
  choose C hC hb using fun j =>
    P.exists_logarithmicChamberGrowthBound hmin b hR hz hK hE hfin η hη (a j)
  obtain ⟨D, hD, hlength⟩ := P.exists_logarithmicCoordinates_norm_le_length hmin b
  let M := max D 1
  let T := A * (∑ j, C j) * M ^ E.degreeBound
  refine ⟨max 1 T, E.degreeBound, lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
  intro H hH k₁ k₂
  have hnorm : (1 + ‖P.chamberLogarithmicCoordinates hmin b H‖) ^ E.degreeBound ≤
      M ^ E.degreeBound * (1 + R.cartanLength (P.splitPartExp H : G)) ^ E.degreeBound := by
    rw [← mul_pow, mul_add, mul_one]
    exact pow_le_pow_left₀ (by positivity) (add_le_add (le_max_right _ _)
      ((hlength H).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (R.cartanLength_nonneg _)))) _
  have hs : 0 ≤ ∑ j, C j := Finset.sum_nonneg fun j _ => (hC j).le
  have hl := R.cartanLength_nonneg (P.splitPartExp H : G)
  refine (ha (k₁, k₂) (P.splitPartExp H : G)).trans ?_
  calc
    _ ≤ A * ∑ j, C j * P.logarithmicChamberGrowthWeight hmin b η E.degreeBound H :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => hb j H hH) hA.le
    _ = A * (∑ j, C j) * (1 + ‖P.chamberLogarithmicCoordinates hmin b H‖) ^ E.degreeBound *
        Real.exp (η H) := by rw [← Finset.sum_mul, logarithmicChamberGrowthWeight]; ring
    _ ≤ A * (∑ j, C j) * (M ^ E.degreeBound *
        (1 + R.cartanLength (P.splitPartExp H : G)) ^ E.degreeBound) * Real.exp (η H) := by gcongr
    _ = T * (1 + R.cartanLength (P.splitPartExp H : G)) ^ E.degreeBound * Real.exp (η H) := by
      rw [← mul_assoc]
    _ ≤ _ := by gcongr; exact le_max_right _ _

end ParabolicPair
end Langlands.RealReductive
