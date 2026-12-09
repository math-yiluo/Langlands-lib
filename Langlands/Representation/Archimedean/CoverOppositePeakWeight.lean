import Langlands.Representation.Archimedean.CoverOppositePeakCompression
import Mathlib.Analysis.InnerProductSpace.NormDet

/-!
# A compact weight from the opposite compression

The determinant of the compressed inverse is the volume factor of a
contraction for the trace inner product. Its square is bounded by one.
-/

set_option autoImplicit false

noncomputable section

open scoped BigOperators InnerProductSpace

namespace Langlands.RealReductive.ParabolicPair

open Langlands.LinearLieGroup

private theorem sq_det_le_one_and_eq_iff
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (T : E →ₗ[ℝ] E) (hT : ∀ x, ‖T x‖ ≤ ‖x‖) :
    T.det ^ 2 ≤ 1 ∧ (T.det ^ 2 = 1 ↔ ∀ x, ‖T x‖ = ‖x‖) := by
  let A := T.adjoint ∘ₗ T
  have hs : A.IsSymmetric := T.isSymmetric_adjoint_comp_self
  let n := Module.finrank ℝ E
  let b := hs.eigenvectorBasis (n := n) rfl
  let e : Fin n → ℝ := hs.eigenvalues rfl
  have hnorm (x : E) : ⟪A x, x⟫_ℝ = ‖T x‖ ^ 2 := by
    exact (T.adjoint_inner_left x (T x)).trans (real_inner_self_eq_norm_sq _)
  have heigen (i : Fin n) : e i = ‖T (b i)‖ ^ 2 := by
    rw [← hnorm]
    change e i = ⟪A (hs.eigenvectorBasis rfl i), b i⟫_ℝ
    rw [hs.apply_eigenvectorBasis rfl i, real_inner_smul_left, real_inner_self_eq_norm_sq,
      b.norm_eq_one, one_pow, mul_one, RCLike.ofReal_real_eq_id]
    rfl
  have hlo (i : Fin n) : 0 ≤ e i := by rw [heigen]; exact sq_nonneg _
  have hhi (i : Fin n) : e i ≤ 1 := by
    rw [heigen, ← one_pow 2]
    have h := hT (b i)
    rw [b.norm_eq_one] at h
    exact (sq_le_sq₀ (norm_nonneg _) zero_le_one).2 h
  have hdet : T.det ^ 2 = ∏ i, e i := by
    have h := T.normDet_sq
    simp only [T.normDet_eq_abs_det, sq_abs] at h
    exact h.trans (hs.det_eq_prod_eigenvalues rfl)
  refine ⟨hdet.trans_le (Finset.prod_le_one₀ (fun i _ => hlo i) (fun i _ => hhi i)), ?_⟩
  constructor
  · intro h
    have he (i : Fin n) : e i = 1 := by
      classical
      apply le_antisymm (hhi i)
      calc
        1 = ∏ j, e j := h.symm.trans hdet
        _ ≤ ∏ j ∈ ({i} : Finset (Fin n)), e j :=
          Finset.prod_mono_of_subset_of_le_one₀ (Finset.subset_univ _)
            (fun j _ => hlo j) (fun _ _ => le_rfl) (fun j _ _ => hhi j)
        _ = e i := Finset.prod_singleton e i
    have hA : A = LinearMap.id := by
      apply b.toBasis.ext
      intro i
      change A (hs.eigenvectorBasis rfl i) = b i
      rw [hs.apply_eigenvectorBasis rfl i]
      change e i • b i = b i
      rw [he, one_smul]
    intro x
    have hsq := hnorm x
    rw [hA, LinearMap.id_apply, real_inner_self_eq_norm_sq] at hsq
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq.symm
  · intro h
    rw [hdet]
    exact Finset.prod_eq_one fun i _ => by rw [heigen, h, b.norm_eq_one, one_pow]

private theorem sq_det_compression_le_one_and_eq_iff
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (S : Submodule ℝ E) (Q : E →ₗ[ℝ] S) (L : E →ₗ[ℝ] E)
    (hQ : ∀ x : S, Q (x : E) = x)
    (horth : ∀ y, ⟪(Q y : E), y - (Q y : E)⟫_ℝ = 0)
    (hL : ∀ y, ⟪L y, L y⟫_ℝ = ⟪y, y⟫_ℝ) :
    let T := Q ∘ₗ L ∘ₗ S.subtype
    T.det ^ 2 ≤ 1 ∧ (T.det ^ 2 = 1 ↔ ∀ x ∈ S, L x ∈ S) := by
  let T := Q ∘ₗ L ∘ₗ S.subtype
  have hnorm (y : E) : ‖L y‖ = ‖y‖ := by
    have h := hL y
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h
  have hpy (x : S) : ‖x‖ ^ 2 = ‖T x‖ ^ 2 + ‖L (x : E) - (T x : E)‖ ^ 2 := by
    have h := norm_add_sq_eq_norm_sq_add_norm_sq_real (horth (L (x : E)))
    rw [add_sub_cancel, hnorm, ← sq, ← sq, ← sq] at h
    exact h
  have hcontraction (x : S) : ‖T x‖ ≤ ‖x‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [hpy x]
    exact le_add_of_nonneg_right (sq_nonneg _)
  obtain ⟨hle, heq⟩ := sq_det_le_one_and_eq_iff T hcontraction
  refine ⟨hle, heq.trans ⟨?_, ?_⟩⟩
  · intro h x hx
    let z : S := ⟨x, hx⟩
    have hsq := hpy z
    rw [h z, eq_comm, add_eq_left] at hsq
    have hz : L (z : E) - (T z : E) = 0 :=
      norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
    rw [show L x = (T z : E) from sub_eq_zero.mp hz]
    exact (T z).2
  · intro h x
    let z : S := ⟨L (x : E), h _ x.2⟩
    have he : T x = z := hQ z
    rw [he]
    exact hnorm x

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

variable {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} (P : ParabolicPair R)

local notation "C" => contractionSpace P.regularUnit⁻¹
local notation "B" => convergentConjugationSubalgebra P.regularUnit

/-- The square of the determinant of the compressed compact inverse. -/
def compactOppositeWeight (k : R.maximalCompact) : ℝ :=
  (P.oppositeCompression (↑(R.toUnits (k : G))⁻¹ : 𝔸)).det ^ 2

@[simp] theorem compactOppositeWeight_one : P.compactOppositeWeight 1 = 1 := by
  simp [compactOppositeWeight]

theorem continuous_compactOppositeWeight : Continuous P.compactOppositeWeight := by
  let T : 𝔸 →ₗ[ℝ] (C →L[ℝ] C) :=
    (LinearMap.toContinuousLinearMap : (C →ₗ[ℝ] C) ≃ₗ[ℝ] (C →L[ℝ] C)).toLinearMap.comp
      P.oppositeCompression
  have hu : Continuous (fun k : R.maximalCompact => (↑(R.toUnits (k : G))⁻¹ : 𝔸)) :=
    Units.continuous_coe_inv.comp (R.isEmbedding.continuous.comp continuous_subtype_val)
  exact (ContinuousLinearMap.continuous_det.comp (T.continuous_of_finiteDimensional.comp hu)).pow 2

private theorem sq_det_oppositeCompression_le_one_and_eq_iff {a : 𝔸}
    (ha : R.dagger a * a = 1) :
    (P.oppositeCompression a).det ^ 2 ≤ 1 ∧
      ((P.oppositeCompression a).det ^ 2 = 1 ↔ ∀ x ∈ C, a * x ∈ C) := by
  let c := traceInnerProductCore R.dagger R.dagger_isPositive
  let := c.toNormedAddCommGroup
  let := InnerProductSpace.ofCore (inferInstance : PreInnerProductSpace.Core ℝ 𝔸)
  refine @sq_det_compression_le_one_and_eq_iff 𝔸 c.toNormedAddCommGroup this _
    C P.oppositeContractionProjection (LinearMap.mulLeft ℝ a)
    P.oppositeContractionProjection_apply_coe ?_ ?_
  · intro y
    change involutionTraceForm R.dagger (P.oppositeContractionProjection y : 𝔸)
      (y - (P.oppositeContractionProjection y : 𝔸)) = 0
    exact involutionTraceForm_eq_zero_of_opposite_contraction_of_convergent R.dagger
      P.dagger_coe_regularUnit (P.oppositeContractionProjection y).2
      (P.sub_oppositeContractionProjection_mem y)
  · intro x
    change involutionTraceForm R.dagger (a * x) (a * x) = involutionTraceForm R.dagger x x
    rw [involutionTraceForm_mul_left, ← mul_assoc, ha, one_mul]

theorem compactOppositeWeight_mem_Icc (k : R.maximalCompact) :
    P.compactOppositeWeight k ∈ Set.Icc (0 : ℝ) 1 := by
  have hk := (R.mem_maximalCompact_iff_dagger_mul_self ((k : G)⁻¹)).mp
    (R.maximalCompact.inv_mem k.2)
  rw [map_inv] at hk
  exact ⟨sq_nonneg _, (P.sq_det_oppositeCompression_le_one_and_eq_iff hk).1⟩

theorem compactOppositeWeight_eq_one_iff (k : R.maximalCompact) :
    P.compactOppositeWeight k = 1 ↔
      ∀ x ∈ C, (↑(R.toUnits (k : G))⁻¹ : 𝔸) * x ∈ C := by
  have hk := (R.mem_maximalCompact_iff_dagger_mul_self ((k : G)⁻¹)).mp
    (R.maximalCompact.inv_mem k.2)
  rw [map_inv] at hk
  exact (P.sq_det_oppositeCompression_le_one_and_eq_iff hk).2

private theorem mem_convergent_of_pairing_eq_zero {y : 𝔸}
    (h : ∀ x ∈ C, involutionTraceForm R.dagger x y = 0) : y ∈ B := by
  let z := P.oppositeContractionProjection y
  have he := involutionTraceForm_eq_zero_of_opposite_contraction_of_convergent R.dagger
    P.dagger_coe_regularUnit z.2 (P.sub_oppositeContractionProjection_mem y)
  change involutionTraceForm R.dagger (z : 𝔸) (y - (z : 𝔸)) = 0 at he
  rw [map_sub, h _ z.2, zero_sub, neg_eq_zero] at he
  refine P.oppositeContractionProjection_eq_zero_iff.mp (Subtype.ext ?_)
  exact by_contra fun hn => (involutionTraceForm_self_pos R.dagger_isPositive hn).ne' he

private theorem mem_oppositeContraction_of_pairing_eq_zero {y : 𝔸}
    (h : ∀ x ∈ B, involutionTraceForm R.dagger y x = 0) : y ∈ C := by
  let z := P.oppositeContractionProjection y
  have hz : y - (z : 𝔸) ∈ B := P.sub_oppositeContractionProjection_mem y
  have he : involutionTraceForm R.dagger (y - (z : 𝔸)) (y - (z : 𝔸)) = 0 := by
    rw [map_sub (involutionTraceForm R.dagger), LinearMap.sub_apply, h _ hz,
      involutionTraceForm_eq_zero_of_opposite_contraction_of_convergent
      R.dagger P.dagger_coe_regularUnit z.2 hz, sub_zero]
  have hy : y - (z : 𝔸) = 0 :=
    by_contra fun hn => (involutionTraceForm_self_pos R.dagger_isPositive hn).ne' he
  rw [sub_eq_zero.mp hy]
  exact z.2

private theorem dagger_toUnits_of_mem_maximalCompact (k : R.maximalCompact) :
    R.dagger (R.toUnits (k : G) : 𝔸) = (↑(R.toUnits (k : G))⁻¹ : 𝔸) := by
  have h := (R.mem_maximalCompact_iff_dagger_mul_self (k : G)).mp k.2
  have he : R.dagger.units (R.toUnits (k : G)) * R.toUnits (k : G) = 1 := Units.ext h
  exact congrArg (fun u : 𝔸ˣ => (u : 𝔸)) (eq_inv_of_mul_eq_one_left he)

theorem compactOppositeWeight_eq_one_iff_mem_convergent (k : R.maximalCompact) :
    P.compactOppositeWeight k = 1 ↔ (R.toUnits (k : G) : 𝔸) ∈ B := by
  let u := R.toUnits (k : G)
  have hd : R.dagger (u : 𝔸) = (↑u⁻¹ : 𝔸) := dagger_toUnits_of_mem_maximalCompact k
  rw [P.compactOppositeWeight_eq_one_iff]
  constructor
  · intro h
    apply P.mem_convergent_of_pairing_eq_zero
    intro x hx
    calc
      involutionTraceForm R.dagger x (u : 𝔸) =
          involutionTraceForm R.dagger ((u : 𝔸) * 1) x := by rw [mul_one, involutionTraceForm_comm]
      _ = involutionTraceForm R.dagger 1 ((↑u⁻¹ : 𝔸) * x) := by
        rw [involutionTraceForm_mul_left, hd]
      _ = 0 := (involutionTraceForm_comm _ _ _).trans
        (involutionTraceForm_eq_zero_of_opposite_contraction_of_convergent R.dagger
          P.dagger_coe_regularUnit (h _ hx) (B).one_mem)
  · intro hu x hx
    apply P.mem_oppositeContraction_of_pairing_eq_zero
    intro y hy
    change involutionTraceForm R.dagger ((↑u⁻¹ : 𝔸) * x) y = 0
    rw [involutionTraceForm_mul_left, ← hd, R.dagger.apply_apply]
    exact involutionTraceForm_eq_zero_of_opposite_contraction_of_convergent R.dagger
      P.dagger_coe_regularUnit hx ((B).mul_mem hu hy)

/-- Right translation by a compact element in the convergent subalgebra
preserves the weight. -/
theorem compactOppositeWeight_mul_of_mem_convergent (k m : R.maximalCompact)
    (hm : (R.toUnits (m : G) : 𝔸) ∈ B) :
    P.compactOppositeWeight (k * m) = P.compactOppositeWeight k := by
  have hd := (P.compactOppositeWeight_eq_one_iff_mem_convergent m).mpr hm
  unfold compactOppositeWeight at hd ⊢
  rw [Subgroup.coe_mul, map_mul, mul_inv_rev, Units.val_mul,
    P.oppositeCompression_mul_of_mem_convergent (unit_inv_mem_convergentConjugationSubalgebra hm),
    map_mul, mul_pow, hd, one_mul]

/-- On an opposite factorization, the maximum occurs exactly at zero
opposite displacement. -/
theorem compactOppositeWeight_eq_one_iff_oppositeFactor_eq_one (k : R.maximalCompact)
    {b n : 𝔸ˣ} (h : R.toUnits (k : G) * b = n)
    (hb : b ∈ P.parabolicUnits) (hn : n ∈ P.oppositePair.contractUnits) :
    P.compactOppositeWeight k = 1 ↔ n = 1 := by
  rw [P.compactOppositeWeight_eq_one_iff_mem_convergent]
  have hb' := P.coe_mem_convergentConjugationSubalgebra_of_parabolic hb
  constructor
  · intro hk
    have hn' : (n : 𝔸) ∈ B := by
      rw [← h, Units.val_mul]
      exact (B).mul_mem hk hb'
    have hz : (n : 𝔸) - 1 = 0 :=
      Submodule.disjoint_def.mp P.isCompl_oppositeContraction_convergentConjugation.disjoint _
        (P.sub_one_mem_oppositeContractionSpace hn) ((B).sub_mem hn' (B).one_mem)
    exact Units.ext (sub_eq_zero.mp hz)
  · rintro rfl
    rw [eq_inv_of_mul_eq_one_left h]
    exact unit_inv_mem_convergentConjugationSubalgebra hb'

end Langlands.RealReductive.ParabolicPair
