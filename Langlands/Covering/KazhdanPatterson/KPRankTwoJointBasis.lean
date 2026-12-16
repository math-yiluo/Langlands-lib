import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Eigenspace.Pi
import Mathlib.LinearAlgebra.Eigenspace.Semisimple
noncomputable section
open Set TopologicalSpace InnerProductSpace Submodule
open scoped InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

namespace Langlands.KazhdanPatterson.RankTwoMoments

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Vectors satisfying simultaneous eigenvalue equations, with zero included. -/
def jointVectors (R : ι → E →ₗᵢ[ℂ] E) (W : Submodule ℂ E) : Set E :=
  {x | x ∈ W ∧ ∃ c : ι → ℂ, ∀ i, R i x = c i • x}

private theorem isometry_semisimple [FiniteDimensional ℂ E] (R : E →ₗᵢ[ℂ] E) :
    Module.End.IsSemisimple R.toLinearMap := by
  apply Module.End.isSemisimple_iff.mpr
  intro W hW
  have hs : Function.Surjective (R.toLinearMap.restrict hW) :=
    LinearMap.surjective_of_injective (fun x y h => Subtype.ext (R.injective (congrArg Subtype.val h)))
  refine ⟨Wᗮ, ?_, W.isCompl_orthogonal⟩
  intro x hx
  apply (W.mem_orthogonal (R x)).mpr
  intro y hy
  obtain ⟨z, hz⟩ := hs ⟨y,hy⟩
  have he : R z = y := congrArg Subtype.val hz
  rw [← he, R.inner_map_map]
  exact W.inner_right_of_mem_orthogonal z.property hx

private theorem finite_le_jointSpan (R : ι → E →ₗᵢ[ℂ] E)
    (hR : ∀ i j x, R i (R j x) = R j (R i x)) {W P : Submodule ℂ E}
    [FiniteDimensional ℂ P] (hP : P ≤ W) (hi : ∀ i, ∀ x ∈ P, R i x ∈ P) :
    P ≤ span ℂ (jointVectors R W) := by
  let U (i : ι) : P →ₗᵢ[ℂ] P :=
    { toLinearMap := (R i).toLinearMap.restrict (fun {x} hx => hi i x hx)
      norm_map' := fun x => (R i).norm_map x.val }
  let A (i : ι) : Module.End ℂ P := (U i).toLinearMap
  have hc : Pairwise (fun i j => Commute (A i) (A j)) := by
    intro i j _
    exact LinearMap.ext fun x => Subtype.ext (hR i j x)
  have h := Module.End.iSup_iInf_maxGenEigenspace_eq_top_of_iSup_maxGenEigenspace_eq_top_of_commute
    A hc (fun i => Module.End.iSup_maxGenEigenspace_eq_top (A i))
  have hs : (⊤ : Submodule ℂ P) ≤ (span ℂ (jointVectors R W)).comap P.subtype := by
    rw [← h]
    refine iSup_le fun c x hx => subset_span ⟨hP x.property, c, fun i => ?_⟩
    have hv := (Submodule.mem_iInf _).mp hx i
    have he : (A i).IsFinitelySemisimple := (isometry_semisimple (U i)).isFinitelySemisimple
    rw [he.maxGenEigenspace_eq_eigenspace, Module.End.mem_eigenspace_iff] at hv
    exact congrArg Subtype.val hv
  exact fun x hx => hs (show (⟨x,hx⟩ : P) ∈ (⊤ : Submodule ℂ P) from trivial)

private theorem same_eigenvalue (T : E →ₗᵢ[ℂ] E) {x y : E} {a b : ℂ}
    (hx : T x = a • x) (hy : T y = b • y) (h : ⟪x,y⟫_ℂ ≠ 0) : a = b := by
  have hx0 : x ≠ 0 := fun he => h (by rw [he, inner_zero_left])
  have eq (z : E) (c : ℂ) (hz : T z = c • z) (hne : ⟪x,z⟫_ℂ ≠ 0) :
      (starRingEnd ℂ) a * c = 1 := by
    apply mul_right_cancel₀ hne
    have hi := T.inner_map_map x z
    rw [hx, hz, inner_smul_left, inner_smul_right] at hi
    rw [mul_assoc, hi, one_mul]
  have ha := eq x a hx (inner_self_ne_zero.mpr hx0)
  exact mul_left_cancel₀ (left_ne_zero_of_mul_eq_one ha) (ha.trans (eq y b hy h).symm)

private theorem gram_eigen {V : Submodule ℂ E} (f : ℕ → V) (T : E →ₗᵢ[ℂ] E)
    (c : ℕ → ℂ) (hf : ∀ n, T (f n) = c n • (f n : E)) (n : ℕ) :
    T (gramSchmidtNormed ℂ f n).val = c n • (gramSchmidtNormed ℂ f n).val := by
  have hg (m : ℕ) : T (gramSchmidt ℂ f m).val = c m • (gramSchmidt ℂ f m).val := by
    induction m using Nat.strong_induction_on with
    | h m ih =>
      have hstep := gramSchmidt_def'' ℂ f m
      rw [show gramSchmidt ℂ f m = _ from eq_sub_of_add_eq hstep.symm]
      simp only [Submodule.coe_sub, Submodule.coe_sum, Submodule.coe_smul_of_tower,
        map_sub, map_sum, hf, smul_sub, Finset.smul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro k hk
      have hk' := ih k (Finset.mem_Iio.mp hk)
      by_cases hz : ⟪gramSchmidt ℂ f k, f m⟫_ℂ = 0
      · simp [hz]
      have he := same_eigenvalue T hk' (hf m) hz
      rw [map_smul, hk', he, smul_comm]
  simp only [gramSchmidtNormed, Submodule.coe_smul_of_tower, map_smul, hg, smul_comm (c n)]

/-- If every generator lies in a finite-dimensional invariant subspace of the
algebraic span, commuting isometries admit a joint Hilbert basis in that span. -/
theorem exists_jointBasis [CompleteSpace E] [SecondCountableTopology E]
    (R : ι → E →ₗᵢ[ℂ] E) (hR : ∀ i j x, R i (R j x) = R j (R i x))
    (S : Set E) (hS : ∀ x ∈ S, ∃ P : Submodule ℂ E, FiniteDimensional ℂ P ∧
      x ∈ P ∧ P ≤ span ℂ S ∧ ∀ i, ∀ y ∈ P, R i y ∈ P) :
    ∃ (s : Set ℕ) (b : HilbertBasis s ℂ (span ℂ S).topologicalClosure),
      ∀ j, (b j).val ∈ jointVectors R (span ℂ S) := by
  let W := span ℂ S
  let V := W.topologicalClosure
  let J := jointVectors R W
  have hj : W ≤ span ℂ J := by
    refine span_le.mpr fun x hx => ?_
    obtain ⟨P,hP,hxP,hPW,hi⟩ := hS x hx
    exact finite_le_jointSpan R hR hPW hi hxP
  let : Nonempty J := ⟨⟨0, W.zero_mem, (fun _ => 0), fun i => by simp⟩⟩
  let f : ℕ → V := fun n => ⟨(denseSeq J n).val, W.le_topologicalClosure (denseSeq J n).property.1⟩
  choose c hc using fun n => (denseSeq J n).property.2
  let g := gramSchmidtNormed ℂ f
  let s : Set ℕ := {n | g n ≠ 0}
  let u := fun n : s => g n.val
  have hu : Orthonormal ℂ u := gramSchmidtNormed_orthonormal' f
  have he : span ℂ (range g) = span ℂ (range f) :=
    (span_gramSchmidtNormed_range (𝕜 := ℂ) f).trans (span_gramSchmidt ℂ f)
  have hs : span ℂ (range f) ≤ span ℂ (range u) := by
    rw [← he]
    refine span_le.mpr (range_subset_iff.mpr fun n => ?_)
    by_cases hn : g n = 0
    · rw [hn]; exact zero_mem _
    exact subset_span ⟨⟨n, hn⟩, rfl⟩
  let Y := (span ℂ (range u)).map V.subtype
  have hY : W ≤ Y.topologicalClosure := by
    refine le_trans hj (span_le.mpr fun x hx => ?_)
    have hd := denseRange_denseSeq J (⟨x,hx⟩ : J)
    rw [closure_subtype] at hd
    refine closure_mono (t := (Y : Set E)) ?_ hd
    rintro _ ⟨_, ⟨n,rfl⟩, rfl⟩
    exact ⟨f n, hs (subset_span (mem_range_self n)), rfl⟩
  have ht : ⊤ ≤ (span ℂ (range u)).topologicalClosure := by
    intro x _
    apply closure_subtype.mpr
    exact W.topologicalClosure_minimal hY Y.isClosed_topologicalClosure x.property
  refine ⟨s, HilbertBasis.mk hu ht, ?_⟩
  rw [HilbertBasis.coe_mk]
  have hW : span ℂ (range g) ≤ W.comap V.subtype := by
    rw [he]
    exact span_le.mpr (range_subset_iff.mpr fun n => (denseSeq J n).property.1)
  intro j
  refine ⟨hW (subset_span (mem_range_self j.val)), c j.val, fun i => ?_⟩
  exact gram_eigen f (R i) (fun n => c n i) (fun n => hc n i) j.val

end Langlands.KazhdanPatterson.RankTwoMoments
