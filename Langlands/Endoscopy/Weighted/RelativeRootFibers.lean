import Langlands.Endoscopy.Weighted.FixedLeviRow
import Mathlib.LinearAlgebra.RootSystem.Finite.Lemmas

/-! # Orthogonal fibres of relative roots without a double -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.InvariantCut
open Nonstandard InvariantFrame Classical
open scoped RealInnerProductSpace

variable {Γ : Type*} [Group Γ] {D : BasedDatum} {σ : Γ →* D.datum.Aut} {M : Set D.I}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] (e : V ≃ₗ[ℝ] RealCocharacters D)

theorem zero_notMem_relativeRoots (hd : LeviDirections σ M) :
    0 ∉ relativeRoots e σ Set.univ := by
  obtain ⟨y, hy, hne⟩ := ((univ σ).directions hd).2
  have hc : InvariantCut σ ∅ := ⟨y, hy, fun i => iff_of_false (Set.notMem_empty i)
    (hne i (Set.mem_univ _))⟩
  obtain ⟨v, hv, hz⟩ := hc.exists_vector e
  intro h
  obtain ⟨i, _, hi⟩ := (mem_relativeRoots e).mp h
  have hh := inner_relativeRoot e i (⟨v, hv⟩ : ambient e σ)
  rw [hi, inner_zero_left] at hh
  exact Set.notMem_empty i ((hz i).mpr hh.symm)

variable {e}

/-- Choose a multiple which cannot be doubled inside the relative root set. -/
theorem exists_no_double (hd : LeviDirections σ M) {r : ambient e σ}
    (hr : r ∈ relativeRoots e σ Set.univ) :
    ∃ n : ℕ, n • r ∈ relativeRoots e σ Set.univ ∧ n • r + n • r ∉ relativeRoots e σ Set.univ := by
  let s := (relativeRoots e σ Set.univ).filter fun x => ∃ n : ℕ, n • r = x
  have hs : r ∈ s := Finset.mem_filter.mpr ⟨hr, 1, one_smul _ _⟩
  obtain ⟨x, hx, hmax⟩ := s.exists_max_image (fun x => ‖x‖) ⟨r, hs⟩
  obtain ⟨hx, n, rfl⟩ := Finset.mem_filter.mp hx
  refine ⟨n, hx, fun hadd => ?_⟩
  have hle := hmax _ (Finset.mem_filter.mpr ⟨hadd, n + n, add_smul n n r⟩)
  have hn : 0 < ‖n • r‖ := norm_pos_iff.mpr (fun h => zero_notMem_relativeRoots e hd (h ▸ hx))
  rw [← two_smul ℝ, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at hle
  linarith

/-- All absolute roots lying over a single vector in the fixed space. -/
def fiber (r : ambient e σ) : Finset D.I :=
  (Set.toFinite {i | relativeRoot e σ i = r}).toFinset

variable {r : ambient e σ}

@[simp] theorem mem_fiber {i : D.I} : i ∈ fiber r ↔ relativeRoot e σ i = r := by simp [fiber]

theorem relativeRoot_index (g : Γ) (i : D.I) :
    relativeRoot e σ ((σ g).indexEquiv i) = relativeRoot e σ i := by
  apply ext_inner_right ℝ
  intro w
  rw [inner_relativeRoot, inner_relativeRoot, ← show (σ g).weightEquiv (D.datum.root i) =
    D.datum.root ((σ g).indexEquiv i) from RootPairing.Hom.root_weightMap_apply _ _ _ _]
  exact w.property.2 g (ratMap D.X (D.datum.root i))

theorem fiber_orthogonal (hd : LeviDirections σ M) (h2 : r + r ∉ relativeRoots e σ Set.univ)
    (i : D.I) (hi : i ∈ fiber r) (j : D.I) (hj : j ∈ fiber r) (hne : i ≠ j) :
    D.datum.pairing i j = 0 := by
  rw [mem_fiber] at hi hj
  have nz (k : D.I) : relativeRoot e σ k ≠ 0 := fun hk =>
    zero_notMem_relativeRoots e hd ((mem_relativeRoots e).mpr ⟨k, Set.mem_univ _, hk⟩)
  apply D.datum.pairing_eq_zero_of_add_notMem_of_sub_notMem hne
  · intro hn
    apply nz i
    apply ext_inner_right ℝ
    intro w
    have he := congrArg (fun u => ⟪u, w⟫) (hi.trans hj.symm)
    simp only [inner_relativeRoot, hn, map_neg] at he ⊢
    rw [inner_zero_left]
    linarith
  · rintro ⟨k, hk⟩
    apply h2
    refine (mem_relativeRoots e).mpr ⟨k, Set.mem_univ _, ?_⟩
    apply ext_inner_right ℝ
    intro w
    rw [inner_relativeRoot, hk, map_add, map_add, inner_add_left, ← inner_relativeRoot e i w,
      ← inner_relativeRoot e j w, hi, hj]
  · rintro ⟨k, hk⟩
    apply nz k
    apply ext_inner_right ℝ
    intro w
    rw [inner_relativeRoot, hk, map_sub, map_sub, ← inner_relativeRoot e i w,
      ← inner_relativeRoot e j w, hi, hj, sub_self, inner_zero_left]

/-- The sum over the whole fibre is Galois invariant. -/
theorem fixed_coroot_sum (r : ambient e σ) :
    vector e (∑ i ∈ fiber r, D.datum.coroot i) ∈ ambient e σ := by
  refine ⟨by simp [geometricFlat, BasedDatum.roots], ?_⟩
  intro g x
  have he : (σ g).coweightEquiv (∑ i ∈ fiber r, D.datum.coroot i) =
      ∑ i ∈ fiber r, D.datum.coroot i := by
    rw [map_sum]
    symm
    refine Finset.sum_equiv (σ g).indexEquiv (fun i => by simp [relativeRoot_index]) ?_
    intro i _
    rw [RootPairing.Equiv.coweightEquiv_apply, RootPairing.Hom.coroot_coweightMap_apply,
      _root_.Equiv.symm_apply_apply]
  induction x using TensorProduct.inductionOn with
  | tmul a x =>
    rw [← mul_one a, ← smul_eq_mul, ← TensorProduct.smul_tmul', map_smul, map_smul, map_smul]
    change a • e (vector e _) (ratMap D.X ((σ g).weightEquiv x)) =
      a • e (vector e _) (ratMap D.X x)
    rw [eval_vector, eval_vector, RootPairing.Equiv.toLinearMap_weightEquiv, he]
  | add _ _ ha hb => rw [map_add, map_add, map_add, ha, hb]

/-- The relative coroot at a root with no double is the sum over its fibre. -/
def fiberCoroot (r : ambient e σ) : ambient e σ := ⟨_, fixed_coroot_sum r⟩

theorem inner_fiberCoroot (r : ambient e σ) (j : D.I) :
    ⟪relativeRoot e σ j, fiberCoroot r⟫ = (↑(∑ i ∈ fiber r, D.datum.pairing j i) : ℝ) := by
  rw [inner_relativeRoot, fiberCoroot, eval_vector, map_sum]
  rfl

theorem inner_fiberCoroot_self (hd : LeviDirections σ M) (hr : r ∈ relativeRoots e σ Set.univ)
    (h2 : r + r ∉ relativeRoots e σ Set.univ) : ⟪r, fiberCoroot r⟫ = 2 := by
  obtain ⟨j, _, hj⟩ := (mem_relativeRoots e).mp hr
  have hj' := mem_fiber.mpr hj
  calc
    _ = ⟪relativeRoot e σ j, fiberCoroot r⟫ := by rw [hj]
    _ = _ := by
      rw [inner_fiberCoroot, Finset.sum_eq_single_of_mem j hj'
        (fun i hi hij => fiber_orthogonal hd h2 j hj' i hi hij.symm), RootPairing.pairing_same]
      norm_num

end Langlands.Endoscopy.Weighted.InvariantCut
