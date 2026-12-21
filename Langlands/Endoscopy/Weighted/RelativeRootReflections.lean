import Langlands.Endoscopy.Weighted.RelativeRootFibers
import Langlands.LinearAlgebra.GMFamilyFieldDescentMetric
import Langlands.LinearAlgebra.GMFamilyLeviRootBasis

/-! # Reflections in the restricted roots of an invariant Levi cut -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.InvariantCut
open Nonstandard InvariantFrame GMFamily Classical
open scoped RealInnerProductSpace TensorProduct

variable {Γ : Type*} [Group Γ] {D : BasedDatum} {σ : Γ →* D.datum.Aut} {M S : Set D.I}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] {e : V ≃ₗ[ℝ] RealCocharacters D}

/-- Simultaneous reflection in a set of pairwise orthogonal absolute roots. -/
theorem orthogonal_reflections (O : Finset D.I)
    (ho : ∀ i ∈ O, ∀ j ∈ O, i ≠ j → D.datum.pairing i j = 0) :
    ∃ w ∈ leviWeyl D Set.univ, (∀ j, ∃ k, w (D.datum.root j) = D.datum.root k) ∧
      ∀ x : D.X, w x = x - ∑ i ∈ O, D.datum.coroot' i x • D.datum.root i := by
  induction O using Finset.induction_on with
  | empty => exact ⟨1, one_mem _, fun j => ⟨j, rfl⟩, fun x => by rw [Finset.sum_empty, sub_zero]; rfl⟩
  | insert i O hi ih =>
    obtain ⟨w, hw, hr, hx⟩ := ih (fun j hj k hk => ho j (Finset.mem_insert_of_mem hj)
      k (Finset.mem_insert_of_mem hk))
    have hiw : D.datum.reflection i ∈ leviWeyl D Set.univ :=
      Subgroup.subset_closure ⟨i, Set.mem_univ _, rfl⟩
    refine ⟨D.datum.reflection i * w, mul_mem hiw hw, ?_, ?_⟩
    · intro j
      obtain ⟨k, hk⟩ := hr j
      refine ⟨D.datum.reflectionPerm i k, ?_⟩
      rw [LinearEquiv.mul_apply, hk, RootPairing.root_reflectionPerm]
    · intro x
      have he : D.datum.coroot' i (w x) = D.datum.coroot' i x := by
        rw [hx, map_sub, map_sum, Finset.sum_eq_zero, sub_zero]
        intro j hj
        rw [map_smul, RootPairing.root_coroot'_eq_pairing,
          ho j (Finset.mem_insert_of_mem hj) i (Finset.mem_insert_self _ _)
            (by rintro rfl; contradiction), smul_zero]
      rw [LinearEquiv.mul_apply, RootPairing.reflection_apply, he, hx, Finset.sum_insert hi]
      abel

variable {r : ambient e σ}

/-- On invariant vectors the product is the transpose of a single reflection. -/
theorem fiber_weyl (hd : LeviDirections σ M) (h2 : r + r ∉ relativeRoots e σ Set.univ) :
    ∃ w ∈ leviWeyl D Set.univ, (∀ j, ∃ k, w (D.datum.root j) = D.datum.root k) ∧
      ∀ (v : ambient e σ) (x : D.X), e v.val (ratMap D.X (w x)) =
        e (v - ⟪r, v⟫ • fiberCoroot r : ambient e σ).val (ratMap D.X x) := by
  obtain ⟨w, hw, hr, hx⟩ := orthogonal_reflections (fiber r) (fiber_orthogonal hd h2)
  refine ⟨w, hw, hr, fun v x => ?_⟩
  rw [hx, map_sub, map_sum, map_sub, map_sum, Submodule.coe_sub, Submodule.coe_smul_of_tower,
    map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, fiberCoroot, eval_vector,
    map_sum, Int.cast_sum, smul_eq_mul, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  rw [map_smul, map_zsmul, ← inner_relativeRoot e i v, mem_fiber.mp hi,
    ← Int.cast_smul_eq_zsmul ℝ, smul_eq_mul, mul_comm]
  rfl

/-- The metric on the relative roots is inherited from the Weyl-invariant frame. -/
theorem fiber_isometry (hd : LeviDirections σ M) (he : InvariantFrame σ e)
    (h2 : r + r ∉ relativeRoots e σ Set.univ) (v u : ambient e σ) :
    ⟪v - ⟪r, v⟫ • fiberCoroot r, u - ⟪r, u⟫ • fiberCoroot r⟫ = ⟪v, u⟫ := by
  obtain ⟨w, hw, _, hx⟩ := fiber_weyl hd h2
  let f := e.trans ((LinearEquiv.congrLeft ℝ ℝ (w.symm.baseChange ℤ ℚ _ _)).trans e.symm)
  let a : V →ₗᵢ[ℝ] V := ⟨f.toLinearMap, he.weyl w.symm (inv_mem hw)⟩
  have ha (z : ambient e σ) : a z.val = (z - ⟪r, z⟫ • fiberCoroot r : ambient e σ).val := by
    apply e.injective
    apply LinearMap.ext
    intro x
    induction x using TensorProduct.inductionOn with
    | tmul b x =>
      rw [← mul_one b, ← smul_eq_mul, ← TensorProduct.smul_tmul', map_smul, map_smul]
      congr 1
      change e (e.symm (LinearEquiv.congrLeft ℝ ℝ (w.symm.baseChange ℤ ℚ _ _) (e z.val)))
        (ratMap D.X x) = _
      rw [LinearEquiv.apply_symm_apply]
      change e z.val ((w.symm.baseChange ℤ ℚ _ _).symm (ratMap D.X x)) = _
      have hb : (w.symm.baseChange ℤ ℚ _ _).symm (ratMap D.X x) = ratMap D.X (w x) := by
        rw [LinearEquiv.symm_apply_eq]
        change _ = ratMap D.X (w.symm (w x))
        rw [LinearEquiv.symm_apply_apply]
      rw [hb]
      exact hx z x
    | add _ _ h₁ h₂ => rw [map_add, map_add, h₁, h₂]
  exact (congrArg₂ (fun x y : V => ⟪x, y⟫) (ha v).symm (ha u).symm).trans (a.inner_map_map _ _)

theorem fiber_reflects (hd : LeviDirections σ M) (h2 : r + r ∉ relativeRoots e σ Set.univ)
    {s : ambient e σ} (hs : s ∈ relativeRoots e σ Set.univ) :
    s - ⟪s, fiberCoroot r⟫ • r ∈ relativeRoots e σ Set.univ ∧ ∃ n : ℤ, ⟪s, fiberCoroot r⟫ = n := by
  obtain ⟨j, _, rfl⟩ := (mem_relativeRoots e).mp hs
  obtain ⟨w, _, hr, hx⟩ := fiber_weyl hd h2
  obtain ⟨k, hk⟩ := hr j
  refine ⟨(mem_relativeRoots e).mpr ⟨k, Set.mem_univ _, ?_⟩, _, inner_fiberCoroot r j⟩
  apply ext_inner_right ℝ
  intro v
  rw [inner_relativeRoot, ← hk, hx, ← inner_relativeRoot, inner_sub_right, real_inner_smul_right,
    inner_sub_left, real_inner_smul_left, mul_comm]

/-- A root and an integral multiple give the same reflection, with the
coroot scaled in the opposite direction. -/
theorem isRootSet_univ (hd : LeviDirections σ M) (he : InvariantFrame σ e) :
    IsRootSet (relativeRoots e σ Set.univ) := by
  apply isRootSet_of_reflections (zero_notMem_relativeRoots e hd)
  intro r hr
  obtain ⟨n, hn, h2⟩ := exists_no_double hd hr
  let c := fiberCoroot (n • r)
  refine ⟨(n : ℝ) • c, ?_, ?_, ?_⟩
  · have h := inner_fiberCoroot_self hd hn h2
    change ⟪n • r, c⟫ = 2 at h
    rw [← Nat.cast_smul_eq_nsmul ℝ n r, real_inner_smul_left] at h
    rw [real_inner_smul_right]
    exact h
  · intro v u
    have h := fiber_isometry hd he h2 v u
    change ⟪v - ⟪n • r, v⟫ • c, u - ⟪n • r, u⟫ • c⟫ = _ at h
    rw [← Nat.cast_smul_eq_nsmul ℝ n r, real_inner_smul_left, real_inner_smul_left] at h
    rw [smul_smul, smul_smul, mul_comm _ (n : ℝ), mul_comm ⟪r, u⟫]
    exact h
  · intro s hs
    obtain ⟨hm, k, hk⟩ := fiber_reflects hd h2 hs
    rw [real_inner_smul_right]
    refine ⟨?_, n * k, by rw [show ⟪s, c⟫ = k from hk]; push_cast; rfl⟩
    change s - ⟪s, c⟫ • (n • r) ∈ _ at hm
    rw [← Nat.cast_smul_eq_nsmul ℝ n r, smul_smul, mul_comm] at hm
    exact hm

/-- Every invariant cut inherits the root set of the corresponding face. -/
theorem isRootSet (hS : InvariantCut σ S) (hd : LeviDirections σ M) (he : InvariantFrame σ e) :
    IsRootSet (relativeRoots e σ S) := by
  obtain ⟨v, hv, hz⟩ := hS.exists_vector e
  let w : ambient e σ := ⟨v, ⟨by simp [geometricFlat, BasedDatum.roots], hv.2⟩⟩
  have h := isRootSet_univ hd he
  have heq : relativeRoots e σ S = leviRoots (relativeRoots e σ Set.univ)
      (posSet (relativeRoots e σ Set.univ) w) := by
    ext r
    rw [mem_relativeRoots, mem_leviRoots_posSet_iff h, mem_relativeRoots]
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact ⟨⟨i, Set.mem_univ _, rfl⟩, (inner_relativeRoot e i w).trans ((hz i).mp hi)⟩
    · rintro ⟨⟨i, _, rfl⟩, hi⟩
      exact ⟨i, (hz i).mpr ((inner_relativeRoot e i w).symm.trans hi), rfl⟩
  rw [heq]
  exact isRootSet_leviRoots_posSet h w

/-- The ordinary splitting row determined by the root datum and metric. -/
def fixedRow (h : InvariantCut σ M) (hd : LeviDirections σ M) (he : InvariantFrame σ e)
    (L : h.Interval) : LeviRootRow (h.fixedSpaces e) L := h.row e L (L.cut.isRootSet hd he)

end Langlands.Endoscopy.Weighted.InvariantCut
