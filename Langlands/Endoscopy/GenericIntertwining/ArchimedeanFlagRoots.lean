import Langlands.Endoscopy.GenericIntertwining.ArchimedeanCompleteFlags
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanRootDirections

/-! # Restricted roots of complete linear flags -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.ClassicalForm.FlagPair

open Langlands.RealReductive Langlands.Shimura Module
open private SplitBlock.diag_real from Langlands.Endoscopy.GenericIntertwining.ArchimedeanBlockHeight

variable {n : ℕ} {K : Type*} [RCLike K] [IsModuleTopology ℝ (Matrix (Fin n) (Fin n) K)]
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup (Matrix (Fin n) (Fin n) K) G} (P : FlagPair R completeLabel)
  (hd : R.dagger = AlgebraInvolution.ofStar) (hall : ∀ X, X ∈ R.lieAlgebra)

/-- Difference of real diagonal entries on the split part. -/
def entryWeight (i j : Fin n) : Dual ℝ P.pair.splitPart :=
  RCLike.reLm.comp (((Matrix.entryLinearMap ℝ K i i) - (Matrix.entryLinearMap ℝ K j j)).comp
    P.pair.splitPart.subtype)

theorem entryWeight_apply (i j : Fin n) (X : P.pair.splitPart) :
    P.entryWeight i j X = RCLike.re (X.val i i - X.val j j) := rfl

theorem entryWeight_add (i j k : Fin n) : P.entryWeight i k = P.entryWeight i j + P.entryWeight j k := by
  ext X
  simp only [entryWeight_apply,LinearMap.add_apply,map_sub]
  abel

theorem entryWeight_regular (i j : Fin n) :
    P.entryWeight i j P.pair.regularElement = (completeLabel j : ℝ) - completeLabel i := by
  change RCLike.re (P.pair.regular i i - P.pair.regular j j) = _
  rw [P.regular,Matrix.diagonal_apply_eq,Matrix.diagonal_apply_eq]
  simp only [RCLike.algebraMap_eq_ofReal,map_sub,RCLike.ofReal_re]
  abel

include hd in
theorem commutator_entry (H : P.pair.splitPart) (Y : Matrix (Fin n) (Fin n) K) (i j : Fin n) :
    (H.val * Y - Y * H.val) i j = P.entryWeight i j H • Y i j := by
  have h := (P.scalar_of_injective completeLabel_strictMono.injective _ H.property).1
  rw [entryWeight_apply, map_sub, RCLike.real_smul_eq_coe_mul, RCLike.ofReal_sub,
    SplitBlock.diag_real (P := P) hd H i, SplitBlock.diag_real (P := P) hd H j]
  rw [Matrix.sub_apply, ← h.diagonal_diag, Matrix.diagonal_mul, Matrix.mul_diagonal,
    Matrix.diag_apply, Matrix.diag_apply, sub_mul, mul_comm (Y i j)]
  rw [h.diagonal_diag]

include hd hall in
theorem single_rootSpace (i j : Fin n) (z : K) :
    Matrix.single i j z ∈ P.pair.rootSpace (P.entryWeight i j) := by
  refine P.pair.mem_rootSpace.mpr ⟨hall _,fun H => ?_⟩
  ext a b
  rw [P.commutator_entry hd,Matrix.smul_apply,Matrix.single_apply]
  split
  · next h => rw [h.1,h.2]
  · simp

include hd in
theorem root_eq_entryWeight {α : Dual ℝ P.pair.splitPart} (h : P.pair.IsRoot α) :
    ∃ i j, i ≠ j ∧ P.entryWeight i j = α := by
  obtain ⟨Y,hY,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h.2
  obtain ⟨i,j,hij⟩ : ∃ i j, Y i j ≠ 0 := by
    by_contra! hz
    exact hne (Matrix.ext hz)
  have he : P.entryWeight i j = α := by
    ext H
    have e := congrArg (fun Z : Matrix (Fin n) (Fin n) K => Z i j) ((P.pair.mem_rootSpace.mp hY).2 H)
    rw [P.commutator_entry hd,Matrix.smul_apply] at e
    exact smul_left_injective ℝ hij e
  refine ⟨i,j,?_,he⟩
  rintro rfl
  apply h.1
  rw [← he]
  ext H
  simp [entryWeight_apply]

include hd hall

theorem entryWeight_root {i j : Fin n} (hij : i ≠ j) : P.pair.IsRoot (P.entryWeight i j) := by
  refine ⟨fun h => ?_,fun h => ?_⟩
  · have he := P.entryWeight_regular i j
    rw [h,LinearMap.zero_apply,eq_comm,sub_eq_zero] at he
    exact hij (completeLabel_strictMono.injective (by exact_mod_cast he.symm))
  · have hx := P.single_rootSpace hd hall i j 1
    rw [h,Submodule.mem_bot] at hx
    simpa using congrArg (fun Y : Matrix (Fin n) (Fin n) K => Y i j) hx

theorem entryWeight_positive (i j : Fin n) :
    P.entryWeight i j ∈ P.pair.positiveRoots ↔ i < j := by
  have h : 0 < P.entryWeight i j P.pair.regularElement ↔ i < j := by
    rw [P.entryWeight_regular,sub_pos,Int.cast_lt,completeLabel_strictMono.lt_iff_lt]
  exact ⟨fun e => h.mp e.2,fun e => ⟨P.entryWeight_root hd hall e.ne,h.mpr e⟩⟩

theorem simple_entryWeight {α : Dual ℝ P.pair.splitPart} (h : α ∈ P.pair.simpleRestrictedRoots) :
    ∃ i j : Fin n, i.val + 1 = j.val ∧ P.entryWeight i j = α := by
  obtain ⟨i,j,_,rfl⟩ := P.root_eq_entryWeight hd h.1.1
  have hij := (P.entryWeight_positive hd hall i j).mp h.1
  refine ⟨i,j,?_,rfl⟩
  by_contra hn
  let k : Fin n := ⟨i.val + 1,by omega⟩
  have hik : i < k := Nat.lt_succ_self _
  have hkj : k < j := by change i.val + 1 < j.val; omega
  exact h.2 _ ((P.entryWeight_positive hd hall _ _).mpr hik)
    _ ((P.entryWeight_positive hd hall _ _).mpr hkj) (P.entryWeight_add i k j)

theorem entryRay_trans (C : Set (Dual ℝ P.pair.splitPart)) (hC : P.pair.rootDirections.Chamber C)
    (i j k : Fin n) (hij : P.pair.rootRay (P.entryWeight i j) ∈ C)
    (hjk : P.pair.rootRay (P.entryWeight j k) ∈ C) : P.pair.rootRay (P.entryWeight i k) ∈ C := by
  obtain ⟨f,_,hf⟩ := hC
  have pos (a b) (h : P.pair.rootRay (P.entryWeight a b) ∈ C) : 0 < f (P.entryWeight a b) := by
    have ht := ((hf _).mp h).2
    rw [ParabolicPair.rootRay,map_smul,smul_eq_mul] at ht
    exact pos_of_mul_pos_right ht (by positivity)
  have hpos : 0 < f (P.entryWeight i k) := by
    rw [P.entryWeight_add i j k,map_add]
    exact add_pos (pos _ _ hij) (pos _ _ hjk)
  have hn : i ≠ k := by
    rintro rfl
    have hz : P.entryWeight i i = 0 := by ext; simp [entryWeight_apply]
    simp [hz] at hpos
  have hr := P.entryWeight_root hd hall hn
  refine (hf _).mpr ⟨⟨_,hr,rfl⟩,?_⟩
  rw [ParabolicPair.rootRay,map_smul,smul_eq_mul]
  exact mul_pos (P.pair.rootRay_factor_pos hr) hpos

end Langlands.Endoscopy.GenericIntertwining.ClassicalForm.FlagPair
