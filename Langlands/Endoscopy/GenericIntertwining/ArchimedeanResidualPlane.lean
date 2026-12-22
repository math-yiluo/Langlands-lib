import Langlands.Endoscopy.GenericIntertwining.ArchimedeanFlagInduction
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanReflection

/-! # Split directions and the two residual isotropic axes -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.ClassicalForm

open Langlands.RealReductive Langlands.Shimura SelfDualBlocks EvenOrthogonal.MatrixModel
attribute [local instance 100] LieRing.ofAssociativeRing

variable {n : ℕ} {lab : Fin n → ℤ}

/-- A self-dual labeling with exactly one exchanged pair of zero axes. -/
structure ResidualPlane (lab : Fin n → ℤ) where
  dual : IsSelfDual lab
  a : Fin n
  ne : a ≠ a.rev
  zero : lab a = 0
  only : ∀ k, lab k = 0 → k = a ∨ k = a.rev

namespace ResidualPlane

variable (D : ResidualPlane lab)

theorem zero_rev : lab D.a.rev = 0 := by rw [D.dual, D.zero, neg_zero]

theorem isPlane (D : ResidualPlane lab) : IsResidualPlane lab :=
  ⟨D.a, D.a.rev, D.ne, D.zero, D.zero_rev, D.only⟩

theorem nonempty_of_even {m : ℕ} {l : Coord m → ℤ} (hl : IsSelfDual l)
    (h : IsResidualPlane l) : Nonempty (ResidualPlane l) := by
  obtain ⟨a,b,_,ha,_,hz⟩ := h
  have hn : a ≠ a.rev := by
    intro e
    have he := congrArg Fin.val e
    rw [Fin.val_rev] at he
    have hb := a.isLt
    simp only [SplitBC.size] at he hb
    omega
  have hb := (hz a.rev (by rw [hl, ha, neg_zero])).resolve_left (Ne.symm hn)
  exact ⟨⟨hl,a,hn,ha,by rw [hb]; exact hz⟩⟩

/-- A weight separating the two residual axes. -/
def weight (i : Fin n) : ℝ := (if i = D.a then 1 else 0) - (if i = D.a.rev then 1 else 0)

theorem weight_rev (i : Fin n) : D.weight i.rev = -D.weight i := by
  have h : i.rev = D.a ↔ i = D.a.rev :=
    ⟨fun he => by rw [← he, Fin.rev_rev], fun he => by rw [he, Fin.rev_rev]⟩
  simp only [weight, h, Fin.rev_injective.eq_iff, neg_sub]

variable {K : Type*} [RCLike K]
local notation "Mat" => Matrix (Fin n) (Fin n) K

/-- Both cross entries on the residual plane vanish. -/
def PreservesAxes (D : ResidualPlane lab) (X : Mat) : Prop :=
  X D.a D.a.rev = 0 ∧ X D.a.rev D.a = 0

/-- The extra real diagonal direction on the split plane. -/
def direction (D : ResidualPlane lab) (K : Type*) [RCLike K] : Matrix (Fin n) (Fin n) K :=
  Matrix.diagonal fun i => algebraMap ℝ K (D.weight i)

theorem commute_direction {X : Mat} (hb : IsBlockDiagonal lab X) :
    Commute (D.direction K) X ↔ D.PreservesAxes X := by
  rw [direction, diagonal_commute_iff]
  constructor
  · intro h
    have hn : D.weight D.a ≠ D.weight D.a.rev := by
      norm_num [weight, D.ne, Ne.symm D.ne]
    constructor
    · by_contra he
      exact hn ((algebraMap ℝ K).injective (h _ _ he))
    · by_contra he
      exact hn ((algebraMap ℝ K).injective (h _ _ he).symm)
  · intro h i j hij
    have he : lab i = lab j := not_ne_iff.mp fun e => hij (hb i j e)
    by_cases hi : lab i = 0
    · rcases D.only i hi with rfl | rfl <;> rcases D.only j (he.symm.trans hi) with rfl | rfl
      · rfl
      · exact (hij h.1).elim
      · exact (hij h.2).elim
      · rfl
    · have hj : lab j ≠ 0 := he ▸ hi
      have hw (k : Fin n) (hk : lab k ≠ 0) : D.weight k = 0 := by
        rw [weight, ite_eq_right (show k ≠ D.a from fun e => hk ((congrArg lab e).trans D.zero)),
          ite_eq_right (show k ≠ D.a.rev from fun e => hk ((congrArg lab e).trans D.zero_rev)),
          sub_zero]
      rw [hw i hi, hw j hj]

variable [IsModuleTopology ℝ (Matrix (Fin n) (Fin n) K)]
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup (Matrix (Fin n) (Fin n) K) G}
  (F : FormLie R) (hp : F.p = Fin.revPerm) (hc : F.c = 1) (hσ : F.σ = AlgEquiv.refl)
  (P : FlagPair R lab)

include hp hc hσ

theorem direction_mem : D.direction K ∈ P.pair.splitPart := by
  have hw : ∀ i, D.weight (F.p i) = -D.weight i := by rw [hp]; exact D.weight_rev
  rw [P.mem_split_iff]
  refine ⟨(F.grading _ hw).lie, (F.grading _ hw).fixed, fun Y hy hb =>
    (D.commute_direction hb).mpr ?_⟩
  have hzero (i : Fin n) : Y i i.rev = 0 := by
    have he := (F.mem Y).mp hy i i.rev
    rw [hp, hc, hσ] at he
    change Y i.rev.rev i.rev * 1 + 1 * Y i i.rev = 0 at he
    rw [Fin.rev_rev, mul_one, one_mul, ← two_mul] at he
    exact (mul_eq_zero.mp he).resolve_left two_ne_zero
  exact ⟨hzero _, by simpa only [Fin.rev_rev] using hzero D.a.rev⟩

theorem mem_levi_iff (g : G) : g ∈ P.pair.leviSubgroup ↔
    IsBlockDiagonal lab (R.toUnits g).val ∧ D.PreservesAxes (R.toUnits g).val := by
  constructor
  · intro hg
    have hb := P.block_of_mem_levi hg
    have hz := P.pair.mem_leviUnits.mp (P.pair.toUnits_mem_leviUnits_iff.mpr hg)
    exact ⟨hb, (D.commute_direction hb).mp
      (hz.2 _ (D.direction_mem F hp hc hσ P)).symm⟩
  · rintro ⟨hb,ha⟩
    rw [← P.pair.toUnits_mem_leviUnits_iff, P.pair.mem_leviUnits]
    refine ⟨⟨g,rfl⟩, fun X hx => ?_⟩
    have hf : F.FixedAxes := by
      intro i j hij hi hj
      rw [hp] at hi hj
      change i.rev = i at hi
      change j.rev = j at hj
      have hi' := congrArg Fin.val hi
      have hj' := congrArg Fin.val hj
      rw [Fin.val_rev] at hi' hj'
      exact (hij (Fin.ext (by omega))).elim
    have hs : F.Signs := by
      rw [FormLie.Signs, hσ, hc]
      exact ⟨fun _ => rfl, fun _ => rfl, fun _ _ => rfl⟩
    have hd := F.split_diagonal P hf hx
    apply Commute.symm
    rw [← hd.diagonal_diag, diagonal_commute_iff]
    intro i j hij
    have he : lab i = lab j := not_ne_iff.mp fun h => hij (hb i j h)
    apply F.split_entry_eq P hs (by rw [hp]; exact D.dual) hx hd he
    rw [hp]
    change j.rev ≠ i
    rintro rfl
    rw [D.dual] at he
    rcases D.only j (by omega) with rfl | rfl
    · exact hij ha.2
    · rw [Fin.rev_rev] at hij
      exact hij ha.1

theorem mem_induction_iff (g : G) : g ∈ P.pair.inductionSubgroup ↔
    IsUpper lab (R.toUnits g).val ∧ D.PreservesAxes (R.toUnits g).val := by
  rw [P.mem_induction_iff]
  apply and_congr_right
  intro hu
  have he : D.PreservesAxes (FlagPair.blocks lab (R.toUnits g).val) ↔
      D.PreservesAxes (R.toUnits g).val := by
    simp [PreservesAxes, FlagPair.blocks, D.zero, D.zero_rev]
  constructor
  · rintro ⟨z,hz,heq⟩
    rw [← he, ← heq]
    exact ((D.mem_levi_iff F hp hc hσ P z).mp hz).2
  · intro ha
    obtain ⟨z,hz⟩ := P.exists_blocks hu
    refine ⟨z,?_,hz⟩
    rw [D.mem_levi_iff F hp hc hσ P, hz]
    exact ⟨FlagPair.blocks_diagonal _, he.mpr ha⟩

end ResidualPlane
end Langlands.Endoscopy.GenericIntertwining.ClassicalForm
