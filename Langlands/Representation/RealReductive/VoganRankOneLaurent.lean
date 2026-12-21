import Langlands.Representation.RealReductive.VoganRankOneResidue

/-! # Group and Lie actions on principal parts -/
noncomputable section
set_option autoImplicit false
namespace Langlands.Archimedean.HarishChandraPair.Hyperplane
open VectorLocalization
attribute [local instance 100] LieRing.ofAssociativeRing
universe u v w
variable {K : Type u} [Group K] [TopologicalSpace K]
  {L M : Type v} [LieRing L] [LieAlgebra ℂ L] [LieRing M] [LieAlgebra ℂ M]
  {P : HarishChandraPair K L} {Q : HarishChandraPair K M}
  {i : P.RelativePairHom Q} {D : WeightDenominator Q} {W : ModuleRep.{u,v,w} P}
  [FiniteDimensional ℂ M]

namespace RootString
variable (r : RootString i D W) (h : Hyperplane i D)
local notation "A" => h.coinduced W
local notation "T" => r.lower h
variable {F : WeightDenominator Q} (e : F.Y = i.lieHom r.x)

/-- Use the given opposite denominator with its vector written in hyperplane coordinates. -/
def opposite : WeightDenominator Q where
  Y := i.lieHom r.x
  nilpotent := by rw [← e]; exact F.nilpotent
  χ := F.χ
  scale := by rw [← e]; exact F.scale
  continuous := F.continuous
  tangent := by rw [← e]; exact F.tangent

/-- Localize the coinduced sequences at the lowering operator. -/
abbrev laurent : ModuleRep.{u,v,w} Q where
  Space := VectorLocalization (T)
  groupAction := ((r.opposite e).localized (A)).groupAction
  lieAction := ((r.opposite e).localized (A)).lieAction
  isGKModule := ((r.opposite e).localized (A)).isGKModule
local notation "B" => r.laurent h e

theorem laurent_regular : (A).Intertwines (B) (frac (T) 0) := (r.opposite e).intertwines (A)

theorem laurent_lower : (B).lieAction (i.lieHom r.x) = op (T) :=
  lieAction_self (A).lieAction (i.lieHom r.x) (r.opposite e).nilpotent

theorem laurent_F : (B).lieAction F.Y = op (T) := by rw [e,r.laurent_lower]

theorem group_frac (k : K) (n : ℕ) (x : (A).Space) :
    (B).groupAction k (frac (T) n x) = F.χ k ^ n • frac (T) n ((A).groupAction k x) :=
  (r.opposite e).group_frac (A) k n x

theorem lie_regular (a : M) (x : (A).Space) :
    (B).lieAction a (frac (T) 0 x) = frac (T) 0 ((A).lieAction a x) :=
  ((r.laurent_regular h e).2 a x).symm

theorem commute (a : M) (z : (B).Space) :
    op (T) ((B).lieAction a z) = (B).lieAction a (op (T) z) + (B).lieAction ⁅i.lieHom r.x,a⁆ z :=
  op_lieAction (A).lieAction (i.lieHom r.x) (r.opposite e).nilpotent a z

variable [FiniteDimensional ℂ W.Space]

theorem group_pole (k : K) (n : ℕ) (x : W.Space) :
    (B).groupAction k (r.pole h n x) = F.χ k ^ (n+1) • r.pole h n (W.groupAction k x) := by
  have ha : (A).groupAction k (h.axis W 0 x) = h.axis W 0 (W.groupAction k x) := by
    apply Subtype.ext
    funext m
    change D.χ k ^ m • W.groupAction k ((h.axis W 0 x).val m) = (h.axis W 0 _).val m
    cases m with
    | zero => rw [h.axis_apply,h.axis_apply,pow_zero,one_smul]
    | succ m => rw [h.axis_other W (Nat.succ_ne_zero m),h.axis_other W (Nat.succ_ne_zero m),
        map_zero,smul_zero]
  rw [pole,LinearMap.comp_apply,r.group_frac h e,ha]; rfl

theorem residue_group (k : K) (z : (B).Space) :
    r.residue h ((B).groupAction k z) = F.χ k • W.groupAction k (r.residue h z) := by
  induction z using r.fraction_induction h with
  | reg x => rw [r.group_frac h e,map_smul,r.residue_regular,r.residue_regular,map_zero,smul_zero,smul_zero]
  | pol n x =>
    rw [r.group_pole h e,map_smul]
    cases n with
    | zero => rw [pow_one,r.residue_pole,r.residue_pole]
    | succ n => rw [r.residue_pole_succ,r.residue_pole_succ,map_zero,smul_zero,smul_zero]
  | add x y hx hy => rw [map_add,map_add,hx,hy,map_add,map_add,smul_add]

omit [FiniteDimensional ℂ M] in
private theorem scaled_action (V : ModuleRep.{u,v,w} Q) (c : ℂ) (a : M) (z : V.Space) :
    V.lieAction (c • a) z = c • V.lieAction a z := by rw [map_smul,LinearMap.smul_apply]

omit [FiniteDimensional ℂ W.Space] in
theorem commute_weight (a : L) {c : ℂ} (hc : ⁅i.lieHom r.x,i.lieHom a⁆ = c • i.lieHom r.x)
    (z : VectorLocalization (T)) :
    op (T) ((B).lieAction (i.lieHom a) z) = (B).lieAction (i.lieHom a) (op (T) z) + c • op (T) z := by
  rw [r.commute h e,hc,scaled_action (B),r.laurent_lower h e]
  rfl

theorem lie_pole (a : L) {c d : ℂ} (hc : ⁅i.lieHom r.x,i.lieHom a⁆ = c • i.lieHom r.x)
    (hd : ⁅D.Y,i.lieHom a⁆ = d • D.Y) (n : ℕ) (x : W.Space) :
    (B).lieAction (i.lieHom a) (r.pole h n x) =
      r.pole h n (W.lieAction a x + (((n : ℂ)+1)*c) • x) := by
  have ha : (A).lieAction (i.lieHom a) (h.axis W 0 x) = h.axis W 0 (W.lieAction a x) := by
    apply Subtype.ext
    funext m
    change h.act W (i.lieHom a) (h.axis W 0 x).val m = (h.axis W 0 _).val m
    rw [h.act_weight W a hd]
    cases m with
    | zero => rw [h.axis_apply,h.axis_apply,Nat.cast_zero,zero_mul,zero_smul,add_zero]
    | succ m => rw [h.axis_other W (Nat.succ_ne_zero m),h.axis_other W (Nat.succ_ne_zero m),
        map_zero,smul_zero,add_zero]
  induction n with
  | zero =>
    apply (op_bijective (T)).1
    rw [r.commute_weight h e a hc,r.op_pole,r.op_pole,
      r.lie_regular h e,ha,Nat.cast_zero,zero_add,one_mul,map_add,map_smul,map_add,map_smul]
  | succ n ih =>
    apply (op_bijective (T)).1
    rw [r.commute_weight h e a hc,r.op_pole_succ,
      r.op_pole_succ,ih,← map_smul,← map_add,add_assoc,← add_smul,Nat.cast_succ,
      add_mul ((n : ℂ)+1) 1 c,one_mul]

theorem residue_weight (a : L) {c d : ℂ} (hc : ⁅i.lieHom r.x,i.lieHom a⁆ = c • i.lieHom r.x)
    (hd : ⁅D.Y,i.lieHom a⁆ = d • D.Y) (z : (B).Space) :
    r.residue h ((B).lieAction (i.lieHom a) z) = W.lieAction a (r.residue h z) + c • r.residue h z := by
  induction z using r.fraction_induction h with
  | reg x => rw [r.lie_regular h e,r.residue_regular,r.residue_regular,map_zero,smul_zero,add_zero]
  | pol n x =>
    rw [r.lie_pole h e a hc hd]
    cases n with
    | zero => rw [r.residue_pole,r.residue_pole,Nat.cast_zero,zero_add,one_mul]
    | succ n => rw [r.residue_pole_succ,r.residue_pole_succ,map_zero,smul_zero,add_zero]
  | add x y hx hy => rw [map_add,map_add,hx,hy,map_add,map_add,smul_add,add_add_add_comm]

variable (hf : ⁅i.lieHom r.x,i.lieHom r.H⁆ = (2 : ℂ) • i.lieHom r.x)
include hf in
theorem raise_pole (n : ℕ) (x : W.Space) :
    ∃ y, (B).lieAction D.Y (r.pole h n x) = r.pole h (n+1) y := by
  have he : (A).lieAction D.Y (h.axis W 0 x) = 0 := by
    apply Subtype.ext
    funext m
    rw [h.apply_Y]
    exact h.axis_other W (Nat.succ_ne_zero m) x
  have ec : ⁅i.lieHom r.x,D.Y⁆ = -(i.lieHom r.H) := by rw [← r.comm,lie_skew]
  induction n with
  | zero =>
    refine ⟨-(W.lieAction r.H x + ((((0 : ℕ) : ℂ)+1)*2) • x), (op_bijective (T)).1 ?_⟩
    rw [r.commute h e,ec,map_neg,LinearMap.neg_apply,r.lie_pole h e _ hf r.weight,r.op_pole_succ,
      r.op_pole,r.lie_regular h e,he,map_zero,zero_add,map_neg]
  | succ n ih =>
    obtain ⟨y,hy⟩ := ih
    refine ⟨y + -(W.lieAction r.H x + ((((n+1 : ℕ) : ℂ)+1)*2) • x), (op_bijective (T)).1 ?_⟩
    rw [r.commute h e,ec,map_neg,LinearMap.neg_apply,r.lie_pole h e _ hf r.weight,
      r.op_pole_succ,r.op_pole_succ,hy,← map_neg,← map_add]

include hf in
theorem residue_raise (z : (B).Space) : r.residue h ((B).lieAction D.Y z) = 0 := by
  induction z using r.fraction_induction h with
  | reg x => rw [r.lie_regular h e,r.residue_regular]
  | pol n x => obtain ⟨y,hy⟩ := r.raise_pole h e hf n x; rw [hy,r.residue_pole_succ]
  | add x y hx hy => rw [map_add,map_add,hx,hy,add_zero]

end RootString
end Langlands.Archimedean.HarishChandraPair.Hyperplane
