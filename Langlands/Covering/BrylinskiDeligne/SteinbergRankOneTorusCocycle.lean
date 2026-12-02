import Langlands.Covering.BrylinskiDeligne.SteinbergRankOneCentralityProof
import Langlands.Covering.BrylinskiDeligne.SymplecticSteinbergK2
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Group
import Mathlib.Tactic.Ring

/-! # The torus defect cocycle in a rank-one Steinberg group -/

namespace Langlands.Covering.BrylinskiDeligne.SteinbergGroup

open scoped IsMulCommutative

variable {F ι : Type*} [Field F] (D : SteinbergPresentationData ι)

local notation "x" => rootGenerator (F := F) D
local notation "w" => weylWord (F := F) D
local notation "h" => torusWord (F := F) D
local notation "c" => torusDefect (F := F) D

private theorem root_add (α : ι) (s t : F) : x α s * x α t = x α (s + t) :=
  (rootGenerator_satisfiesSteinbergRelations D).1 α s t

private theorem root_neg (α : ι) (t : F) : x α (-t) = (x α t)⁻¹ := by
  have hzero : x α 0 = 1 := by
    apply mul_left_cancel (a := x α 0)
    simpa only [zero_add, mul_one] using root_add D α (0 : F) 0
  apply eq_inv_of_mul_eq_one_right
  rw [root_add, add_neg_cancel, hzero]

theorem torusWord_one (α : ι) : h α 1 = 1 := by
  change w α 1 * w α (-1) = 1
  rw [weylWord_neg, mul_inv_cancel]

private theorem weylWord_eq_torusWord_mul (α : ι) (a : Fˣ) :
    w α a = h α a * w α 1 := by
  change w α a = w α a * w α (-1) * w α 1
  rw [weylWord_neg, inv_mul_cancel_right]

private theorem torusWord_mul_torusWord (α : ι) (a b : Fˣ) :
    h α a * h α b = c α a b * h α (a * b) := by
  change _ = h α a * h α b * (h α (a * b))⁻¹ * h α (a * b)
  rw [inv_mul_cancel_right]

private theorem mul_neg_mul_inv (a b : Fˣ) : b * -(a * b)⁻¹ = -a⁻¹ := by
  rw [mul_neg, mul_inv_rev, ← mul_assoc, mul_inv_cancel, one_mul]

/-- Each torus defect belongs to the kernel of the torus-defect quotient map. -/
theorem torusDefect_mem_ker_toTorusDefectQuotient (α : ι) (a b : Fˣ) :
    c α a b ∈ (toTorusDefectQuotient D).ker := by
  rw [ker_toTorusDefectQuotient]
  exact Subgroup.subset_normalClosure
    (Set.mem_iUnion.mpr ⟨α, Set.mem_iUnion.mpr ⟨a, Set.mem_iUnion.mpr ⟨b, rfl⟩⟩⟩)

private theorem bruhat_difference (u v d : Fˣ) (hd : (d : F) = (u : F) * (v : F) - 1) :
    (↑(d * v⁻¹) : F) = (u : F) + -(v : F)⁻¹ := by
  rw [Units.val_mul, Units.val_inv_eq_inv_val, hd, sub_mul, mul_assoc,
    mul_inv_cancel₀ v.ne_zero, mul_one, one_mul, sub_eq_add_neg]

private theorem bruhat_outer_parameter (u v d : Fˣ)
    (hd : (d : F) = (u : F) * (v : F) - 1) :
    (↑(d * v⁻¹) : F)⁻¹ = (u : F)⁻¹ + ((u : F)⁻¹) ^ 2 * (↑(d * u⁻¹) : F)⁻¹ := by
  have hsum : (d : F) + 1 = (u : F) * (v : F) := by rw [hd, sub_add_cancel]
  simp only [Units.val_mul, Units.val_inv_eq_inv_val, mul_inv_rev, inv_inv]
  calc
    _ = ((u : F)⁻¹ * ((u : F) * (v : F))) * (d : F)⁻¹ := by
      rw [inv_mul_cancel_left₀ u.ne_zero]
    _ = _ := by
      rw [← hsum]
      field_simp [d.ne_zero, u.ne_zero]

variable (hRank : D.rank = .one) (α : ι)

local notation "y" => x (D.opposite α)
local notation "W" => w α (1 : Fˣ)

private theorem oppositeRoot_neg_unit (a : Fˣ) :
    y (-(a : F)) = x α (-(a : F)⁻¹) * w α a⁻¹ * x α (-(a : F)⁻¹) := by
  simp only [SteinbergPresentationData.weylWord, Units.val_inv_eq_inv_val, inv_inv]
  rw [root_neg D α]
  group

include hRank

/-- Relation (B′) identifies the Weyl words in the two opposite roots. -/
theorem weylWord_opposite (a : Fˣ) : w (D.opposite α) a = w α (-a⁻¹) := by
  have hw (b : Fˣ) : w α b = w (D.opposite α) (-b⁻¹) := by
    have he := conj_weylWord_rootGenerator D hRank α b (b : F)
    have hs : -((b : F) ^ 2)⁻¹ * (b : F) = -(b : F)⁻¹ := by field_simp
    rw [hs, MulAut.conj_apply, mul_inv_eq_iff_eq_mul] at he
    change w α b * x α (b : F) =
      x (D.opposite α) (-(b : F)⁻¹) * (x α (b : F) *
        x (D.opposite α) (-(b : F)⁻¹) * x α (b : F)) at he
    simp only [← mul_assoc] at he
    have hc := mul_right_cancel he
    simpa only [SteinbergPresentationData.weylWord, D.opposite_involutive α, Units.val_neg,
      Units.val_inv_eq_inv_val, inv_neg, inv_inv, neg_neg] using hc
  simpa only [inv_neg, inv_inv, neg_neg] using (hw (-a⁻¹)).symm

private theorem conj_weylWord_one_weylWord (a : Fˣ) :
    MulAut.conj (w α 1) (w α a) = w α a⁻¹ := by
  change MulAut.conj (w α 1)
    (x α (a : F) * x (D.opposite α) (-(a : F)⁻¹) * x α (a : F)) = _
  simp only [map_mul, conj_weylWord_rootGenerator D hRank,
    conj_weylWord_opposite_rootGenerator D hRank, Units.val_one, one_pow,
    inv_one, neg_one_mul, neg_neg]
  calc
    _ = w (D.opposite α) (-a) := by
      simp only [SteinbergPresentationData.weylWord, D.opposite_involutive α,
        Units.val_neg, inv_neg, neg_neg]
    _ = w α a⁻¹ := by rw [weylWord_opposite D hRank, inv_neg, neg_neg]

/-- The unit Weyl word acts on the torus word by inversion of its parameter. -/
theorem conj_weylWord_one_torusWord (a : Fˣ) :
    MulAut.conj (w α 1) (h α a) = h α a⁻¹ := by
  change MulAut.conj (w α 1) (w α a * w α (-1)) = w α a⁻¹ * w α (-1)
  rw [map_mul, conj_weylWord_one_weylWord D hRank, conj_weylWord_one_weylWord D hRank,
    inv_neg, inv_one]

/-- The torus word of the opposite root is the inverse torus word. -/
theorem torusWord_opposite (a : Fˣ) : h (D.opposite α) a = (h α a)⁻¹ := by
  change w (D.opposite α) a * w (D.opposite α) (-1) = (w α a * w α (-1))⁻¹
  rw [weylWord_opposite D hRank, weylWord_opposite D hRank, inv_neg, inv_one, neg_neg,
    weylWord_neg, ← conj_weylWord_one_weylWord D hRank, MulAut.conj_apply, weylWord_neg]
  group

private theorem torusDefect_neg_inv (a : Fˣ) : c α a (-a⁻¹) = 1 := by
  change h α a * h α (-a⁻¹) * (h α (a * -a⁻¹))⁻¹ = 1
  rw [mul_neg, mul_inv_cancel]
  change (w α a * w α (-1)) * (w α (-a⁻¹) * w α (-1)) *
    (w α (-1) * w α (-1))⁻¹ = 1
  rw [weylWord_neg D α a⁻¹, weylWord_neg D α 1,
    ← conj_weylWord_one_weylWord D hRank, MulAut.conj_apply]
  group

private theorem weylWord_one_conj_root (z : F) :
    W * x α z * W⁻¹ = y (-z) := by
  simpa only [MulAut.conj_apply, Units.val_one, one_pow, inv_one, neg_one_mul] using
    conj_weylWord_rootGenerator D hRank α (1 : Fˣ) z

private theorem oppositeRoot_mul_weylWord (a : Fˣ) (z : F) :
    y z * w α a = w α a * x α (-((a : F) ^ 2) * z) := by
  have he := conj_weylWord_opposite_rootGenerator D hRank α (-a) z
  rw [weylWord_neg, MulAut.conj_apply, inv_inv, mul_assoc, inv_mul_eq_iff_eq_mul] at he
  simpa only [Units.val_neg, neg_sq] using he

private theorem torusWord_mul_root (a : Fˣ) (z : F) :
    h α a * x α z = x α ((a : F) ^ 2 * z) * h α a :=
  mul_inv_eq_iff_eq_mul.mp (conj_torusWord_rootGenerator D hRank α a z)

private theorem inv_weylWord_one_mul_root (a : Fˣ) :
    W⁻¹ * x α (a : F) = x α (-(a : F)⁻¹) * h α a⁻¹ * y ((a : F)⁻¹) := by
  calc
    _ = y (-(a : F)) * W⁻¹ := by
      have he := conj_weylWord_rootGenerator D hRank α (-(1 : Fˣ)) (a : F)
      rw [weylWord_neg, MulAut.conj_apply, mul_inv_eq_iff_eq_mul] at he
      simpa only [Units.val_neg, Units.val_one, neg_sq, one_pow, inv_one, neg_one_mul] using he
    _ = (x α (-(a : F)⁻¹) * (h α a⁻¹ * W) * x α (-(a : F)⁻¹)) * W⁻¹ := by
      rw [oppositeRoot_neg_unit, weylWord_eq_torusWord_mul D α a⁻¹]
    _ = x α (-(a : F)⁻¹) * h α a⁻¹ * (W * x α (-(a : F)⁻¹) * W⁻¹) := by group
    _ = _ := by rw [weylWord_one_conj_root D hRank, neg_neg]

-- Compare the middle torus words in the two decompositions of the same rank-one word.
private theorem torusWord_bruhat (u v d : Fˣ) (hd : (d : F) = (u : F) * (v : F) - 1) :
    h α (d * v⁻¹)⁻¹ * h α v⁻¹ = h α u⁻¹ * h α (d * u⁻¹)⁻¹ := by
  let t := d * v⁻¹
  let s := d * u⁻¹
  have hd' : (d : F) = (v : F) * (u : F) - 1 := by
    rwa [mul_comm (v : F) (u : F)]
  have ht : (t : F) = (u : F) + -(v : F)⁻¹ := bruhat_difference u v d hd
  have hs : (s : F) = (v : F) + -(u : F)⁻¹ := bruhat_difference v u d hd'
  have first :
      W⁻¹ * x α (u : F) * W * x α (v : F) * W⁻¹ =
        x α (-(t : F)⁻¹) * h α t⁻¹ * h α v⁻¹ * W *
          x α (-(((v : F)⁻¹) ^ 2) * (t : F)⁻¹ + -(v : F)⁻¹) := by
    calc
      _ = W⁻¹ * x α (u : F) * (W * x α (v : F) * W⁻¹) := by group
      _ = W⁻¹ * x α (u : F) *
          (x α (-(v : F)⁻¹) * w α v⁻¹ * x α (-(v : F)⁻¹)) := by
        rw [weylWord_one_conj_root D hRank, oppositeRoot_neg_unit]
      _ = W⁻¹ * x α (t : F) * w α v⁻¹ * x α (-(v : F)⁻¹) := by
        rw [ht, ← root_add]
        group
      _ = x α (-(t : F)⁻¹) * h α t⁻¹ * (y ((t : F)⁻¹) * w α v⁻¹) *
          x α (-(v : F)⁻¹) := by
        rw [inv_weylWord_one_mul_root D hRank]
        group
      _ = _ := by
        rw [oppositeRoot_mul_weylWord D hRank, Units.val_inv_eq_inv_val,
          weylWord_eq_torusWord_mul D α v⁻¹, ← root_add]
        group
  have second :
      W⁻¹ * x α (u : F) * W * x α (v : F) * W⁻¹ =
        x α (-(u : F)⁻¹ + ((u : F)⁻¹) ^ 2 * (-(s : F)⁻¹)) * h α u⁻¹ *
          h α s⁻¹ * W * x α (-(s : F)⁻¹) := by
    have hy : y ((u : F)⁻¹) * W = W * x α (-(u : F)⁻¹) := by
      simpa only [Units.val_one, one_pow, neg_one_mul] using
        oppositeRoot_mul_weylWord D hRank α (1 : Fˣ) ((u : F)⁻¹)
    calc
      _ = x α (-(u : F)⁻¹) * h α u⁻¹ * (y ((u : F)⁻¹) * W) * x α (v : F) * W⁻¹ := by
        rw [inv_weylWord_one_mul_root D hRank]
        group
      _ = x α (-(u : F)⁻¹) * h α u⁻¹ * (W * x α (s : F) * W⁻¹) := by
        rw [hy, hs, add_comm, ← root_add]
        group
      _ = x α (-(u : F)⁻¹) * h α u⁻¹ *
          (x α (-(s : F)⁻¹) * w α s⁻¹ * x α (-(s : F)⁻¹)) := by
        rw [weylWord_one_conj_root D hRank, oppositeRoot_neg_unit]
      _ = x α (-(u : F)⁻¹) * (h α u⁻¹ * x α (-(s : F)⁻¹)) * w α s⁻¹ * x α (-(s : F)⁻¹) := by
        group
      _ = _ := by
        rw [torusWord_mul_root D hRank, Units.val_inv_eq_inv_val,
          weylWord_eq_torusWord_mul D α s⁻¹, ← root_add]
        group
  have hleft : -(t : F)⁻¹ = -(u : F)⁻¹ + ((u : F)⁻¹) ^ 2 * (-(s : F)⁻¹) := by
    rw [show (t : F)⁻¹ = (u : F)⁻¹ + ((u : F)⁻¹) ^ 2 * (s : F)⁻¹ from
      bruhat_outer_parameter u v d hd]
    ring
  have hright : -(((v : F)⁻¹) ^ 2) * (t : F)⁻¹ + -(v : F)⁻¹ = -(s : F)⁻¹ := by
    rw [show (s : F)⁻¹ = (v : F)⁻¹ + ((v : F)⁻¹) ^ 2 * (t : F)⁻¹ from
      bruhat_outer_parameter v u d hd']
    ring
  rw [hleft, hright] at first
  apply mul_right_cancel (b := W)
  apply mul_right_cancel (b := x α (-(s : F)⁻¹))
  apply mul_left_cancel (a := x α (-(u : F)⁻¹ + ((u : F)⁻¹) ^ 2 * (-(s : F)⁻¹)))
  simpa only [mul_assoc] using first.symm.trans second

variable (hRoots : ∃ β : ι, D.opposite β ≠ β ∧ ∀ γ : ι, γ = β ∨ γ = D.opposite β)

include hRoots

private theorem torusDefect_mem_center (a b : Fˣ) :
    c α a b ∈ Subgroup.center (SteinbergGroup F D) :=
  steinbergRankOneCentrality F D hRank hRoots (torusDefect_mem_ker_toTorusDefectQuotient D α a b)

private theorem torusDefect_cocycle (a b d : Fˣ) :
    c α a b * c α (a * b) d = c α a (b * d) * c α b d := by
  apply mul_right_cancel (b := h α (a * b * d))
  have hcomm := Subgroup.mem_center_iff.mp (torusDefect_mem_center D hRank α hRoots b d)
  calc
    _ = (h α a * h α b) * h α d := by
      rw [mul_assoc, ← torusWord_mul_torusWord, ← mul_assoc, ← torusWord_mul_torusWord]
    _ = h α a * (c α b d * h α (b * d)) := by
      rw [mul_assoc, torusWord_mul_torusWord D α b d]
    _ = c α b d * (h α a * h α (b * d)) := by rw [← mul_assoc, hcomm (h α a), mul_assoc]
    _ = _ := by
      rw [torusWord_mul_torusWord D α a (b * d), ← mul_assoc, ← hcomm (c α a (b * d)),
        mul_assoc a b d]

private theorem torusDefect_inv_inv (a b : Fˣ) :
    c α a b = c α a⁻¹ b⁻¹ := by
  have hcomm := Subgroup.mem_center_iff.mp (torusDefect_mem_center D hRank α hRoots a b) W
  calc
    _ = MulAut.conj W (c α a b) := by rw [MulAut.conj_apply, hcomm, mul_inv_cancel_right]
    _ = _ := by
      change MulAut.conj W (h α a * h α b * (h α (a * b))⁻¹) =
        h α a⁻¹ * h α b⁻¹ * (h α (a⁻¹ * b⁻¹))⁻¹
      simp only [map_mul, map_inv, conj_weylWord_one_torusWord D hRank, mul_inv_rev, mul_comm b⁻¹]

private theorem torusDefect_rotate (a b : Fˣ) :
    c α a b = c α b (-(a * b)⁻¹) := by
  have he := torusDefect_cocycle D hRank α hRoots a b (-(a * b)⁻¹)
  rwa [torusDefect_neg_inv D hRank, mul_neg_mul_inv, torusDefect_neg_inv D hRank,
    mul_one, one_mul] at he

private theorem torusDefect_rotate_twice (a b : Fˣ) :
    c α a b = c α (-(a * b)⁻¹) a := by
  calc
    _ = c α b (-(a * b)⁻¹) := torusDefect_rotate D hRank α hRoots a b
    _ = _ := by
      rw [torusDefect_rotate D hRank α hRoots b (-(a * b)⁻¹), mul_neg_mul_inv, inv_neg, inv_inv,
        neg_neg]

private theorem torusDefect_bruhat (u v d : Fˣ) (hd : (d : F) = (u : F) * (v : F) - 1) :
    c α (-d⁻¹) u = c α (-d⁻¹) (d * v⁻¹) := by
  let t := d * v⁻¹
  let s := d * u⁻¹
  have htv : t * v = d := inv_mul_cancel_right d v
  have hus : u * s = d := by dsimp only [s]; rw [mul_comm u, inv_mul_cancel_right]
  have he : h α t⁻¹ * h α v⁻¹ = h α u⁻¹ * h α s⁻¹ := torusWord_bruhat D hRank α u v d hd
  rw [torusWord_mul_torusWord D α t⁻¹ v⁻¹, torusWord_mul_torusWord D α u⁻¹ s⁻¹,
    ← torusDefect_inv_inv D hRank α hRoots t v, ← torusDefect_inv_inv D hRank α hRoots u s,
    ← mul_inv_rev v t, ← mul_inv_rev s u, mul_comm v t, mul_comm s u, htv, hus] at he
  calc
    _ = c α (-(u * s)⁻¹) u := by rw [hus]
    _ = c α u s := (torusDefect_rotate_twice D hRank α hRoots u s).symm
    _ = c α t v := (mul_right_cancel he).symm
    _ = c α (-(t * v)⁻¹) t := torusDefect_rotate_twice D hRank α hRoots t v
    _ = _ := by rw [htv]

private theorem torusDefect_one_sub_mul (a b : Fˣ) (ha : a ≠ 1) :
    c α a b = c α a (oneSubUnit a ha * b) := by
  let u := oneSubUnit a ha * b
  let d := -a⁻¹
  let v := d * b⁻¹
  have hd : (d : F) = (u : F) * (v : F) - 1 := by
    simp only [u, v, d, Units.val_mul, Units.val_neg, Units.val_inv_eq_inv_val, coe_oneSubUnit]
    field_simp [a.ne_zero, b.ne_zero]
    ring
  have hparam : -d⁻¹ = a := by simp only [d, inv_neg, inv_inv, neg_neg]
  have ht : d * v⁻¹ = b := by
    dsimp only [v]
    rw [mul_inv_rev, inv_inv, mul_left_comm d b, mul_inv_cancel, mul_one]
  exact (by simpa only [hparam, ht, u] using torusDefect_bruhat D hRank α hRoots u v d hd :
    c α a (oneSubUnit a ha * b) = c α a b).symm

private theorem rankOneTorusKernel_isMulCommutative :
    IsMulCommutative (toTorusDefectQuotient (F := F) D).ker :=
  isMulCommutative_iff.mpr fun a b => Subtype.ext <|
    Subgroup.mem_center_iff.mp (steinbergRankOneCentrality F D hRank hRoots b.property) a.val

@[instance_reducible] private def rankOneTorusKernelCommGroup :
    CommGroup (toTorusDefectQuotient (F := F) D).ker := by
  have := rankOneTorusKernel_isMulCommutative (F := F) D hRank hRoots
  infer_instance

/-- The rank-one torus defects satisfy the three Steinberg cocycle relations in the kernel. -/
private def rankOneTorusCocycle (root : ι) :
    @SteinbergCocycle F _ (toTorusDefectQuotient (F := F) D).ker
      (rankOneTorusKernelCommGroup D hRank hRoots) := by
  letI := rankOneTorusKernelCommGroup (F := F) D hRank hRoots
  exact {
    toFun a b := ⟨c root a b, torusDefect_mem_ker_toTorusDefectQuotient D root a b⟩
    cocycle a b d := Subtype.ext (torusDefect_cocycle D hRank root hRoots a b d)
    one_one := Subtype.ext (by
      change h root (1 : Fˣ) * h root 1 * (h root (1 * 1))⁻¹ = 1
      simp only [one_mul, torusWord_one, inv_one])
    inv_inv a b := Subtype.ext (torusDefect_inv_inv D hRank root hRoots a b)
    one_sub_mul a b ha := Subtype.ext (torusDefect_one_sub_mul D hRank root hRoots a b ha) }

private theorem torusDefect_opposite (a b : Fˣ) :
    c (D.opposite α) a b = (c α b a)⁻¹ := by
  have hcomm := Subgroup.mem_center_iff.mp
    ((Subgroup.center _).inv_mem (torusDefect_mem_center D hRank α hRoots b a)) (h α (a * b))
  change h (D.opposite α) a * h (D.opposite α) b * (h (D.opposite α) (a * b))⁻¹ = _
  rw [torusWord_opposite D hRank, torusWord_opposite D hRank, torusWord_opposite D hRank,
    inv_inv, ← mul_inv_rev, torusWord_mul_torusWord D α b a, mul_comm b a, mul_inv_rev,
    mul_assoc, ← hcomm, inv_mul_cancel_left]

/-- The symbol evaluation onto the kernel of the rank-one torus-defect quotient. -/
def rankOneTorusKernelMap (root : ι) :
    SymplecticSteinbergK2 F →* (toTorusDefectQuotient (F := F) D).ker := by
  letI := rankOneTorusKernelCommGroup (F := F) D hRank hRoots
  exact SymplecticSteinbergK2.lift (rankOneTorusCocycle D hRank hRoots root)

@[simp] theorem coe_rankOneTorusKernelMap_symbol (root : ι) (a b : Fˣ) :
    (↑(rankOneTorusKernelMap D hRank hRoots root (SymplecticSteinbergK2.symbol a b)) :
      SteinbergGroup F D) = c root a b := by
  let _ := rankOneTorusKernelCommGroup (F := F) D hRank hRoots
  rw [rankOneTorusKernelMap, SymplecticSteinbergK2.lift_symbol]
  rfl

theorem rankOneTorusKernelMap_surjective (root : ι) :
    Function.Surjective (rankOneTorusKernelMap (F := F) D hRank hRoots root) := by
  let f := (toTorusDefectQuotient (F := F) D).ker.subtype.comp
    (rankOneTorusKernelMap D hRank hRoots root)
  have hsymbol (a b : Fˣ) : f (SymplecticSteinbergK2.symbol a b) = c root a b :=
    coe_rankOneTorusKernelMap_symbol D hRank hRoots root a b
  let _ : f.range.Normal := by
    apply Subgroup.normal_of_le_center
    rintro _ ⟨z, rfl⟩
    exact steinbergRankOneCentrality F D hRank hRoots
      (rankOneTorusKernelMap D hRank hRoots root z).property
  have hker : (toTorusDefectQuotient (F := F) D).ker ≤ f.range := by
    rw [ker_toTorusDefectQuotient]
    apply Subgroup.normalClosure_le_normal
    simp only [Set.iUnion_subset_iff, Set.singleton_subset_iff, SetLike.mem_coe]
    intro β a b
    have hRoot : β = root ∨ β = D.opposite root := by
      obtain ⟨γ, -, hγ⟩ := hRoots
      rcases hγ root with rfl | rfl
      · exact hγ β
      · simpa only [D.opposite_involutive γ, or_comm] using hγ β
    rcases hRoot with hβ | hβ
    · rw [hβ]
      exact ⟨SymplecticSteinbergK2.symbol a b, hsymbol a b⟩
    · rw [hβ]
      refine ⟨(SymplecticSteinbergK2.symbol b a)⁻¹, ?_⟩
      rw [map_inv, hsymbol, torusDefect_opposite D hRank root hRoots]
  intro z
  obtain ⟨s, hs⟩ := hker z.property
  exact ⟨s, Subtype.ext hs⟩

end Langlands.Covering.BrylinskiDeligne.SteinbergGroup
