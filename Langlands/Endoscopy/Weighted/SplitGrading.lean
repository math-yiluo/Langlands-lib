import Langlands.Endoscopy.Weighted.FieldComparison
import Langlands.Endoscopy.Weighted.ToralLabel

/-! # Split grading from an actual uniformizer and residue coordinates -/

noncomputable section

namespace Langlands.Endoscopy.Weighted.FieldFrame

open FML IsLocalRing

universe u v

private def extendOrd : WithTop ℤ →+o WithTop ℚ where
  toFun := WithTop.map (fun z : ℤ => (z : ℚ))
  map_zero' := by change ((↑(0 : ℤ) : ℚ) : WithTop ℚ) = 0; simp
  map_add' := WithTop.map_add (Int.castRingHom ℚ)
  monotone' := (Int.cast_mono (R := ℚ)).withTop_map

variable {k : Type v} [Field k] [Finite k] {F : Type u} [Field F]
  [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

/-- Integral valuation, viewed in the common rational depth group. -/
def splitVal (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] : AddValuation F (WithTop ℚ) :=
  (ord F).map extendOrd rfl

/-- Elements of the local field of valuation at least `r`. -/
def splitPiece (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (r : ℚ) : AddSubgroup F where
  carrier := {x | (r : WithTop ℚ) ≤ splitVal F x}
  zero_mem' := by simp [(splitVal F).map_zero]
  add_mem' := fun {x y} hx hy => (le_min hx hy).trans ((splitVal F).map_add x y)
  neg_mem' := by
    intro x hx
    change _ ≤ splitVal F (-x)
    rwa [(splitVal F).map_neg]

variable (A : FieldFrame k F)

theorem ord_uniformizer_zpow (n : ℤ) : ord F (A.uniformizer ^ n) = (n : WithTop ℤ) := by
  have h (m : ℕ) : ord F (A.uniformizer ^ m) = ((m : ℤ) : WithTop ℤ) := by
    rw [(ord F).map_pow, A.ord_uniformizer, nsmul_one]
    rfl
  cases n with
  | ofNat m => rw [Int.ofNat_eq_natCast, zpow_natCast, h]
  | negSucc m =>
    rw [zpow_negSucc, (ord F).map_inv, h]
    rfl

private theorem scaled_integral (r : ℚ) (x : splitPiece F r) :
    0 ≤ ord F (x.val * A.uniformizer ^ (-⌊r⌋)) := by
  have hx : (r : WithTop ℚ) ≤ WithTop.map (fun z : ℤ => (z : ℚ)) (ord F x.val) := x.property
  rw [ord_mul, A.ord_uniformizer_zpow]
  generalize ord F x.val = v at hx ⊢
  cases v with
  | top => simp
  | coe n =>
    rw [WithTop.map_coe, WithTop.coe_le_coe] at hx
    rw [← WithTop.coe_add, ← WithTop.coe_zero, WithTop.coe_le_coe]
    have h : ⌊r⌋ ≤ n := by exact_mod_cast (Int.floor_le r).trans hx
    omega

/-- Scale out the integral depth and pass to residue coordinates. At a nonintegral
threshold the result is always zero. -/
def splitReduce (r : ℚ) : splitPiece F r →+ k :=
  let f : splitPiece F r →+ ringOfIntegers F :=
    { toFun := fun x => ⟨x.val * A.uniformizer ^ (-⌊r⌋),
        (ord_nonneg_iff_mem_integer F _).mp (A.scaled_integral r x)⟩
      map_zero' := Subtype.ext (zero_mul _)
      map_add' := fun x y => Subtype.ext (add_mul x.val y.val _) }
  A.residue.toRingHom.toAddMonoidHom.comp ((IsLocalRing.residue (ringOfIntegers F)).toAddMonoidHom.comp f)

private theorem ker_splitReduce (r : ℚ) (x : splitPiece F r) :
    A.splitReduce r x = 0 ↔ (r : WithTop ℚ) < splitVal F x := by
  let y : ringOfIntegers F := ⟨x.val * A.uniformizer ^ (-⌊r⌋),
    (ord_nonneg_iff_mem_integer F _).mp (A.scaled_integral r x)⟩
  change A.residue (IsLocalRing.residue _ y) = 0 ↔ (r : WithTop ℚ) <
    WithTop.map (fun z : ℤ => (z : ℚ)) (ord F x.val)
  rw [map_eq_zero_iff A.residue A.residue.injective, residue_eq_zero_iff,
    mem_maximalIdeal_iff_ord_pos]
  change 0 < ord F (x.val * A.uniformizer ^ (-⌊r⌋)) ↔ _
  rw [ord_mul, A.ord_uniformizer_zpow]
  generalize ord F x.val = v at *
  cases v with
  | top => simp
  | coe n =>
    rw [WithTop.map_coe, WithTop.coe_lt_coe, ← WithTop.coe_add, ← WithTop.coe_zero,
      WithTop.coe_lt_coe, ← Int.floor_lt]
    omega

/-- The base field grading for a split toral chart. -/
def splitGrading : GradedField F k where
  val := splitVal F
  piece := splitPiece F
  mem_piece _ _ := Iff.rfl
  reduce := A.splitReduce
  ker_reduce := A.ker_splitReduce
  tame := by
    intro r x hx
    change WithTop.map (fun z : ℤ => (z : ℚ)) (ord F x) = (r : WithTop ℚ) at hx
    generalize ord F x = v at hx
    cases v with
    | top => simp at hx
    | coe n =>
      rw [WithTop.map_coe, WithTop.coe_eq_coe] at hx
      rw [← hx, Rat.den_intCast]
      exact (CharP.prime_ringChar k).not_dvd_one

end Langlands.Endoscopy.Weighted.FieldFrame
