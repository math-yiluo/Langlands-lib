import Langlands.Endoscopy.Tempered.SplitNilContractionStatement
import Langlands.Endoscopy.Tempered.SplitNilWeightsProof
import Langlands.Endoscopy.Classical.SplitBCTorusProof

/-! # A single torus translation contracting split nilpotents

The lattice criterion `mem_lieModel_iff` for `lieModel`, and the proof of
`SplitNilContractionStatement` by conjugating the integral coordinates of
`SplitNilWeightsStatement` with one diagonal element of the split torus. -/

noncomputable section
namespace Langlands.Endoscopy.SplitBC
open scoped _root_.Matrix
open ValuativeRel

variable {F : Type} [Field F] [CharZero F] {b : Family} {n : ℕ}
attribute [local instance] adjointAction

/-- A skew matrix carries the model lattice into itself exactly when every
entry, rescaled by the lattice scales of its row and column, is integral. -/
theorem mem_lieModel_iff [ValuativeRel F] {x : lieSpace b n F} :
    x ∈ lieModel b n F ↔ ∀ i j, (scale b n F i : F)⁻¹ * (x.val i j * scale b n F j)
      ∈ (valuation F).integer := by
  constructor
  · intro h i j
    have h' := mem_modelLattice_iff.mp (h _ (basisVec_mem j)) i
    rw [basisVec, Matrix.mulVec_single] at h'
    exact h'
  · intro h v hv
    apply mem_modelLattice_iff.mpr
    intro i
    rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
    refine Subring.sum_mem _ fun j _ => ?_
    have e := Subring.mul_mem _ (h i j) (mem_modelLattice_iff.mp hv j)
    rw [mul_assoc, mul_assoc, ← mul_assoc (scale b n F j : F),
      mul_inv_cancel₀ (Units.ne_zero _), one_mul] at e
    exact e

namespace SplitNilContraction

private def coords (d : Index b n → ℤ) (p : Fˣ) (j : Fin n) := p ^ d (row b j)

omit [CharZero F] in
private theorem weight_eq (d : Index b n → ℤ) (hd : ∀ i, d i.rev = -d i)
    (p : Fˣ) (i : Index b n) : weight b i (coords d p) = p ^ d i := by
  rw [weight]
  split
  · rfl
  · split
    · change (p ^ d i.rev)⁻¹ = _
      rw [hd, zpow_neg, inv_inv]
    · rename_i hi hr
      have he : i.rev = i := by
        apply Fin.ext
        have hl := i.isLt
        rw [Fin.val_rev] at hr ⊢
        cases b <;> simp only [size] at hl hr ⊢ <;> omega
      have h := hd i
      rw [he] at h
      rw [show d i = 0 by omega, zpow_zero]
      rfl

private def torusPoint (d : Index b n → ℤ) (p : Fˣ) : points b n F :=
  ⟨diagonal b (coords d p), (torusStatement F b n).2.1 _⟩

private theorem act (d : Index b n → ℤ) (hd : ∀ i, d i.rev = -d i)
    (p : Fˣ) (x : lieSpace b n F) (i j : Index b n) :
    (torusPoint d p • x).val i j = (p : F) ^ (d i - d j) * x.val i j := by
  let s := coords d p
  change ((diagonal b s).val * x.val * ((diagonal b s)⁻¹).val) i j = _
  rw [← map_inv]
  have h (a : Fin n → Fˣ) : (diagonal b a).val =
      Matrix.diagonal (fun l => (weight b l a).val) := rfl
  rw [h, h, Matrix.mul_diagonal, Matrix.diagonal_mul, map_inv, weight_eq d hd,
    weight_eq d hd, Units.val_inv_eq_inv_val, Units.val_zpow_eq_zpow_val,
    Units.val_zpow_eq_zpow_val, zpow_sub₀ (Units.ne_zero _), div_eq_mul_inv]
  ring

private theorem inv_act (d : Index b n → ℤ) (hd : ∀ i, d i.rev = -d i)
    (p : Fˣ) (x : lieSpace b n F) (i j : Index b n) :
    ((torusPoint d p)⁻¹ • x).val i j = (p : F) ^ (d j - d i) * x.val i j := by
  have e := act d hd p ((torusPoint d p)⁻¹ • x) i j
  rw [smul_inv_smul] at e
  rw [e, ← mul_assoc, ← zpow_add₀ (Units.ne_zero _), show d j - d i + (d i - d j) = 0 by
    omega, zpow_zero, one_mul]

omit [CharZero F] in
private theorem skew_iff (X : Mat b n F) : X ∈ lieSpace b n F ↔ ∀ i j,
    X i j * (gramSign b n F i : F) + (gramSign b n F j : F) * X j.rev i.rev = 0 := by
  have e (i j : Index b n) :
      (Xᵀ * gram b n F + gram b n F * X) j i.rev =
        X i j * (gramSign b n F i : F) + (gramSign b n F j : F) * X j.rev i.rev := by
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, gram_eq,
      Matrix.of_apply, Fin.rev_injective.eq_iff, mul_ite, ite_mul, zero_mul, mul_zero]
    simp
  change Xᵀ * gram b n F + gram b n F * X = 0 ↔ _
  constructor
  · intro h i j
    rw [← e, h, Matrix.zero_apply]
  · intro h
    ext i j
    have h' := (e j.rev i).trans (h j.rev i)
    rwa [Fin.rev_rev] at h'

private def positive (d : Index b n → ℤ) (hd : ∀ i, d i.rev = -d i)
    (x : lieSpace b n F) : lieSpace b n F :=
  ⟨Matrix.of fun i j => if d j < d i then x.val i j else 0, by
    refine (skew_iff _).mpr ?_
    intro i j
    simp only [Matrix.of_apply, hd, neg_lt_neg_iff]
    split
    · exact (skew_iff _).mp x.property i j
    · simp⟩

omit [CharZero F] in
private theorem commute (k : points b n F) (a : Fˣ) (x : lieSpace b n F) :
    k • a • x = a • k • x := by
  apply Subtype.ext
  change k.val.val * (a.val • x.val) * (k.val⁻¹).val =
    a.val • (k.val.val * x.val * (k.val⁻¹).val)
  rw [Matrix.mul_smul, Matrix.smul_mul]

omit [CharZero F] in
private theorem distrib (k : points b n F) (x y : lieSpace b n F) :
    k • (x - y) = k • x - k • y := by
  apply Subtype.ext
  change k.val.val * (x.val - y.val) * (k.val⁻¹).val =
    k.val.val * x.val * (k.val⁻¹).val - k.val.val * y.val * (k.val⁻¹).val
  rw [mul_sub, sub_mul]

variable [ValuativeRel F]

private theorem preserve (k : points b n F)
    (hk : ∀ v, k.val.val *ᵥ v ∈ modelLattice b n F ↔ v ∈ modelLattice b n F)
    (x : lieSpace b n F) (hx : x ∈ lieModel b n F) : k • x ∈ lieModel b n F := by
  intro v hv
  change (k.val.val * x.val * (k.val⁻¹).val) *ᵥ v ∈ modelLattice b n F
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hk]
  apply hx
  rw [← hk, Matrix.mulVec_mulVec, Units.mul_inv, Matrix.one_mulVec]
  exact hv

private theorem preserve_iff (k : points b n F)
    (hk : ∀ v, k.val.val *ᵥ v ∈ modelLattice b n F ↔ v ∈ modelLattice b n F)
    (x : lieSpace b n F) : k • x ∈ lieModel b n F ↔ x ∈ lieModel b n F := by
  refine ⟨fun hx => ?_, preserve k hk x⟩
  have hki (v) : (k⁻¹).val.val *ᵥ v ∈ modelLattice b n F ↔ v ∈ modelLattice b n F := by
    rw [← hk, Subgroup.coe_inv, Matrix.mulVec_mulVec, Units.mul_inv, Matrix.one_mulVec]
  simpa only [inv_smul_smul] using preserve k⁻¹ hki (k • x) hx

omit [CharZero F] in
private theorem integral_power (p : Fˣ) (hp : (p : F) ∈ (valuation F).integer)
    {m : ℤ} (hm : 0 ≤ m) : (p : F) ^ m ∈ (valuation F).integer := by
  rw [← Int.toNat_of_nonneg hm, zpow_natCast]
  exact Subring.pow_mem _ hp _

private theorem contract (d : Index b n → ℤ) (hd : ∀ i, d i.rev = -d i)
    (p : Fˣ) (hp : (p : F) ∈ (valuation F).integer)
    (x : lieSpace b n F) (hx : x ∈ lieModel b n F)
    (hr : ∀ i j, x.val i j ≠ 0 → d j + 2 ≤ d i) :
    p⁻¹ • torusPoint d p • x ∈ lieModel b n F := by
  refine mem_lieModel_iff.mpr fun i j => ?_
  change (scale b n F i : F)⁻¹ * (((p⁻¹).val * (torusPoint d p • x).val i j) *
    scale b n F j) ∈ _
  rw [act d hd, Units.val_inv_eq_inv_val]
  by_cases h : x.val i j = 0
  · rw [h, mul_zero, mul_zero, zero_mul, mul_zero]
    exact Subring.zero_mem _
  have hm : 0 ≤ d i - d j - 1 := by have := hr i j h; omega
  have he := Subring.mul_mem _ (integral_power p hp hm) (mem_lieModel_iff.mp hx i j)
  rw [zpow_sub₀ (Units.ne_zero _), zpow_one, div_eq_mul_inv] at he
  convert he using 1
  ring

private theorem residual (d : Index b n → ℤ) (hd : ∀ i, d i.rev = -d i)
    (p : Fˣ) (hp : (p : F) ∈ (valuation F).integer)
    (r : lieSpace b n F) (hr : r ∈ lieModel b n F) :
    positive d hd ((torusPoint d p)⁻¹ • r) - (torusPoint d p)⁻¹ • r ∈ lieModel b n F := by
  refine mem_lieModel_iff.mpr fun i j => ?_
  simp only [Submodule.coe_sub, Matrix.sub_apply, positive, Matrix.of_apply]
  split
  · rw [sub_self, zero_mul, mul_zero]
    exact Subring.zero_mem _
  next h =>
    have hm : 0 ≤ d j - d i := by omega
    rw [zero_sub, inv_act d hd]
    have he := Subring.neg_mem _ (Subring.mul_mem _ (integral_power p hp hm)
      (mem_lieModel_iff.mp hr i j))
    convert he using 1
    ring

end SplitNilContraction

open SplitNilContraction in
theorem splitNilContraction : SplitNilContractionStatement := by
  intro F _ _ _ b n p hp x hx hnil
  obtain ⟨k, d, hk, hd, hr, ht⟩ := splitNilWeights b n x hnil
  let t := torusPoint d p
  refine ⟨k⁻¹ * (t * k), ?_, ?_⟩
  · rw [← preserve_iff k hk, commute, mul_smul, smul_inv_smul, mul_smul]
    exact contract d hd p hp _ (preserve k hk x hx) hr
  · intro r hr'
    let z := positive d hd (t⁻¹ • k • r)
    have hz : ∀ i j, (k • k⁻¹ • z).val i j ≠ 0 → d j < d i := by
      rw [smul_inv_smul]
      intro i j hij
      by_contra h
      exact hij (ite_eq_right h)
    obtain ⟨y, hy⟩ := ht (k⁻¹ • z) hz
    refine ⟨k⁻¹ • z, y, ?_, hy⟩
    rw [← preserve_iff k hk, distrib, smul_inv_smul, mul_inv_rev, mul_inv_rev,
      inv_inv, mul_smul, mul_smul, smul_inv_smul]
    exact residual d hd p hp _ (preserve k hk r hr')

end Langlands.Endoscopy.SplitBC
