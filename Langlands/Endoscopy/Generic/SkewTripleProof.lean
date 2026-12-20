import Langlands.Endoscopy.Generic.SkewTriple
import Langlands.Algebra.JacobsonMorozov
import Mathlib.Algebra.Lie.AdjointAction.Basic
import Mathlib.LinearAlgebra.Eigenspace.Minpoly

/-! # The infinitesimal isometry algebra and the trace pairing -/

noncomputable section
open Module
namespace Langlands.Endoscopy.Generic
namespace SkewTriple
attribute [local instance 100] LieRing.ofAssociativeRing
variable {F : Type} [Field F] [CharZero F] {A : Type} [Ring A] [Algebra F A] [FiniteDimensional F A]

private theorem double_range (tr : A →ₗ[F] F)
    (hc : ∀ a c, tr (a * c) = tr (c * a)) (ht : ∀ a, IsNilpotent a → tr a = 0)
    (hn : ∀ a, (∀ c, tr (a * c) = 0) → a = 0) (e : A) (he : IsNilpotent e) :
    ∃ z : A, ⁅e, ⁅e, z⁆⁆ = e := by
  let B : LinearMap.BilinForm F A := LinearMap.mk₂ F (fun a c => tr (a * c))
    (by intros; simp [add_mul]) (by intros; simp) (by intros; simp [mul_add]) (by intros; simp)
  have hB : B.Nondegenerate := ⟨hn,fun c h => hn c (fun a => (hc c a).trans (h a))⟩
  let D := LieAlgebra.ad F A e
  have hskew (a c : A) : B (D a) c = - B a (D c) := by
    change tr ((e * a - a * e) * c) = -tr (a * (e * c - c * e))
    rw [sub_mul, mul_sub, map_sub, map_sub, mul_assoc e, hc e, mul_assoc a c, mul_assoc a e]
    abel
  have hsq (a c : A) : B ((D ^ 2) a) c = B a ((D ^ 2) c) := by
    rw [pow_two, End.mul_apply, End.mul_apply, hskew, hskew, neg_neg]
  have hle : (D ^ 2).range ≤ B.orthogonal (D ^ 2).ker := by
    rintro _ ⟨a, rfl⟩ c hc'
    change B c ((D ^ 2) a) = 0
    rw [← hsq, LinearMap.mem_ker.mp hc', map_zero]
    rfl
  have heq : (D ^ 2).range = B.orthogonal (D ^ 2).ker := by
    apply Submodule.eq_of_le_of_finrank_le hle
    rw [LinearMap.BilinForm.finrank_orthogonal hB]
    exact Nat.sub_le_of_le_add (D ^ 2).finrank_range_add_finrank_ker.ge
  change e ∈ (D ^ 2).range
  rw [heq]
  intro a ha
  have hz := LinearMap.mem_ker.mp ha
  change e * (e * a - a * e) - (e * a - a * e) * e = 0 at hz
  let L := _root_.Algebra.lmul F A
  have hcomm : Commute (L e) (L e * L a - L a * L e) := by
    rw [← map_mul, ← map_mul, ← map_sub]
    exact (show Commute e (e * a - a * e) from sub_eq_zero.mp hz).map L
  have hnil := LinearAlgebra.nilpotentCommutatorProduct (L e) (L a) (he.map L) hcomm
  rw [← map_mul] at hnil
  change tr (a * e) = 0
  rw [hc]
  exact ht _ ((LinearMap.isNilpotent_mulLeft_iff F (e * a)).mp hnil)

private theorem nilpotent_lower (h f : A) (hrel : ⁅h,f⁆ = -((2 : F) • f)) : IsNilpotent f := by
  let D := LieAlgebra.ad F A h
  have hp (n : ℕ) : D (f ^ n) = ((n : F) * (-2)) • (f ^ n) := by
    induction n with
    | zero => simp [D, LieAlgebra.ad_apply, Ring.lie_def]
    | succ n ih =>
      have hmul : D (f ^ n * f) = D (f ^ n) * f + f ^ n * D f := by
        change h * (f ^ n * f) - f ^ n * f * h = (h * f ^ n - f ^ n * h) * f +
          f ^ n * (h * f - f * h)
        rw [sub_mul, mul_sub, mul_assoc, mul_assoc, mul_assoc]
        abel
      have hf : D f = (-2 : F) • f := by rw [neg_smul]; exact hrel
      rw [pow_succ, hmul, ih, hf, smul_mul_assoc, mul_smul_comm, ← add_smul, Nat.cast_succ,
        add_mul, one_mul]
  by_contra hn
  have hinj : Function.Injective (fun n : ℕ => (n : F) * (-2)) := by
    intro n m heq
    exact Nat.cast_injective (mul_right_cancel₀ (by norm_num : (-2 : F) ≠ 0) heq)
  apply (Set.infinite_range_of_injective hinj).not_finite
  apply D.finite_hasEigenvalue.subset
  rintro _ ⟨n, rfl⟩
  exact End.hasEigenvalue_of_hasEigenvector (End.hasEigenvector_iff.mpr
    ⟨End.mem_eigenspace_iff.mpr (hp n), fun hz => hn ⟨n,hz⟩⟩)

omit [FiniteDimensional F A] [CharZero F] in
private theorem bracket_adj (b : A) (σ : A →ₗ[F] A) (hm : ∀ a c, σ (a * c) = σ c * σ a)
    {e z w : A} (he : σ e * b + b * e = 0) (hw : σ z * b = b * w) :
    σ ⁅e,z⁆ * b = b * ⁅e,w⁆ := by
  rw [Ring.lie_def, Ring.lie_def, map_sub, hm e z, hm z e, sub_mul, mul_assoc, mul_assoc,
    eq_neg_of_add_eq_zero_left he, hw, mul_neg, ← mul_assoc, ← mul_assoc (σ e),
    eq_neg_of_add_eq_zero_left he, hw, neg_mul, mul_assoc, mul_assoc, mul_sub]
  abel

private def skew (b : A) (σ : A →ₗ[F] A) (hm : ∀ a c, σ (a * c) = σ c * σ a) :
    LieSubalgebra F A where
  carrier := {v | σ v * b + b * v = 0}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy
    change σ x * b + b * x = 0 at hx
    change σ y * b + b * y = 0 at hy
    change σ (x + y) * b + b * (x + y) = 0
    rw [map_add, add_mul, mul_add, add_add_add_comm, hx, hy, add_zero]
  smul_mem' := by
    intro r x hx
    change σ x * b + b * x = 0 at hx
    change σ (r • x) * b + b * (r • x) = 0
    rw [map_smul, smul_mul_assoc, mul_smul_comm, ← smul_add, hx, smul_zero]
  lie_mem' := by
    intro x y hx hy
    have hy' : σ y * b = b * (-y) := by rw [mul_neg]; exact eq_neg_of_add_eq_zero_left hy
    change σ ⁅x,y⁆ * b + b * ⁅x,y⁆ = 0
    rw [bracket_adj b σ hm hx hy', lie_neg, mul_neg, neg_add_cancel]

omit [FiniteDimensional F A] [CharZero F] in
private theorem skew_preimage (b : A) (σ : A →ₗ[F] A) (hb : IsUnit b)
    (hm : ∀ a c, σ (a * c) = σ c * σ a) (hσ : Function.Involutive σ)
    (hs : σ b = b ∨ σ b = -b) {e z : A} (he : σ e * b + b * e = 0)
    (hz : ⁅e, ⁅e, z⁆⁆ = e) : ∃ v, σ v * b + b * v = 0 ∧ ⁅⁅e,v⁆, e⁆ = (2 : F) • e := by
  let w := Ring.inverse b * (σ z * b)
  have hw : σ z * b = b * w := (Ring.mul_inverse_cancel_left _ _ hb).symm
  have hw' : σ w * b = b * z := by
    have heq := congrArg σ hw.symm
    rw [hm b w, hm (σ z) b, hσ z] at heq
    rcases hs with hs | hs
    · rwa [hs] at heq
    · simpa only [hs, mul_neg, neg_mul, neg_inj] using heq
  have hw'' : ⁅e, ⁅e, w⁆⁆ = -e := by
    apply hb.mul_right_inj.mp
    rw [← bracket_adj b σ hm he (bracket_adj b σ hm he hw), hz, mul_neg]
    exact eq_neg_of_add_eq_zero_left he
  refine ⟨w - z, ?_, ?_⟩
  · rw [map_sub, sub_mul, mul_sub, hw', hw]
    abel
  · rw [← lie_skew, lie_sub, lie_sub, hw'', hz, two_smul]
    abel

end SkewTriple

open SkewTriple
attribute [local instance 100] LieRing.ofAssociativeRing

/-- The trace pairing gives an Euler element in the skew Lie algebra, where
Jacobson–Morozov completion produces a nilpotent lowering operator. -/
theorem skewTriple : SkewTripleStatement := by
  intro F _ _ A _ _ _ b σ tr hb hm hσ hs hc ht hn e he hes
  by_cases he0 : e = 0
  · exact ⟨0, 0, by simp, by simp, ⟨1,pow_one _⟩, by simp [he0], by simp [he0], by simp⟩
  obtain ⟨z,hz⟩ := double_range tr hc ht hn e he
  obtain ⟨v,hv,hve⟩ := skew_preimage b σ hb hm hσ hs hes hz
  let L := skew b σ hm
  let E : L := ⟨e,hes⟩
  let V : L := ⟨v,hv⟩
  let H := ⁅E,V⁆
  have hE : E ≠ 0 := fun h => he0 (congrArg Subtype.val h)
  have hnil : IsNilpotent (LieAlgebra.ad F L E) :=
    L.isNilpotent_ad_of_isNilpotent_ad (LieAlgebra.ad_nilpotent_of_nilpotent he)
  have hHE : ⁅H,E⁆ = (2 : F) • E := Subtype.ext hve
  obtain ⟨y,htr⟩ := Langlands.Algebra.exists_isSl2Triple_of_euler_mem_ad_range
    hE hnil hHE ⟨V,rfl⟩
  have hy : ⁅(H : A), (y : A)⁆ = -((2 : F) • (y : A)) :=
    congrArg Subtype.val (htr.lie_lie_smul_f F)
  exact ⟨H, y, H.property, y.property, nilpotent_lower _ _ hy,
    congrArg Subtype.val htr.lie_e_f, hve, hy⟩

end Langlands.Endoscopy.Generic
