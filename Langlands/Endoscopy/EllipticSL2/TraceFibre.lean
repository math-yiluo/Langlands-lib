import Langlands.Endoscopy.EllipticSL2.TraceTests
import Langlands.Endoscopy.EllipticSL2.RegularTransfer

/-! # Changes of quadratic generator on the regular trace fibres -/

noncomputable section

open scoped MatrixGroups QuadraticAlgebra
open Langlands.LocalClassField

namespace Langlands.Endoscopy.EllipticSL2

variable {F : Type} [Field F] {d e : F}

/-- Send the generator whose square is `d` to `r` times the generator whose square is `e`. -/
def changeGenerator (r : Fˣ) (h : d = e * (r : F) ^ 2) : Extension d ≃ₐ[F] Extension e where
  toFun z := ⟨z.re, (r : F) * z.im⟩
  invFun w := ⟨w.re, (↑r⁻¹ : F) * w.im⟩
  left_inv z := by ext <;> simp
  right_inv z := by ext <;> simp
  map_add' x y := by ext <;> simp [mul_add]
  map_mul' x y := by
    subst d
    ext <;> simp <;> ring
  commutes' x := by ext <;> simp

theorem norm_changeGenerator (r : Fˣ) (h : d = e * (r : F) ^ 2) (z : Extension d) :
    Algebra.norm F (changeGenerator r h z) = Algebra.norm F z := by
  subst d
  simp [norm_eq, QuadraticAlgebra.norm_def, changeGenerator]
  ring

/-- The induced map on the norm-one tori. -/
def changeGeneratorTorus (r : Fˣ) (h : d = e * (r : F) ^ 2) : Torus d →* Torus e where
  toFun z := ⟨Units.map (changeGenerator r h).toMonoidHom z.val, by
    apply MonoidHom.mem_ker.mpr
    apply Units.ext
    change Algebra.norm F (changeGenerator r h z.val.val) = 1
    rw [norm_changeGenerator, norm_eq, norm_one]⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' x y := Subtype.ext (map_mul _ x.val y.val)

@[simp] theorem torusTrace_changeGenerator (r : Fˣ) (h : d = e * (r : F) ^ 2) (z : Torus d) :
    torusTrace (changeGeneratorTorus r h z) = torusTrace z := by
  rw [torusTrace, torusTrace, trace_embed, trace_embed]
  rfl

@[simp] theorem changeGeneratorTorus_im (r : Fˣ) (h : d = e * (r : F) ^ 2) (z : Torus d) :
    (changeGeneratorTorus r h z).val.val.im = (r : F) * z.val.val.im := rfl

variable [Fact (¬ IsSquare d)] [Fact (¬ IsSquare e)]

theorem sameSquareClass_iff : IsSquare (d * e) ↔ ∃ r : Fˣ, d = e * (r : F) ^ 2 := by
  have hd : d ≠ 0 := fun h => (Fact.out : ¬ IsSquare d) (h.symm ▸ IsSquare.zero)
  have he : e ≠ 0 := fun h => (Fact.out : ¬ IsSquare e) (h.symm ▸ IsSquare.zero)
  constructor
  · rintro ⟨s,hs⟩
    have hn : s ≠ 0 := fun h => mul_ne_zero hd he (by rw [hs,h,zero_mul])
    refine ⟨Units.mk0 (s / e) (div_ne_zero hn he), ?_⟩
    rw [Units.val_mk0]
    field_simp
    linear_combination hs
  · rintro ⟨r,hr⟩
    exact ⟨e * r,by rw [hr]; ring⟩

theorem exists_regular_sameTrace (h : IsSquare (d * e)) {z : Torus d} (hz : z.val.val.im ≠ 0) :
    ∃ w : Torus e, w.val.val.im ≠ 0 ∧ torusTrace z = torusTrace w := by
  obtain ⟨r,hr⟩ := sameSquareClass_iff.mp h
  exact ⟨changeGeneratorTorus r hr z, mul_ne_zero r.ne_zero hz,
    (torusTrace_changeGenerator r hr z).symm⟩

private theorem normSubgroup_le_of_isSquare (h : IsSquare (d * e)) :
    normSubgroup d ≤ normSubgroup e := by
  obtain ⟨r,hr⟩ := sameSquareClass_iff.mp h
  rintro _ ⟨x,rfl⟩
  exact ⟨Units.map (changeGenerator r hr).toMonoidHom x, Units.ext (norm_changeGenerator r hr x)⟩

theorem normSubgroup_eq_of_isSquare (h : IsSquare (d * e)) :
    normSubgroup d = normSubgroup e :=
  le_antisymm (normSubgroup_le_of_isSquare h) (normSubgroup_le_of_isSquare (mul_comm d e ▸ h))

theorem normWeight_eq_of_isSquare (h : IsSquare (d * e)) : normWeight d = normWeight e := by
  classical
  funext x
  by_cases hx : x ≠ 0
  · rw [normWeight, normWeight, dite_eq_left hx, dite_eq_left hx]
    change (if Units.mk0 x hx ∈ normSubgroup d then (1 : ℂ) else -1) =
      (if Units.mk0 x hx ∈ normSubgroup e then 1 else -1)
    rw [normSubgroup_eq_of_isSquare h]
  · simp [not_ne_iff.mp hx]

variable [CharZero F] {z : Torus d} {w : Torus e}

omit [Fact (¬ IsSquare d)] [Fact (¬ IsSquare e)] in
theorem isSquare_of_regular_sameTrace (hz : z.val.val.im ≠ 0)
    (ht : torusTrace z = torusTrace w) : IsSquare (d * e) := by
  have hr : z.val.val.re = w.val.val.re := by
    rw [torusTrace, torusTrace, trace_embed, trace_embed] at ht
    exact mul_left_cancel₀ two_ne_zero ht
  have h := norm_one z
  have h' := norm_one w
  rw [QuadraticAlgebra.norm_def, hr] at h
  rw [QuadraticAlgebra.norm_def] at h'
  have hq : d * z.val.val.im ^ 2 = e * w.val.val.im ^ 2 := by linear_combination h' - h
  refine ⟨e * w.val.val.im / z.val.val.im, ?_⟩
  field_simp
  linear_combination e * hq

variable (v : AbsoluteValue F ℝ) (L : ℂ) (hd : LocalClasses d) (he : LocalClasses e)

include hd he in
theorem factor_eq_of_regular_sameTrace (hz : z.val.val.im ≠ 0) (hw : w.val.val.im ≠ 0)
    (ht : torusTrace z = torusTrace w) (δ : SL(2, F)) : factor v L z δ = factor v L w δ := by
  change (embed d z).val.trace = (embed e w).val.trace at ht
  by_cases hm : δ.val.trace = (embed d z).val.trace
  · rw [factor_eq_entry v L hd ⟨hz,hm⟩, factor_eq_entry v L he ⟨hw,hm.trans ht⟩,
      normWeight_eq_of_isSquare (isSquare_of_regular_sameTrace hz (w := w) ht)]
  · simp [factor, Matches, ← ht, hm]

omit [CharZero F] in
include hd he in
theorem reindex_orbitRep_of_sameTrace (hz : z.val.val.im ≠ 0) (hw : w.val.val.im ≠ 0)
    {u u' : Fˣ} (hu : u ∉ normSubgroup d) (hu' : u' ∉ normSubgroup e)
    (ht : torusTrace z = torusTrace w) :
    ∃ p : Equiv.Perm Bool, ∀ i, IsConj (orbitRep z u i) (orbitRep w u' (p i)) := by
  have hex (i : Bool) : ∃ j, IsConj (orbitRep z u i) (orbitRep w u' j) := by
    let c : matrixClasses w := Quotient.mk _ ⟨orbitRep z u i, (orbitRep_trace z u i).trans ht⟩
    obtain ⟨j, hj⟩ := (orbitClass_bijective he hw hu').2 c
    exact ⟨j, Quotient.exact hj.symm⟩
  choose p hp using hex
  have hinj : Function.Injective p := by
    intro i j hij
    apply (orbitClass_bijective hd hz hu).1
    have h := hp i
    rw [hij] at h
    exact Quotient.sound (h.trans (hp j).symm)
  exact ⟨Equiv.ofBijective p (Finite.injective_iff_bijective.mp hinj), hp⟩

end Langlands.Endoscopy.EllipticSL2
