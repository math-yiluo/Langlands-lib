import Langlands.Endoscopy.Weighted.RestrictedFrobenius

/-! # Fixed integral level on restricted products -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.LangSubgroup
open Filter
universe u v w
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

section Local
variable {G : Type v} [Group G] (S : LangSubgroup G)

/-- The unique left multiplier taking the Frobenius of a representative to
that representative. -/
def defect (x : G ⧸ S.fixed) : G := x.out / S.frob x.out

theorem defect_mk (g : G) : S.defect (QuotientGroup.mk g) = g / S.frob g := by
  obtain ⟨k, hk⟩ := QuotientGroup.mk_out_eq_mul (s := S.fixed) g
  rw [defect, hk, map_mul, k.property.2, mul_div_mul_right_eq_div]

theorem defect_smul (g : G) (x : G ⧸ S.fixed) :
    S.defect (g • x) = g * S.defect x * (S.frob g)⁻¹ := by
  induction x using QuotientGroup.induction_on with
  | _ h =>
    change S.defect (QuotientGroup.mk (g * h)) = _
    rw [defect_mk, defect_mk, map_mul, div_eq_mul_inv, mul_inv_rev, div_eq_mul_inv]
    simp only [mul_assoc]

theorem integral_out_mk (g : G) :
    (QuotientGroup.mk g : G ⧸ S.fixed).out ∈ S.integral ↔ g ∈ S.integral := by
  obtain ⟨k, hk⟩ := QuotientGroup.mk_out_eq_mul (s := S.fixed) g
  rw [hk, S.integral.mul_mem_cancel_right (S.fixed_le k.property)]

variable {J : Type u} [CommGroup J] (A : FrobeniusCentralizer J)
  (e : J →* G) (he : Function.Injective e) (hf : ∀ t, S.frob (e t) = e (A.frob t))

theorem fix_iff_defect (a : J) (x : G ⧸ S.fixed) :
    (S.cosets A e he hf).Fix a x ↔ e a = S.defect x :=
  eq_div_iff_mul_eq'.symm

theorem matches_iff_defect (j : J) (x : G ⧸ S.fixed) :
    (S.cosets A e he hf).Matches j x ↔
      ∃ a, e a = S.defect x ∧ a / j ∈ A.principal ⊔ A.boundary.range := by
  simp only [FrobeniusCentralizer.Cosets.Matches, S.fix_iff_defect]
end Local

section Product
variable {V : Type w} {G : V → Type v} [∀ i, Group (G i)] (S : ∀ i, LangSubgroup (G i))

/-- Project an adelic coset to the corresponding coset at one place. -/
def localize (x : Adeles S ⧸ (restricted S).fixed) (i : V) : G i ⧸ (S i).fixed :=
  QuotientGroup.mk (x.out i)

theorem localize_mk (g : Adeles S) (i : V) :
    localize S (QuotientGroup.mk g) i = QuotientGroup.mk (g i) := by
  obtain ⟨k, hk⟩ := QuotientGroup.mk_out_eq_mul (s := (restricted S).fixed) g
  rw [localize, hk, RestrictedProduct.mul_apply]
  exact QuotientGroup.mk_mul_of_mem _ ((mem_restricted_fixed S k.val).mp k.property i)

theorem localize_smul (g : Adeles S) (x : Adeles S ⧸ (restricted S).fixed) (i : V) :
    localize S (g • x) i = g i • localize S x i := by
  induction x using QuotientGroup.induction_on with
  | _ h =>
    change localize S (QuotientGroup.mk (g * h)) i = _
    rw [localize_mk, localize_mk]
    rfl

theorem restricted_defect (x : Adeles S ⧸ (restricted S).fixed) (i : V) :
    (restricted S).defect x i = (S i).defect (localize S x i) := by
  rw [localize, defect_mk]
  rfl

theorem localize_ext {x y : Adeles S ⧸ (restricted S).fixed}
    (h : ∀ i, localize S x i = localize S y i) : x = y := by
  rw [← QuotientGroup.out_eq' x, ← QuotientGroup.out_eq' y, QuotientGroup.eq,
      mem_restricted_fixed]
  exact fun i => QuotientGroup.eq.mp (h i)

theorem localize_integral (x : Adeles S ⧸ (restricted S).fixed) :
    ∀ᶠ i in cofinite, (localize S x i).out ∈ (S i).integral :=
  x.out.property.mono fun i hi => ((S i).integral_out_mk _).mpr hi

/-- Glue a tuple of local cosets integral away from a finite set. -/
def glue (x : ∀ i, G i ⧸ (S i).fixed) (h : ∀ᶠ i in cofinite, (x i).out ∈ (S i).integral) :
    Adeles S ⧸ (restricted S).fixed :=
  QuotientGroup.mk (RestrictedProduct.mk (fun i => (x i).out) h : Adeles S)

theorem localize_glue (x : ∀ i, G i ⧸ (S i).fixed)
    (h : ∀ᶠ i in cofinite, (x i).out ∈ (S i).integral) (i : V) :
    localize S (glue S x h) i = x i := by
  rw [glue, localize_mk]
  exact QuotientGroup.out_eq' _

/-- The quotient at fixed integral level is the space of local coset tuples
admitting integral representatives almost everywhere. -/
def cosetEquiv : (Adeles S ⧸ (restricted S).fixed) ≃
    {x : ∀ i, G i ⧸ (S i).fixed // ∀ᶠ i in cofinite, (x i).out ∈ (S i).integral} where
  toFun x := ⟨localize S x, localize_integral S x⟩
  invFun x := glue S x.val x.property
  left_inv _ := localize_ext S (localize_glue S _ _)
  right_inv _ := Subtype.ext (funext (localize_glue S _ _))
end Product
end Langlands.Endoscopy.Weighted.LangSubgroup
