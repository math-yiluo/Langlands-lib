import Langlands.Endoscopy.Weighted.CentralizerClassMass
import Langlands.Endoscopy.Weighted.TwistedCellCounts

/-! # Rational centralizer action over a finite set of indices -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.CentralizerQuotient
open _root_.CategoryTheory GroupoidCardinality
open scoped Classical
universe u t
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

variable {T : Type u} [CommGroup T] (C : CentralizerQuotient T)
    (I : Type t) (X : Type u) [MulAction T X]

/-- Each index has one orbit of the degree-zero centralizer per kernel element.
The stabilizer is independent of the kernel element. -/
structure OrbitTable where
  base : I → C.kernel → X
  covers : ∀ x : X, ∃ i z, ∃ a : T, a • base i z = x
  separate : ∀ i j z w (a b : T), a • base i z = b • base j w → i = j ∧ z = w
  level : I → Subgroup T
  fixes : ∀ i z (a : T), a • base i z = base i z ↔ a ∈ level i
  le : ∀ i, level i ≤ C.compact
  index : ∀ i, (level i).relIndex C.compact ≠ 0

namespace OrbitTable
variable {C I X} (P : C.OrbitTable I X)

/-- The multiplicity and the class of the translating element. -/
abbrev Classes (i : I) := C.kernel × (T ⧸ (C.rational ⊔ P.level i))

instance (i : I) : Finite (P.Classes i) := by
  have := (C.refined_finite (P.le i) (P.index i)).1
  unfold Classes
  infer_instance

def representative (i : I) (j : P.Classes i) : ActionCategory C.rational X :=
  ActionCategory.objEquiv _ _ (j.2.out • P.base i j.1)

private theorem same_class (i : I) (z : C.kernel) (a b : T) :
    (∃ r : C.rational, r.val • a • P.base i z = b • P.base i z) ↔
      (a : T ⧸ (C.rational ⊔ P.level i)) = b := by
  rw [QuotientGroup.eq, Subgroup.mem_sup']
  constructor
  · rintro ⟨r, hr⟩
    have h : (r.val * a)⁻¹ * b ∈ P.level i := by
      rw [← P.fixes i z, mul_smul, ← hr, ← mul_smul r.val a, inv_smul_smul]
    exact ⟨r, ⟨_, h⟩, by
      change r.val * ((r.val * a)⁻¹ * b) = a⁻¹ * b
      rw [mul_comm r.val a, mul_inv_rev, mul_assoc, mul_inv_cancel_left]⟩
  · rintro ⟨r, l, hl⟩
    have hb : b = a * (r.val * l.val) := by rw [hl, mul_inv_cancel_left]
    refine ⟨r, ?_⟩
    rw [hb, mul_smul, mul_smul, (P.fixes i z _).mpr l.property, smul_comm]

theorem complete : Function.Bijective fun p : Σ i, P.Classes i =>
    toSkeleton (P.representative p.1 p.2) := by
  constructor
  · rintro ⟨i, z, a⟩ ⟨j, w, b⟩ e
    have f := (Skeleton.isoOfEq e).hom
    let r : C.rational := f.hom
    have h : r.val • a.out • P.base i z = b.out • P.base j w := f.map_val
    obtain ⟨rfl, rfl⟩ := P.separate i j z w (r.val * a.out) b.out (by rw [mul_smul]; exact h)
    have hab := (P.same_class i z a.out b.out).mp ⟨r, h⟩
    rw [QuotientGroup.out_eq', QuotientGroup.out_eq'] at hab
    rw [hab]
  · intro s
    let y := (fromSkeleton (ActionCategory C.rational X)).obj s
    obtain ⟨i, z, a, ha⟩ := P.covers y.back
    let q : T ⧸ (C.rational ⊔ P.level i) := QuotientGroup.mk a
    obtain ⟨r, hr⟩ := (P.same_class i z q.out a).mpr (QuotientGroup.out_eq' q)
    let f : P.representative i (z,q) ⟶ y := Functor.Elements.homMk r (hr.trans ha)
    exact ⟨⟨i,z,q⟩, toSkeleton_eq_iff.mpr ⟨asIso f⟩⟩

private def endEquiv (i : I) (z : C.kernel) (a : T) :
    let y := ActionCategory.objEquiv C.rational X (a • P.base i z)
    (y ⟶ y) ≃ ↥(C.rational ⊓ P.level i) := by
  intro y
  have h (r : C.rational) : r • y.back = y.back ↔ r.val ∈ P.level i := by
    change r.val • a • P.base i z = a • P.base i z ↔ _
    rw [smul_comm, (MulAction.injective a).eq_iff, P.fixes]
  let e := (ActionCategory.stabilizerIsoEnd C.rational y.back).toEquiv.trans End.homEquiv
  exact e.symm.trans
    { toFun := fun r => ⟨r.val.val, r.val.property, (h r.val).mp r.property⟩
      invFun := fun r => ⟨⟨r.val, r.property.1⟩, (h _).mpr r.property.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

variable [Finite I]

include P in
theorem finite : IsFinite (ActionCategory C.rational X) where
  groupoid := inferInstance
  classes := Finite.of_surjective _ P.complete.2
  automorphisms y := by
    obtain ⟨i,z,a,ha⟩ := P.covers y.back
    have := (C.refined_finite (P.le i) (P.index i)).2
    have e : ActionCategory.objEquiv C.rational X (a • P.base i z) = y := by
      rw [ha]; exact (ActionCategory.objEquiv C.rational X).apply_symm_apply y
    rw [← e]
    exact Finite.of_equiv _ (P.endEquiv i z a).symm

/-- Partition the rational action groupoid into its actual isomorphism classes above each index. -/
def fibres : PointFibres I where
  C := ActionCategory C.rational X
  finite := P.finite
  J := P.Classes
  fintype i := Fintype.ofFinite (P.Classes i)
  rep := P.representative
  complete := P.complete

theorem mass (i : I) : P.fibres.mass i = C.factor * (P.level i).relIndex C.compact := by
  let := Fintype.ofFinite (P.Classes i)
  unfold PointFibres.mass
  change (∑ j : P.Classes i, (1 : ℂ) / Nat.card (P.representative i j ⟶ P.representative i j)) = _
  have hc (j : P.Classes i) : Nat.card (P.representative i j ⟶ P.representative i j) =
      Nat.card ↥(C.rational ⊓ P.level i) := Nat.card_congr (P.endEquiv i j.1 j.2.out)
  simp only [hc, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [← Nat.card_eq_fintype_card, Nat.card_prod, Nat.cast_mul, ← mul_div_assoc, mul_one]
  exact C.refined_factor (P.le i) (P.index i)

end OrbitTable
end Langlands.Endoscopy.Weighted.CentralizerQuotient
