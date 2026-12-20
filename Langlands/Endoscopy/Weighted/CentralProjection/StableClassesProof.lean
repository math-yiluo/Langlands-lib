import Langlands.Endoscopy.Weighted.CentralProjection.StableClasses

/-! # Rational representatives, centralizers and descent along the geometric injection -/

namespace Langlands.Endoscopy.Weighted.CentralProjection

open MulAction StableOrbit TwistedConjugacy

universe u v w i j k l m n t

namespace StableModel

variable {Γ G A H B : Type*} [Group Γ] [Group G] [MulAction G A] {M : Subgroup G}
  [Group H] [MulAction H B] {N : Subgroup H} (C : StableModel Γ M A)

private lemma point_eq (c : C.Classes) :
    (C.extend (C.point c)).val = (C.points.repr c).val • C.x.val := by
  unfold point LieClassPoints.point
  rw [Equiv.apply_symm_apply]

private lemma representatives : ClassRepresentatives M C.locus C.point := by
  constructor
  · intro a
    constructor
    · intro ha
      let b : RationalPoint C.L C.x := ⟨(C.extend a).val, ha, (C.extend a).property⟩
      let c : C.Classes := Quotient.mk _ b
      have he : (C.points.repr c).val • C.x.val ∈ orbit (fixedGroup Γ C.L) b.val :=
        Quotient.exact (C.points.class_repr c)
      obtain ⟨r, hr⟩ := he
      refine ⟨c, (C.rational r).val, (C.rational r).property, ?_⟩
      apply inv_smul_eq_iff.mpr
      apply C.extend.injective
      apply Subtype.ext
      rw [C.point_eq, C.act]
      exact hr.symm
    · rintro ⟨c, g, hg, rfl⟩
      obtain ⟨r, hr⟩ := C.rational.surjective ⟨g⁻¹, M.inv_mem hg⟩
      have he : (C.rational r).val = g⁻¹ := congrArg Subtype.val hr
      change (C.extend (g⁻¹ • C.point c)).val ∈ orbit C.L C.x.val
      rw [← he, C.act, C.point_eq]
      exact ⟨_, mul_smul r.val (C.points.repr c).val C.x.val⟩
  · intro c d g hg he
    obtain ⟨r, hr⟩ := C.rational.surjective ⟨g, hg⟩
    have heq : (C.rational r).val • C.point c = C.point d := by rw [hr]; exact he
    have h := C.act r (C.point c)
    rw [heq, C.point_eq, C.point_eq] at h
    have hc : rationalClass C.L C.x (C.points.repr d) =
        rationalClass C.L C.x (C.points.repr c) :=
      Quotient.sound (show (C.points.repr d).val • C.x.val ∈
        orbit (fixedGroup Γ C.L) ((C.points.repr c).val • C.x.val) from ⟨r, h.symm⟩)
    rwa [C.points.class_repr, C.points.class_repr, eq_comm] at hc

private lemma stabilizers (D : C.Regular) (c : C.Classes) : stabilizer G (C.point c) ≤ M := by
  let := D.groupD
  let := D.actionD
  intro g hg
  have he := D.actAmbient g (C.point c)
  rw [mem_stabilizer_iff.mp hg, C.point_eq, ← D.actLevi] at he
  let b := D.levi (C.points.repr c).val
  have h : b⁻¹ * D.ambient g * b ∈ stabilizer D.D C.x.val := by
    rw [mem_stabilizer_iff, mul_smul, mul_smul, he, inv_smul_smul]
  apply D.mem
  have hb : b ∈ D.levi.range := ⟨_, rfl⟩
  have hm := D.levi.range.mul_mem (D.levi.range.mul_mem hb (D.centralizer h))
    (D.levi.range.inv_mem hb)
  simpa [← mul_assoc] using hm

private lemma rational_projection (E : StableModel Γ N B) (f : B → A) (P : C.Projection E f) :
    Function.Injective f ∧ f '' E.locus = C.locus := by
  constructor
  · intro a b h
    apply E.extend.injective
    apply Subtype.ext
    apply P.inj
    rw [P.rational, P.rational, h]
  · ext a
    constructor
    · rintro ⟨b, ⟨r, hr⟩, rfl⟩
      change r • E.x.val = (E.extend b).val at hr
      refine ⟨P.hom r, ?_⟩
      change P.hom r • C.x.val = (C.extend (f b)).val
      rw [← P.base, ← P.equivariant, hr, P.rational]
    · rintro ⟨l, hl⟩
      change l • C.x.val = (C.extend a).val at hl
      obtain ⟨z, r, hz, rfl⟩ := P.factor l
      have he : P.geom (r • E.x.val) = (C.extend a).val := by
        rw [P.equivariant, P.base]
        rwa [mul_smul, hz] at hl
      have hf : r • E.x.val ∈ fixedPoints Γ E.X := by
        intro σ
        apply P.inj
        rw [P.descends, he, (C.extend a).property σ]
      let y : fixedPoints Γ E.X := ⟨_, hf⟩
      refine ⟨E.extend.symm y, ?_, ?_⟩
      · change (E.extend (E.extend.symm y)).val ∈ orbit E.L E.x.val
        rw [Equiv.apply_symm_apply]
        exact ⟨r, rfl⟩
      · apply C.extend.injective
        apply Subtype.ext
        rw [← P.rational, Equiv.apply_symm_apply]
        exact he

end StableModel

theorem stableClasses : StableClassesStatement.{u,v,w,i,j,k,l,m,n,t} := by
  intro Γ _ G _ A _ M C
  exact ⟨C.representatives, C.stabilizers, fun E f => C.rational_projection E f⟩

end Langlands.Endoscopy.Weighted.CentralProjection
