import Langlands.Endoscopy.Weighted.EllipticParameters

/-! # The common elliptic parameters and equality of descent Jacobians -/

namespace Langlands.Endoscopy.Weighted

open scoped RealInnerProductSpace

universe u v w l k

variable {T : Type u} {B : Type v} [CommGroup T] [CommGroup B]

namespace LiftProjection

variable {C : LiftCoset T} {D : LiftCoset B} (f : LiftProjection C D)

private theorem project_surjective
    (hp : D.fixedM = D.fixedG ⊔ C.fixedM.map f.τ) : Function.Surjective f.project := by
  intro p
  obtain ⟨b, hb⟩ := p.property
  have hm := Subgroup.mem_sup.mp (hp.le b.property)
  obtain ⟨g, hg, _, ⟨z, hz, rfl⟩, he⟩ := hm
  refine ⟨⟨QuotientGroup.mk (C.s * z), ⟨z, hz⟩, rfl⟩, Subtype.ext ?_⟩
  simp only [project, ← hb, ← he, ← QuotientGroup.mk_mul, inv_mul_cancel_left,
    QuotientGroup.map_mk]
  rw [QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_mul _ g,
    (QuotientGroup.eq_one_iff g).mpr hg, one_mul]

/-- The shift of base point cancels when testing two lifts for equal projection. -/
private theorem project_translate_iff {x y : C.Lift} {z : T}
    (hz : x.val * QuotientGroup.mk z = y.val) :
    f.project y = f.project x ↔ f.τ z ∈ D.fixedG := by
  have hv : f.project y = f.project x ↔ (f.project y).val = (f.project x).val :=
    ⟨congrArg Subtype.val, Subtype.ext⟩
  rw [hv]
  simp only [project, ← hz, ← mul_assoc, map_mul, QuotientGroup.map_mk, mul_eq_left,
    QuotientGroup.eq_one_iff]

private theorem card_fiber (x : C.Lift) :
    Nat.card {y : C.Lift // f.project y = f.project x} = f.fiberIndex := by
  let H := D.fixedG.comap f.τ ⊓ C.fixedM
  let K := H.map (QuotientGroup.mk' C.fixedG)
  obtain ⟨a, ha⟩ := x.property
  let shift : {y : C.Lift // f.project y = f.project x} → K := fun y =>
    ⟨x.val⁻¹ * y.val.val, by
      obtain ⟨b, hb⟩ := y.val.property
      have hz : x.val * QuotientGroup.mk (a.val⁻¹ * b.val) = y.val.val := by
        rw [← ha, ← hb, ← QuotientGroup.mk_mul, mul_assoc, mul_inv_cancel_left]
      exact ⟨a.val⁻¹ * b.val, ⟨(f.project_translate_iff hz).mp y.property,
        C.fixedM.mul_mem (C.fixedM.inv_mem a.property) b.property⟩,
        eq_inv_mul_iff_mul_eq.mpr hz⟩⟩
  have hi : Function.Injective shift := by
    intro y y' hy
    apply Subtype.ext
    apply Subtype.ext
    exact mul_left_cancel (congrArg Subtype.val hy : x.val⁻¹ * y.val.val = x.val⁻¹ * y'.val.val)
  have hs : Function.Surjective shift := by
    rintro ⟨_, z, hz, rfl⟩
    let y : C.Lift := ⟨QuotientGroup.mk (C.s * (a.val * z)),
      ⟨a.val * z, C.fixedM.mul_mem a.property hz.2⟩, rfl⟩
    have he : x.val * QuotientGroup.mk z = y.val := by
      rw [← ha, ← QuotientGroup.mk_mul, mul_assoc]
    exact ⟨⟨y, (f.project_translate_iff he).mpr hz.1⟩,
      Subtype.ext (inv_mul_eq_iff_eq_mul.mpr he.symm)⟩
  have hc := Subgroup.relIndex_ker H (QuotientGroup.mk' C.fixedG)
  rw [QuotientGroup.ker_mk'] at hc
  exact (Nat.card_congr (Equiv.ofBijective shift ⟨hi, hs⟩)).trans hc.symm

end LiftProjection

namespace EllipticDiagram

variable {E : Type w} {Λ : Type l} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

private theorem descent_iff_splits {R Z M L : Submodule ℝ E} (hm : Z ≤ M) (hl : Z ≤ L) :
    GMFamily.dDescent M Z R L ≠ 0 ↔ Splits R Z M L :=
  GMFamily.measureFactor_ne_zero_iff (inf_le_inf_left R (Submodule.orthogonal_le hm))
    (inf_le_inf_left R (Submodule.orthogonal_le hl))

/-- Take complements inside `R` on both sides of the direct sum test. -/
private theorem sum_and_intersection {R Z M L : Submodule ℝ E}
    (hm : M ≤ R) (hl : L ≤ R) (hz : Z ≤ R) (hs : Splits R Z M L) :
    M ⊔ L = R ∧ M ⊓ L = Z := by
  have double {K : Submodule ℝ E} (hk : K ≤ R) : R ⊓ (R ⊓ Kᗮ)ᗮ = K := by
    rw [inf_comm R, inf_comm R, Submodule.orthogonal_inf_orthogonal_inf_of_le hk]
  constructor
  · have hzero : R ⊓ (M ⊔ L)ᗮ = ⊥ := by
      rw [← Submodule.inf_orthogonal, inf_inf_distrib_left, disjoint_iff.mp hs.1]
    rw [← double (sup_le hm hl), hzero, Submodule.bot_orthogonal_eq_top, inf_top_eq]
  · calc
      M ⊓ L = (R ⊓ (R ⊓ Mᗮ)ᗮ) ⊓ (R ⊓ (R ⊓ Lᗮ)ᗮ) := by rw [double hm, double hl]
      _ = Z := by rw [← inf_inf_distrib_left, Submodule.inf_orthogonal, hs.2, double hz]

variable {D : EllipticDiagram.{u,v,w,l,k} T B E Λ} (h : D.Compatible)

namespace Compatible

include h

private theorem barred_splits (L : Λ) : D.dI L ≠ 0 ↔ Splits D.aR D.aG D.aM (D.aL L) :=
  descent_iff_splits ((h.base_le D.twisted.toLiftCoset.base).trans (h.gs_le _)) (h.base_le_l L)

private theorem complementary (L : Λ) (hd : D.dI L ≠ 0) :
    D.aM ⊔ D.aL L = D.aR ∧ D.aM ⊓ D.aL L = D.aG :=
  sum_and_intersection h.m_le (h.l_le L) ((h.base_le_l L).trans (h.l_le L))
    ((h.barred_splits L).mp hd)

private theorem jacobian {q : D.twisted.toLiftCoset.Lift} {L : Λ}
    (hq : centerIndex D.twisted.G (D.twisted.induced q) ≠ 0)
    (hp : centerIndex (D.barred L).G ((D.barred L).induced ((D.proj L).project q)) ≠ 0) :
    D.dI L = D.dJ q (D.forward q L) := by
  rw [dI, dJ, (h.twisted_elliptic q).mp hq, (h.barred_elliptic q L).mp hp]

omit [FiniteDimensional ℝ E] in
private theorem backward_space (q : D.twisted.toLiftCoset.Lift) (A : D.Epsilon q) :
    D.aL (D.backward q A) = D.aε q A := by
  refine le_antisymm ?_ (h.backward_le q A)
  simpa only [h.section_eq] using h.forward_le q (D.backward q A)

private theorem bijective_eJ : Function.Bijective D.eJ := by
  let inverse : D.J → D.Common := fun ⟨q, A⟩ => by
    let L := D.backward q.val A.val
    have hs : D.forward q.val L = A.val := h.section_eq _ _
    have hp := (h.barred_elliptic q.val L).mpr (by rw [hs]; exact h.backward_space _ _)
    refine ⟨(q.val, L), q.property, hp, ?_, ?_⟩
    · rw [h.jacobian q.property hp, hs]
      exact A.property
    · rw [hs]
      exact A.property
  refine Function.bijective_iff_has_inverse.mpr ⟨inverse, ?_, ?_⟩
  · rintro ⟨⟨q, L⟩, _, hp, _⟩
    apply Subtype.ext
    exact Prod.ext rfl (h.determines ((h.backward_space q (D.forward q L)).trans
      ((h.barred_elliptic q L).mp hp).symm))
  · rintro ⟨q, A⟩
    exact Sigma.ext rfl (heq_of_eq (Subtype.ext (h.section_eq q.val A.val)))

/-- Every lift over a contributing barred parameter satisfies the other two tests. -/
private theorem from_barred {L : Λ} {q : D.twisted.toLiftCoset.Lift} (hd : D.dI L ≠ 0)
    (hp : centerIndex (D.barred L).G ((D.barred L).induced ((D.proj L).project q)) ≠ 0) :
    centerIndex D.twisted.G (D.twisted.induced q) ≠ 0 ∧ D.dJ q (D.forward q L) ≠ 0 := by
  have hq := (h.twisted_elliptic q).mpr (by
    refine le_antisymm (h.base_le q) ?_
    rw [← (h.complementary L hd).2]
    exact le_inf (h.gs_le q) ((h.gs_le_eps q _).trans ((h.barred_elliptic q L).mp hp).ge))
  exact ⟨hq, (h.jacobian hq hp) ▸ hd⟩

private theorem barred_fiber (hc : D.CenterProduct) (i : D.I) :
    (∃ x, D.eI x = i) ∧ Nat.card {x : D.Common // D.eI x = i} = (D.proj i.1).fiberIndex := by
  rcases i with ⟨L, ⟨⟨p, hp⟩, hd⟩⟩
  let i : D.I := ⟨L, ⟨⟨p, hp⟩, hd⟩⟩
  have hs := h.complementary L hd
  obtain ⟨x, hx⟩ := (D.proj L).project_surjective (hc L hs.1 hs.2) p
  let lift : {q : D.twisted.toLiftCoset.Lift // (D.proj L).project q = p} →
      {y : D.Common // D.eI y = i} := fun q => by
    have hq : centerIndex (D.barred L).G ((D.barred L).induced ((D.proj L).project q.val)) ≠ 0 :=
      q.property.symm ▸ hp
    have tests := h.from_barred hd hq
    exact ⟨⟨(q.val, L), tests.1, hq, hd, tests.2⟩,
      Sigma.ext rfl (heq_of_eq (Subtype.ext (Subtype.ext q.property)))⟩
  have hinj : Function.Injective lift := by
    intro q q' he
    exact Subtype.ext (congrArg (fun y => y.val.val.1) he)
  have hsur : Function.Surjective lift := by
    rintro ⟨⟨⟨q, A⟩, hq⟩, he⟩
    have hL : A = L := congrArg Sigma.fst he
    subst A
    have heq : (D.proj L).project q = p :=
      congrArg (fun a => a.val.val) (eq_of_heq (Sigma.mk.inj he).2)
    exact ⟨⟨q, heq⟩, rfl⟩
  refine ⟨⟨(lift ⟨x, hx⟩).val, (lift ⟨x, hx⟩).property⟩, ?_⟩
  refine (Nat.card_congr (Equiv.ofBijective lift ⟨hinj, hsur⟩).symm).trans ?_
  change _ = (D.proj L).fiberIndex
  rw [← hx]
  exact (D.proj L).card_fiber x

end Compatible
end EllipticDiagram

/-- The common change of elliptic parameters, including the fibre index and both
relative splittings, in the given compatible diagram. -/
theorem ellipticParameters (T : Type u) (B : Type v) (E : Type w) (Λ : Type l)
    [CommGroup T] [CommGroup B] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] : EllipticParametersStatement.{u,v,w,l,k} T B E Λ := by
  intro D h hc
  have hf := h.barred_fiber hc
  refine ⟨h.bijective_eJ, fun i => (hf i).1, fun i => (hf i).2, ?_, h.barred_splits,
    fun q L => EllipticDiagram.descent_iff_splits (h.gs_le q) (h.gs_le_eps q L),
    h.complementary, fun x => h.jacobian x.property.1 x.property.2.1⟩
  intro hfin i
  have : Finite D.Common := Finite.of_injective D.eJ h.bijective_eJ.1
  obtain ⟨x, hx⟩ := (hf i).1
  have : Nonempty {y : D.Common // D.eI y = i} := ⟨⟨x, hx⟩⟩
  rw [← (hf i).2]
  exact Nat.card_pos.ne'

end Langlands.Endoscopy.Weighted
