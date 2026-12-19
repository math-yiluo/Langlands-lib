import Langlands.Endoscopy.Weighted.CentralProjection.ParameterTower

/-! # Bijection on parameters and transport of the proper terms -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.CentralProjection

universe u v w

namespace CorootSystem

variable {I T U : Type*} [CommGroup T] [CommGroup U] {M : Set I}
  (A : CorootSystem I T) (B : CorootSystem I U) (R : Node M)

private lemma child_of_mk (q : (A.parameters R).Lift) (z : T)
    (h : QuotientGroup.mk z = q.val) :
    (A.child R q).val = {i | i ∈ R.val ∧ A.eval i z = 1} := by
  have hz : (A.rep R q).val⁻¹ * z ∈ A.center R.val :=
    QuotientGroup.eq.mp ((A.rep_class R q).trans h.symm)
  ext i
  change (i ∈ R.val ∧ A.eval i (A.rep R q).val = 1) ↔ (i ∈ R.val ∧ A.eval i z = 1)
  refine and_congr_right fun hi => ?_
  have he := hz.2 i hi
  rw [map_mul, map_inv, inv_mul_eq_one] at he
  rw [he]

private lemma finite_parameters [Finite I] : Finite (A.lifts R).inducedElliptic := by
  let p := QuotientGroup.mk' (A.center R.val)
  let J := {S : Set I // (A.center R.val).relIndex (A.center S) ≠ 0}
  let X (S : J) : Set (T ⧸ A.center R.val) := ↑((A.center S.val).map p)
  have hx (S : J) : (X S).Finite := by
    have h : Nat.card ((A.center S.val).map p) ≠ 0 := by
      rw [← Subgroup.relIndex_ker, show p.ker = A.center R.val from QuotientGroup.ker_mk' _]
      exact S.property
    exact Nat.finite_of_card_ne_zero h
  have hfin := Set.finite_iUnion hx
  have hm (q : (A.lifts R).inducedElliptic) : q.val.val ∈ ⋃ S, X S := by
    refine Set.mem_iUnion.mpr ⟨⟨(A.child R q.val).val, q.property⟩, ?_⟩
    exact ⟨(A.rep R q.val).val,
      ⟨(A.rep R q.val).property.1, fun i hi => hi.2⟩, A.rep_class R q.val⟩
  let := hfin.to_subtype
  exact Finite.of_injective (fun q => (⟨q.val.val, hm q⟩ : ↥(⋃ S, X S)))
    (fun _ _ h => Subtype.ext (Subtype.ext (congrArg (fun y : ↥(⋃ S, X S) => y.val) h)))

variable (f : T →* U) (hf : A.fixed.map f = B.fixed)
  (he : ∀ i x, B.eval i (f x) = A.eval i x)

include he in
private lemma mem_center_iff (S : Set I) (x : T) (hx : x ∈ A.fixed)
    (hfx : f x ∈ B.fixed) : f x ∈ B.center S ↔ x ∈ A.center S := by
  exact ⟨fun h => ⟨hx, fun i hi => (he i x).symm.trans (h.2 i hi)⟩,
    fun h => ⟨hfx, fun i hi => (he i x).trans (h.2 i hi)⟩⟩

include hf in
private lemma maps_fixed {x : T} (h : x ∈ A.fixed) : f x ∈ B.fixed :=
  hf ▸ (show f x ∈ A.fixed.map f from ⟨x, h, rfl⟩)

include hf he

private lemma map_center (S : Set I) : (A.center S).map f = B.center S := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact (mem_center_iff A B f he S x hx.1 (maps_fixed A B f hf hx.1)).mpr hx
  · intro hy
    have h : y ∈ A.fixed.map f := hf.symm ▸ hy.1
    obtain ⟨x, hx, rfl⟩ := h
    exact ⟨x, (mem_center_iff A B f he S x hx hy.1).mp hy, rfl⟩

private lemma index_eq (S L : Set I) :
    (A.center S).relIndex (A.center L) = (B.center S).relIndex (B.center L) := by
  have h : (A.center S) ⊓ A.center L = (B.center S).comap f ⊓ A.center L := by
    ext x
    exact and_congr_left fun hx =>
      (mem_center_iff A B f he S x hx.1 (maps_fixed A B f hf hx.1)).symm
  rw [← map_center A B f hf he L, ← Subgroup.relIndex_comap,
    ← Subgroup.inf_relIndex_right (A.center S), h, Subgroup.inf_relIndex_right]

private lemma params_equiv :
    ∃ e : (A.parameters R).Lift ≃ (B.parameters R).Lift,
      e (A.parameters R).base = (B.parameters R).base ∧
      ∀ q, (e q).val = QuotientGroup.mk (f (A.rep R q).val) ∧
        A.child R q = B.child R (e q) ∧
        centerIndex (A.lifts R).G ((A.lifts R).induced q) =
          centerIndex (B.lifts R).G ((B.lifts R).induced (e q)) := by
  let F (q : (A.parameters R).Lift) : (B.parameters R).Lift :=
    ⟨QuotientGroup.mk (f (A.rep R q).val),
      ⟨f (A.rep R q).val, by
        change _ ∈ B.center M
        rw [← map_center A B f hf he M]
        exact ⟨_, (A.rep R q).property, rfl⟩⟩, by rw [show (B.parameters R).s = 1 from rfl, one_mul]⟩
  have hF (q : (A.parameters R).Lift) (x : T) (hx : QuotientGroup.mk x = q.val) :
      (F q).val = QuotientGroup.mk (f x) := by
    apply QuotientGroup.eq.mpr
    rw [← map_inv, ← map_mul]
    change _ ∈ B.center R.val
    rw [← map_center A B f hf he R.val]
    exact ⟨_, QuotientGroup.eq.mp ((A.rep_class R q).trans hx.symm), rfl⟩
  have hinj : Function.Injective F := by
    intro q q' h
    have hh : (f (A.rep R q).val)⁻¹ * f (A.rep R q').val ∈ B.center R.val :=
      QuotientGroup.eq.mp (congrArg Subtype.val h)
    rw [← map_inv, ← map_mul] at hh
    have hx := A.fixed.mul_mem (A.fixed.inv_mem (A.rep R q).property.1) (A.rep R q').property.1
    apply Subtype.ext
    rw [← A.rep_class R q, ← A.rep_class R q']
    exact QuotientGroup.eq.mpr ((mem_center_iff A B f he _ _ hx (maps_fixed A B f hf hx)).mp hh)
  have hsurj : Function.Surjective F := by
    intro q
    have h : (B.rep R q).val ∈ (A.center M).map f := by
      rw [map_center A B f hf he M]
      exact (B.rep R q).property
    obtain ⟨x, hx, heq⟩ := h
    let q' : (A.parameters R).Lift := ⟨QuotientGroup.mk x, ⟨x, hx⟩,
      by rw [show (A.parameters R).s = 1 from rfl, one_mul]⟩
    exact ⟨q', Subtype.ext ((hF q' x rfl).trans (heq ▸ B.rep_class R q))⟩
  refine ⟨Equiv.ofBijective F ⟨hinj, hsurj⟩, ?_, fun q => ⟨rfl, ?_⟩⟩
  · exact Subtype.ext ((hF _ 1 rfl).trans (congrArg QuotientGroup.mk (map_one f)))
  · have hc : A.child R q = B.child R (F q) := by
      apply Subtype.ext
      rw [child_of_mk B R _ (f (A.rep R q).val) rfl]
      simp only [he]
      rfl
    refine ⟨hc, ?_⟩
    change (A.center R.val).relIndex (A.center (A.child R q).val) =
      (B.center R.val).relIndex (B.center (B.child R (F q)).val)
    rw [hc, index_eq A B f hf he]

end CorootSystem

theorem parameterTower : ParameterTowerStatement.{u,v,w} := by
  constructor
  · intro I T _ _ A M
    refine ⟨fun R => A.finite_parameters R, fun R => ⟨?_, A.child_of_mk R⟩⟩
    apply Subtype.ext
    rw [A.child_of_mk R _ 1 rfl]
    simp
  · intro I T U _ _ _ A B f hf he M
    refine ⟨fun R => A.params_equiv B R f hf he, ?_⟩
    intro hA hB R S hRS
    subst S
    obtain ⟨e, hb, h⟩ := A.params_equiv B R f hf he
    let d : (A.lifts R).inducedElliptic ≃ (B.lifts R).inducedElliptic :=
      e.subtypeEquiv fun q => not_congr (congrArg (· = 0) (h q).2.2).to_iff
    let g : A.Proper R ≃ B.Proper R :=
      d.subtypeEquiv fun q => by
        change q.val ≠ (A.parameters R).base ↔ e q.val ≠ (B.parameters R).base
        rw [← hb]
        exact e.injective.ne_iff.symm
    exact ⟨g, fun s => ⟨(h s.val.val).2.1, (h s.val.val).2.2, rfl⟩⟩

end Langlands.Endoscopy.Weighted.CentralProjection
