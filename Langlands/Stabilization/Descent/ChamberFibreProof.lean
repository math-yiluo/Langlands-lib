import Langlands.Stabilization.Descent.ChamberFibre
import Langlands.Stabilization.Descent.ChamberParametersProof

/-! # Counting Weyl elements with a given normalized target -/

noncomputable section

namespace Langlands.Stabilization.Descent.StableParameters

open Field

variable {k : Type} [Field k] {C : Coordinates k} {p q r : Pair C}
  {w v : C.W} {m n : C.Mu}

theorem Intertwines.related (h : Intertwines w p q) (hw : C.act w p.mu = q.mu) :
    Related p q := by
  refine ⟨w, hw, fun σ => ⟨1, (C.central q.mu).one_mem, ?_⟩⟩
  rw [one_mul, h σ, map_inv, mul_inv_cancel_right]

namespace Chambers

variable {H : Chambers C}

theorem Carries.inv (h : H.Carries w m n) : H.Carries w⁻¹ n m := by
  constructor
  · rw [← h.1, ← Equiv.Perm.mul_apply, ← map_mul, inv_mul_cancel]
    simp
  · rw [← h.2, ← Set.image_comp]
    change (H.weyl w⁻¹ * H.weyl w) '' H.positive m = _
    rw [← map_mul, inv_mul_cancel, map_one]
    exact Set.image_id _

theorem Carries.equal (hv : H.Carries v m n) (hw : H.Carries w m n)
    (h : v * w⁻¹ ∈ C.central n) : v = w :=
  (hv.unique hw.1 h).trans (hw.unique hw.1 (by simp)).symm

theorem aligned_one (H : Chambers C) (p : Pair C) : H.Aligned 1 p p :=
  ⟨H.carries_one _, fun σ => by simp⟩

theorem Aligned.inv (h : H.Aligned w p q) : H.Aligned w⁻¹ q p := by
  refine ⟨h.1.inv, fun σ => ?_⟩
  rw [map_inv, ← mul_right_inj w, mul_inv_cancel_left, ← mul_assoc, h.2 σ,
    mul_inv_cancel_right]

theorem Aligned.mul (hv : H.Aligned v q r) (hw : H.Aligned w p q) :
    H.Aligned (v * w) p r := by
  refine ⟨hv.1.mul hw.1, fun σ => ?_⟩
  rw [mul_assoc, hw.2 σ, ← mul_assoc, hv.2 σ, mul_assoc, map_mul]

theorem Aligned.target (hq : H.Aligned w p q) (hr : H.Aligned w p r) : q = r := by
  have he := hq.1.1.symm.trans hr.1.1
  have ho : q.omega = r.omega := funext fun σ =>
    mul_right_cancel ((hq.2 σ).symm.trans (hr.2 σ))
  cases q
  cases r
  simp only at he ho
  cases he
  cases ho
  rfl

theorem related_aligned (hp : H.Normalized p) (hq : H.Normalized q) (h : Related p q) :
    ∃ v, H.Aligned v p q := by
  obtain ⟨w, hw, h⟩ := h
  let v := H.correct q.mu w
  have hv : H.Carries v p.mu q.mu := H.correct_carries hw
  refine ⟨v, hv, fun σ => ?_⟩
  apply (hv.mul (hp σ)).equal ((hq σ).mul (hv.gal σ))
  obtain ⟨a, ha, he⟩ := h σ
  have hb : v * w⁻¹ ∈ C.central q.mu := H.correct_mem _ _
  have hg := H.equivariant σ _ _ ((C.central q.mu).inv_mem hb)
  have hc := C.conjugate _ (q.omega σ) _ hg
  rw [q.fixes σ] at hc
  have hu := (C.central q.mu).mul_mem
    ((C.central q.mu).mul_mem hb ((C.central q.mu).inv_mem ha)) hc
  rw [he, map_inv, map_inv, map_mul, map_inv] at hu
  rw [he, map_inv]
  convert hu using 1
  group

theorem fix_of_top (H : Chambers C) (p : Pair C) (hc : C.central p.mu = ⊤) :
    H.fix p = {1} := by
  ext w
  exact ⟨fun hw => (show H.Aligned w p p from hw).1.equal (H.carries_one _)
    (by rw [hc]; exact Subgroup.mem_top _),
    fun he => (Set.mem_singleton_iff.mp he).symm ▸ H.aligned_one p⟩

variable (hg : ∀ w : C.W, IsLocallyConstant (fun σ : absoluteGaloisGroup k => C.gal σ w))

def transport (p : Pair C) (w : C.W) : Pair C where
  mu := C.act w p.mu
  omega σ := w * p.omega σ * C.gal σ w⁻¹
  continuous := (p.continuous.comp (w * ·)).mul (hg w⁻¹)
  cocycle σ τ := by
    rw [p.cocycle, map_mul, MulAut.mul_apply, map_mul, map_mul]
    simp only [map_inv]
    group
  fixes σ := by
    rw [C.compatible, ← Equiv.Perm.mul_apply, ← map_mul, map_inv, inv_mul_cancel_right,
      map_mul, Equiv.Perm.mul_apply, p.fixes]

theorem transport_mem (hp : H.Normalized p) (hw : H.Carries w p.mu n) :
    transport hg p w ∈ H.fibre p.classOf ∧ H.Aligned w p (transport hg p w) := by
  have hc : H.Carries w p.mu (transport hg p w).mu := by
    change H.Carries w p.mu (C.act w p.mu)
    rw [hw.1]
    exact hw
  have ht : Intertwines w p (transport hg p w) := fun σ => by
    change _ = w * p.omega σ * C.gal σ w⁻¹ * C.gal σ w
    rw [map_inv, inv_mul_cancel_right]
  refine ⟨⟨fun σ => ?_, (Quot.sound (ht.related hc.1)).symm⟩, hc, ht⟩
  change H.Carries (w * p.omega σ * C.gal σ w⁻¹) _ _
  rw [map_inv]
  exact (hc.mul (hp σ)).mul (hc.gal σ).inv

theorem Aligned.correct_right (hv : H.Aligned v p q) (a : C.central p.mu) :
    H.correct q.mu (v * a.val) = v := by
  symm
  apply hv.1.unique
  · rw [map_mul, Equiv.Perm.mul_apply, H.fixed _ _ a.property, hv.1.1]
  · rw [mul_inv_rev, ← mul_assoc]
    exact hv.1.1 ▸ C.conjugate _ _ _ ((C.central p.mu).inv_mem a.property)

theorem Aligned.split_unique (hv : H.Aligned v p q) (hw : H.Aligned w p r)
    (a b : C.central p.mu) (e : v * a.val = w * b.val) :
    q = r ∧ v = w ∧ a = b := by
  have he : q.mu = r.mu := by
    have h := congrArg (fun u => C.act u p.mu) e
    simpa only [map_mul, Equiv.Perm.mul_apply, H.fixed _ _ a.property, H.fixed _ _ b.property,
      hv.1.1, hw.1.1] using h
  have eq : v = w := by
    rw [← hv.correct_right a, e, he, hw.correct_right]
  subst w
  exact ⟨hv.target hw, rfl, Subtype.ext (mul_left_cancel e)⟩

include hg in
theorem aligned_split (hp : H.Normalized p) (w : C.W) :
    ∃ (q : H.fibre p.classOf) (v : C.W) (a : C.central p.mu),
      H.Aligned v p q.val ∧ v * a.val = w := by
  let v := H.correct (C.act w p.mu) w
  have hc : H.Carries v p.mu (C.act w p.mu) := H.correct_carries rfl
  have hv := transport_mem hg hp hc
  have ha : v⁻¹ * w ∈ C.central p.mu := by
    have h : v * w⁻¹ ∈ C.central (C.act w p.mu) := H.correct_mem _ _
    have hi := C.conjugate _ v⁻¹ _ ((C.central _).inv_mem h)
    rw [hc.inv.1, mul_inv_rev, inv_inv, inv_inv, mul_assoc, inv_mul_cancel_right] at hi
    exact hi
  exact ⟨⟨_, hv.1⟩, v, ⟨_, ha⟩, hv.2, mul_inv_cancel_left _ _⟩

include hg in
theorem fibre_count (hp : H.Normalized p) :
    (H.fibre p.classOf).Finite ∧
    Nat.card (H.fibre p.classOf) * Nat.card (C.central p.mu) * Nat.card (H.fix p) =
      Nat.card C.W := by
  have ht : ∀ q : H.fibre p.classOf, ∃ w, H.Aligned w p q.val := fun q =>
    related_aligned hp q.property.1 ((p.classOf_eq_iff q.val).mp q.property.2.symm)
  choose t ht using ht
  let F : (H.fibre p.classOf) × (H.fix p) × (C.central p.mu) → C.W :=
    fun x => t x.1 * x.2.1.val * x.2.2.val
  have hi : Function.Injective F := by
    rintro ⟨q, f, a⟩ ⟨r, g, b⟩ e
    obtain ⟨he, hv, ha⟩ := ((ht q).mul f.property).split_unique ((ht r).mul g.property) a b e
    have hq : q = r := Subtype.ext he
    subst r
    have hf : f = g := Subtype.ext (mul_left_cancel hv)
    rw [hf, ha]
  have hs : Function.Surjective F := by
    intro w
    obtain ⟨q, v, a, hv, he⟩ := aligned_split hg hp w
    refine ⟨⟨q, ⟨(t q)⁻¹ * v, (ht q).inv.mul hv⟩, a⟩, ?_⟩
    change t q * ((t q)⁻¹ * v) * a.val = w
    rw [mul_inv_cancel_left, he]
  refine ⟨Set.finite_coe_iff.mp (Finite.of_injective t (fun q r e =>
    Subtype.ext ((ht q).target (e.symm ▸ ht r)))), ?_⟩
  rw [← Nat.card_congr (Equiv.ofBijective F ⟨hi, hs⟩), Nat.card_prod, Nat.card_prod]
  ac_rfl

end Chambers

theorem chamberFibre : ChamberFibreStatement := by
  intro k _ C H p hp
  refine ⟨fun q hq => ?_, H.fix_of_top p, fun hg => Chambers.fibre_count hg hp⟩
  have h : p.classOf = q.classOf → ∃ w, H.Aligned w p q := fun e =>
    Chambers.related_aligned hp hq ((p.classOf_eq_iff q).mp e)
  refine ⟨⟨h, ?_⟩, ⟨?_, ?_⟩⟩
  · rintro ⟨w, hw⟩
    exact Quot.sound (hw.2.related hw.1.1)
  · intro e
    obtain ⟨w, hw⟩ := h e
    exact ⟨w, hw.1.1, hw.2⟩
  · rintro ⟨w, hw, hi⟩
    exact Quot.sound (hi.related hw)

end Langlands.Stabilization.Descent.StableParameters
