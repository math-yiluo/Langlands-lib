import Langlands.Stabilization.Descent.OrdinaryParameters

/-! # Positive parameters at a prescribed transporter -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Descent.PrenormParameters

open GroupScheme TwistedElliptic
open private MW.Association.descent_step MW.Association.weyl_locallyConstant
  MW.Association.weyl_cocycle from Langlands.Stabilization.TwistedElliptic.MWAssociationProof

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {F : Type} [Field F] [NumberField F] {L : QuasiSplitChart F}
  {G : GroupScheme (Spec (CommRingCat.of F))} {θ : G ≅ G}
  {A : MW.Frame L} {D : TwistedInnerForm θ L}
  {r : MW.Semisimple θ} {x : Geom L.group} {p u : MW.Parameter A D}

/-- At fixed coordinates the quotient of two correcting lifts belongs to the
connected centralizer, so chamber preservation forces the same Weyl element. -/
theorem Readout.unique (hp : Readout r x p) (hu : Readout r x u) : p = u := by
  have H := MW.Local.geometry A
  refine Subtype.ext (MW.Raw.eq_of_data (A.T.represents_unique A.geometric hp.1 hu.1) ?_)
  intro σ
  have ha := (MW.Raw.positive_iff H hp.1).mp p.property σ
  have hb := (MW.Raw.positive_iff H hu.1).mp u.property σ
  apply hb.unique ha H (MW.Frame.mem_of_represents hp.1)
  obtain ⟨n, hn, _, hd⟩ := hp.2 σ
  obtain ⟨m, hm, _, he⟩ := hu.2 σ
  refine ⟨n * m⁻¹, ?_, hm.symm.trans hn⟩
  simpa only [mul_inv_rev, inv_inv, ← mul_assoc, inv_mul_cancel_right] using
    mul_mem hd (inv_mem he)

/-- Correct the translated descent cochain without changing the given transporter. -/
theorem existsUnique_readout (hG : IsConnectedReductive G)
    (hx : D.translate x (geometricPoint r.val) ∈ A.T.incl.range) :
    ∃! p : MW.Parameter A D, Readout r x p := by
  let q := D.translate x (geometricPoint r.val)
  have H := MW.Local.geometry A
  obtain ⟨t, ht⟩ := hx
  have hq : A.T.Represents q (A.T.conorm t) := ⟨t, ht, rfl⟩
  have hf : D.Descent q (D.translatedCochain x) :=
    ((twistedInnerForm_forall hG θ L D).2.2.2 (geometricPoint r.val) x).mp ⟨r.val, rfl⟩
  have hd (σ τ : Gal F) : IsCentralPoint (defect (D.translatedCochain x) σ τ) := by
    rw [D.defect_translatedCochain]
    exact D.defect_central σ τ
  choose w hw using MW.Association.descent_step H hq hf
  have ha := fun σ => (hw σ).1
  have hl : IsLocallyConstant w := by
    apply MW.Association.weyl_locallyConstant H (MW.Frame.mem_of_represents hq)
      (D.translatedCochain_isLocallyConstant x) ha
    intro σ
    obtain ⟨n, hn, _, he⟩ := (hw σ).2.2
    exact ⟨n, hn, he⟩
  have hc := MW.Association.weyl_cocycle H (MW.Frame.mem_of_represents hq) hd ha (by
    intro σ
    obtain ⟨n, hn, hb, he⟩ := (hw σ).2.2
    exact ⟨n, hn, H.conjugation (D.z_central σ) hb.1, he⟩)
  let a : MW.Raw A D := ⟨A.T.conorm t, w, fun σ => (ha σ).weyl, hl, hc, fun σ => (hw σ).2.1⟩
  let p : MW.Parameter A D := ⟨a, (MW.Raw.positive_iff (p := a) H hq).mpr ha⟩
  have hp : Readout r x p := ⟨hq, fun σ => (hw σ).2.2⟩
  exact ⟨p, hp, fun _ hu => hu.unique hp⟩

/-- Moving from the prenorm transporter to the prescribed one recovers both
coordinates of the readout, including the cochain used in the correction. -/
theorem Readout.associated (hp : Readout r x p) {X : LPair D} (hX : X.IsPrenorm r.val) :
    MW.Associated X p := by
  obtain ⟨y, hy, ha⟩ := hX
  refine ⟨x * y⁻¹, ?_⟩
  have e : (geomChart L.twist).conj (x * y⁻¹)⁻¹ X.point =
      D.translate x (geometricPoint r.val) := by
    rw [← hy]
    unfold TwistedInnerForm.translate
    rw [← Endoscopy.TwistedSpace.conj_mul, mul_inv_rev, inv_inv, inv_mul_cancel_left]
  dsimp only
  rw [e]
  refine ⟨hp.1, fun σ => ?_⟩
  have ec : x * y⁻¹ * X.a σ * (σ • (x * y⁻¹))⁻¹ = D.translatedCochain x σ := by
    rw [← ha]
    unfold TwistedInnerForm.translatedCochain
    rw [smul_mul', smul_inv']
    group
  rw [ec]
  exact hp.2 σ

/-- Every based lift acts on the neutral centralizer and induces the specified
Galois action on torus coinvariants. -/
theorem basedAction (p : MW.Parameter A D) (q : Geom L.group) : BasedAction p q := by
  have H := MW.Local.geometry A
  intro σ
  refine ⟨p.val.fixes σ, fun n hn hb => ⟨fun g => ?_, fun t => ?_⟩⟩
  · exact (H.conjugation (D.z_central σ) hb.1 (σ • g)).trans (H.galois σ q g)
  · have ht : A.T.Represents (A.T.incl t) (A.T.conorm t) := ⟨t, rfl, rfl⟩
    exact hn.represents (ht.galois σ)

/-- The ordinary class formula at any prenorm and any associated positive parameter. -/
theorem chiOrd_of_associated (hG : IsConnectedReductive G) {X : LPair D}
    (hX : X.IsPrenorm r.val) (hp : MW.Associated X p) :
    chiOrd hG A D (MW.cls hG r) = Quotient.mk (MW.conjugacy A D) p := by
  have hχ := ((mwPrenormRealization.{0}.2.2.choose_spec L).2 hG D A).choose_spec
  exact (hχ.1 r X hX).trans (MW.parameter_of_associated _ hp)

/-- The class and based conjugacy tests for the prescribed readouts, with
rational realization and bijectivity in the quasi-split inner case. -/
theorem ordinaryParameters : OrdinaryParametersStatement := by
  intro F _ _ L G hG θ A D
  have hχ := ((mwPrenormRealization.{0}.2.2.choose_spec L).2 hG D A).choose_spec
  refine ⟨hχ.2.2.2.1, fun r X hX p hp => chiOrd_of_associated (r := r) hG hX hp,
    fun r x hx => existsUnique_readout (r := r) hG hx, ?_, hχ.2.2.2.2.2⟩
  intro r x p hp
  obtain ⟨X, hX⟩ := prenormExistence hG θ L D r.val r.property
  have hx := hp.associated hX
  refine ⟨chiOrd_of_associated (r := r) hG hX hx, basedAction p _, ?_⟩
  intro s y u hu
  obtain ⟨Y, hY⟩ := prenormExistence hG θ L D s.val s.property
  exact (((prenorm L).2 hG θ D).2 r.val s.val X Y hX hY).trans
    (((mwAssociation A D).2 X Y p u hx (hu.associated hY)).trans
      (MW.Raw.criteria (MW.Local.geometry A) p u).1)

end Langlands.Stabilization.Descent.PrenormParameters
