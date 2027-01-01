import Langlands.Stabilization.Descent.ParameterPairs
import Langlands.Stabilization.Descent.OrdinaryParametersProof
import Langlands.Stabilization.Descent.ChamberFibreProof
import Langlands.Stabilization.TwistedElliptic.MWParametersProof

/-! # Ordinary and descent coordinates on the full space of stable parameters -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Descent.PrenormParameters

open GroupScheme TwistedElliptic StableParameters

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

private theorem intertwines_iff_omega {k : Type} [Field k] {C : Coordinates k}
    (w : C.W) (p r : Pair C) :
    Intertwines w p r ↔ ∀ σ, r.omega σ = w * p.omega σ * C.gal σ w⁻¹ := by
  apply forall_congr'
  intro σ
  rw [map_inv, eq_mul_inv_iff_mul_eq, eq_comm]

private theorem related_iff_transport {k : Type} [Field k] {C : Coordinates k}
    (hg : ∀ w : C.W, IsLocallyConstant (fun σ => C.gal σ w)) (p r : Pair C) :
    Related p r ↔ ∃ s : Pair C, (∃ w, C.act w p.mu = s.mu ∧ Intertwines w p s) ∧
      s.mu = r.mu ∧ ∀ σ, r.omega σ * (s.omega σ)⁻¹ ∈ C.central s.mu := by
  constructor
  · rintro ⟨w, hw, h⟩
    let s := Chambers.transport hg p w
    refine ⟨s, ⟨w, rfl, (intertwines_iff_omega w p s).mpr (fun _ => rfl)⟩, hw, ?_⟩
    intro σ
    obtain ⟨a, ha, he⟩ := h σ
    change r.omega σ = a * s.omega σ at he
    have e : s.mu = r.mu := hw
    rwa [he, mul_inv_cancel_right, e]
  · rintro ⟨s, ⟨w, hw, hi⟩, e, h⟩
    refine ⟨w, hw.trans e, fun σ => ⟨r.omega σ * (s.omega σ)⁻¹, e ▸ h σ, ?_⟩⟩
    rw [← (intertwines_iff_omega w p s).mp hi σ, inv_mul_cancel_right]

variable {F : Type} [Field F] [NumberField F] {L : QuasiSplitChart F}
  {G : GroupScheme (Spec (CommRingCat.of F))} {θ : G ≅ G}
  {A : MW.Frame L} {D : TwistedInnerForm θ L}

namespace Model

variable (M : Model A D)

/-- A geometric lift detects the Galois orbit of each Weyl element. -/
theorem gal_locallyConstant (w : A.T.weyl) :
    IsLocallyConstant (fun σ : Gal F => M.gal σ w) := by
  obtain ⟨n, hn⟩ := w.property
  have hL := L.quasiSplit.isConnectedReductive
  let := hL.smooth
  let := hL.isAffineHom
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro σ
  filter_upwards [(StableIndexCount.smul_locallyConstant L.group n).eventually_eq σ] with τ e
  change τ • n = σ • n at e
  apply Subtype.ext
  rw [M.gal_apply, M.gal_apply]
  have ht := hn.galois_conj τ
  rw [e] at ht
  exact ht.unique A.geometric A.geometric (hn.galois_conj σ)

private theorem val_mul_gal (σ : Gal F) (u v : A.T.weyl) :
    (u * M.gal σ v).val = u.val * A.T.gal σ * v.val * (A.T.gal σ)⁻¹ := by
  change u.val * (M.gal σ v).val = _
  rw [M.gal_apply, ← mul_assoc, ← mul_assoc]

/-- Recover the linear action by undoing the translation of the origin. -/
theorem linear_action (σ : Gal F) (w : A.T.weyl) (m : A.T.Target) :
    w.val (σ • m) = A.T.centralTwist D σ * w.val (M.base σ m) := by
  obtain ⟨n, hn⟩ := w.property
  rw [M.base_apply, map_mul, map_inv, hn.centralTwist D A.geometric A.geometric,
    mul_inv_cancel_left]

/-- Retain the same torus parameter and regard the automorphisms as Weyl elements. -/
def pairEquiv : MW.Raw A D ≃ Pair M.coords where
  toFun p := {
    mu := p.mu
    omega σ := (⟨p.ω σ, p.weyl σ⟩ : A.T.weyl)
    continuous := IsLocallyConstant.desc _ (fun w : A.T.weyl => w.val) p.continuous
      Subtype.val_injective
    cocycle σ τ := by
      apply Subtype.ext
      exact (p.cocycle σ τ).trans
        (M.val_mul_gal σ ⟨_, p.weyl σ⟩ ⟨_, p.weyl τ⟩).symm
    fixes σ := by
      let w : A.T.weyl := ⟨p.ω σ, p.weyl σ⟩
      change w.val (M.base σ p.mu) = p.mu
      exact mul_left_cancel ((M.linear_action σ w p.mu).symm.trans (p.fixes σ)) }
  invFun p := {
    mu := p.mu
    ω σ := (p.omega σ : A.T.weyl).val
    weyl σ := (p.omega σ : A.T.weyl).property
    continuous := p.continuous.comp (fun w : A.T.weyl => w.val)
    cocycle σ τ := by
      rw [p.cocycle]
      exact M.val_mul_gal σ (p.omega σ) (p.omega τ)
    fixes σ := (M.linear_action σ (p.omega σ) p.mu).trans
      (congrArg (fun x : A.T.Target => A.T.centralTwist D σ * x) (p.fixes σ)) }
  left_inv _ := rfl
  right_inv _ := rfl

theorem carries_iff (p r : MW.Raw A D) (w : A.T.weyl) :
    p.Carries r w.val ↔ M.coords.act w (M.pairEquiv p).mu = (M.pairEquiv r).mu ∧
      Intertwines w (M.pairEquiv p) (M.pairEquiv r) := by
  rw [p.carries_iff, and_iff_right w.property, intertwines_iff_omega]
  apply and_congr_right
  intro _
  apply forall_congr'
  intro σ
  let u : A.T.weyl := ⟨p.ω σ, p.weyl σ⟩
  let v : A.T.weyl := ⟨r.ω σ, r.weyl σ⟩
  change _ ↔ v = w * u * M.gal σ w⁻¹
  rw [Subtype.ext_iff, M.val_mul_gal]
  rfl

theorem cosets_iff (p r : MW.Raw A D) :
    p.SameCosets r ↔ (M.pairEquiv p).mu = (M.pairEquiv r).mu ∧
      ∀ σ, (M.pairEquiv r).omega σ * ((M.pairEquiv p).omega σ)⁻¹ ∈
        M.coords.central (M.pairEquiv p).mu := by
  constructor
  · rintro ⟨he, h⟩
    obtain ⟨q, hq⟩ := A.has_representative p.mu
    exact ⟨he, fun σ => (M.central_iff q p.mu hq _).mpr (h q hq σ)⟩
  · rintro ⟨he, h⟩
    exact ⟨he, fun q hq σ => (M.central_iff q p.mu hq _).mp (h σ)⟩

/-- The intermediate pair is the exact Weyl translate, before the left correction. -/
theorem related_iff (p r : MW.Raw A D) :
    p.ConjugateModulo r ↔ Related (M.pairEquiv p) (M.pairEquiv r) := by
  rw [related_iff_transport (C := M.coords) M.gal_locallyConstant]
  constructor
  · rintro ⟨s, ⟨w, hw⟩, h⟩
    exact ⟨M.pairEquiv s, ⟨⟨w, hw.1⟩, (M.carries_iff p s ⟨w, hw.1⟩).mp hw⟩,
      (M.cosets_iff s r).mp h⟩
  · rintro ⟨t, ⟨w, hw⟩, h⟩
    obtain ⟨s, rfl⟩ := M.pairEquiv.surjective t
    exact ⟨s, ⟨(w : A.T.weyl).val, (M.carries_iff p s w).mpr hw⟩,
      (M.cosets_iff s r).mpr h⟩

theorem classOf_eq_of_sameCosets {p r : MW.Raw A D} (h : p.SameCosets r) :
    (M.pairEquiv p).classOf = (M.pairEquiv r).classOf :=
  Quot.sound ((M.related_iff p r).mp ⟨p, (MW.Raw.equivalence A D).refl p, h⟩)

/-- On positive pairs the descent quotient detects ordinary conjugacy. -/
theorem conjugate_iff_classOf_eq (p r : MW.Parameter A D) :
    p.val.Conjugate r.val ↔ (M.pairEquiv p.val).classOf = (M.pairEquiv r.val).classOf := by
  have h := (((mwParameters L).2 A).2 D).2 p r
  exact h.2.trans ((M.related_iff p.val r.val).trans (Pair.classOf_eq_iff _ _).symm)

/-- The full stable quotient in the two conventions of VII.1.1. -/
def stabEquiv : MW.Stab A D ≃ StableParameters.Stab M.coords := by
  let f : MW.Stab A D → StableParameters.Stab M.coords :=
    Quotient.lift (fun p : MW.Parameter A D => (M.pairEquiv p.val).classOf)
      (fun p r h => (M.conjugate_iff_classOf_eq p r).mp h)
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro x y
    refine Quotient.inductionOn₂ x y ?_
    intro p r h
    exact (MW.class_eq_iff p r).mpr ((M.conjugate_iff_classOf_eq p r).mpr h)
  · intro x
    refine Quot.inductionOn x ?_
    intro t
    obtain ⟨p, rfl⟩ := M.pairEquiv.surjective t
    obtain ⟨r, hr, _⟩ := (((mwParameters L).2 A).2 D).1 p
    exact ⟨Quotient.mk (MW.conjugacy A D) r, (M.classOf_eq_of_sameCosets hr).symm⟩

end Model

/-- The comparison uses the given model on every raw pair and every stable class. -/
theorem parameterPairs : ParameterPairsStatement := by
  intro F _ _ L G θ A D M
  exact ⟨{
    pair := M.pairEquiv
    mu := fun _ => rfl
    omega := fun _ _ => rfl
    carries := M.carries_iff
    cosets := M.cosets_iff
    related := M.related_iff
    action := fun p σ m => M.linear_action σ ⟨_, p.weyl σ⟩ m
    based := fun p q _ => basedAction p q
    phi := M.stabEquiv
    phi_mk := fun _ => rfl
    phi_inv := fun _ _ h => M.stabEquiv.symm_apply_eq.mpr (M.classOf_eq_of_sameCosets h) }⟩

end Langlands.Stabilization.Descent.PrenormParameters
