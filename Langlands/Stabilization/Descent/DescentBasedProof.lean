import Langlands.Stabilization.Descent.DescentBased
import Langlands.Stabilization.TwistedElliptic.MWAssociationProof

/-! # Lifting the based parameter and its action on the maximal torus -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option maxRecDepth 3500
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Topology

namespace Langlands.Stabilization.Descent

open GroupScheme TwistedElliptic
open InnerFormTransport MW.Frame MW.Association Endoscopy
open private torus_stable conj_central from Langlands.Stabilization.TwistedElliptic.MWAssociationProof

namespace DescentBased

variable {F : Type} [Field F] [NumberField F] {L : QuasiSplitChart F}
  {G : GroupScheme (Spec (CommRingCat.of F))} {θ : G ≅ G}
  {A : MW.Frame L} {D : TwistedInnerForm θ L}
  {p : MW.Parameter A D} {q : Geom L.group}

private theorem locally (hq : A.T.Represents q p.val.mu) :
    ∃ n : Gal F → Geom L.group, IsLocallyConstant n ∧ ∀ σ, Lift p q σ (n σ) := by
  classical
  let f := fun σ : Gal F => (p.val.ω σ, σ • q, D.z σ)
  let s : Set.range f → Gal F := fun i => i.property.choose
  have hs : ∀ i, f (s i) = i.val := fun i => i.property.choose_spec
  choose m hm using p.property q hq
  let r : Gal F → Set.range f := fun σ => ⟨f σ, σ, rfl⟩
  refine ⟨fun σ => m (s (r σ)), ?_, fun σ => ?_⟩
  · have hL := L.quasiSplit.isConnectedReductive
    let := hL.smooth
    let := hL.isAffineHom
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro σ
    filter_upwards [p.val.continuous.eventually_eq σ, D.z_cont.eventually_eq σ,
      (StableIndexCount.smul_locallyConstant L.group q).eventually_eq σ] with τ e₁ e₂ e₃
    change τ • q = σ • q at e₃
    have he : r τ = r σ := Subtype.ext (Prod.ext e₁ (Prod.ext e₃ e₂))
    rw [he]
  · let τ := s (r σ)
    have he : f τ = f σ := hs (r σ)
    obtain ⟨hw,hg,hz⟩ := Prod.mk.inj he |>.imp_right Prod.mk.inj
    obtain ⟨hc,ht,hb⟩ := hm τ
    rw [hw] at hc
    rw [hg,hz] at ht
    refine ⟨hc,ht,fun g h => ?_⟩
    let x := τ⁻¹ • (σ • g)
    have hx : τ • x = σ • g := smul_inv_smul _ _
    have hy : x ∈ L.connectedPoints q := by
      rw [← MW.Neutral.galois τ q x, hx, hg, MW.Neutral.galois]
      exact h
    rw [← hx, hb x hy, ← A.rational τ x, hx, A.rational]

private theorem toral {n : Gal F → Geom L.group} (hn : ∀ σ, Lift p q σ (n σ))
    (σ τ : Gal F) : defect n σ τ ∈ A.T.incl.range := by
  apply diff_mem_torus (hn (σ * τ)).1
  rw [p.val.cocycle, mul_assoc, mul_assoc]
  exact ((hn τ).1.galois_conj σ).trans (hn σ).1

omit [NumberField F] in
private theorem commute_range {a b : Geom L.group} (ha : a ∈ A.T.incl.range)
    (hb : b ∈ A.T.incl.range) : Commute a b := by
  obtain ⟨x,rfl⟩ := ha
  obtain ⟨y,rfl⟩ := hb
  exact (Commute.all x y).map A.T.incl

private theorem relative (hq : A.T.Represents q p.val.mu) {n : Gal F → Geom L.group}
    (hn : ∀ σ, Lift p q σ (n σ)) (σ τ : Gal F) :
    defect n σ τ * (defect D.u σ τ)⁻¹ ∈ L.I q := by
  let C := geomChart L.twist
  let a := n σ * (σ • n τ)
  let d := defect n σ τ
  let c := defect D.u σ τ
  have hq' : q ∈ A.T.incl.range := ⟨hq.choose,hq.choose_spec.1⟩
  have hc : c ∈ A.T.incl.range := A.geometric.2.1 c (D.defect_central σ τ)
  apply torus_stable (A := A) hq' (mul_mem (toral hn σ τ) (inv_mem hc))
  have hs : C.conj (σ • n τ)⁻¹ ((σ * τ) • q) = σ • D.z τ * (σ • q) := by
    rw [mul_smul, ← smul_mul', ← (hn τ).2.1]
    change (σ • n τ)⁻¹⁻¹ * (σ • (τ • q)) * geomAut L.twist (σ • n τ)⁻¹ =
      σ • ((n τ)⁻¹⁻¹ * (τ • q) * geomAut L.twist (n τ)⁻¹)
    rw [smul_mul',smul_mul',smul_geomAut,smul_inv',smul_inv']
  have ht : C.conj a⁻¹ ((σ * τ) • q) = D.z σ * (σ • D.z τ) * q := by
    have h : n σ * (σ • D.z τ) = (σ • D.z τ) * n σ := by
      simpa only [smul_mul',smul_inv_smul] using congrArg (fun x => σ • x)
        (commute_of_isCentralPoint (D.z_central τ) (σ⁻¹ • n σ)).eq.symm
    unfold a
    rw [mul_inv_rev, TwistedSpace.conj_mul, hs,
      (commute_of_isCentralPoint (D.z_central σ) (σ • D.z τ)).eq, mul_assoc, ← (hn σ).2.1]
    change (n σ)⁻¹⁻¹ * (σ • D.z τ * (σ • q)) * geomAut L.twist (n σ)⁻¹ =
      (σ • D.z τ) * ((n σ)⁻¹⁻¹ * (σ • q) * geomAut L.twist (n σ)⁻¹)
    rw [inv_inv, ← mul_assoc, h]
    simp only [mul_assoc]
  have hd : C.conj d⁻¹ q = defect D.z σ τ * q := by
    apply mul_left_cancel (a := D.z (σ * τ))
    rw [← conj_central (D.z_central _), ← (hn (σ * τ)).2.1, ← TwistedSpace.conj_mul,
      show (n (σ * τ))⁻¹ * d⁻¹ = a⁻¹ by unfold d defect a; group, ht,
      ← mul_assoc (D.z (σ * τ)), (commute_of_isCentralPoint (D.z_central (σ * τ)) (defect D.z σ τ)).eq]
    unfold defect
    rw [inv_mul_cancel_right]
  have hu : C.conj c⁻¹ q = defect D.z σ τ * q := by
    have hm : geomAut L.twist c ∈ A.T.incl.range := by
      obtain ⟨x,hx⟩ := hc
      exact ⟨_,(A.geometric.2.2.1 x).trans (congrArg (geomAut L.twist) hx)⟩
    change c⁻¹⁻¹ * q * geomAut L.twist c⁻¹ = _
    rw [inv_inv,map_inv,mul_assoc,(commute_range hq' hm).inv_right.eq, ← mul_assoc,D.defect_eq]
  change C.conj (d * c⁻¹) q = q
  rw [(commute_range (toral hn σ τ) hc).inv_right.eq, TwistedSpace.conj_mul, hu, ← hd,
    ← TwistedSpace.conj_mul, inv_mul_cancel]
  change (1 : Geom L.group)⁻¹ * q * geomAut L.twist 1 = q
  simp

omit [NumberField F] in
private theorem move_range {w : MulAut A.T.Target} {n : Geom L.group}
    (hn : A.T.Carries A.T n w) (σ : Gal F) (t : A.T.incl.range) :
    move σ n t.val ∈ A.T.incl.range := by
  obtain ⟨x,hx⟩ := t.property
  obtain ⟨y,hy,-⟩ := hn.1 (σ • x)
  exact ⟨y,by rw [← hy,A.T.incl_smul,hx]; rfl⟩

omit [NumberField F] in
private theorem move_eq {w : MulAut A.T.Target} {n m : Geom L.group}
    (hn : A.T.Carries A.T n w) (hm : A.T.Carries A.T m w) (σ : Gal F) (t : A.T.incl.range) :
    move σ n t.val = move σ m t.val := by
  have h := commute_range (diff_mem_torus hn hm) (move_range hn σ t)
  calc
    _ = m * n⁻¹ * move σ n t.val * (m * n⁻¹)⁻¹ := by rw [h.eq,mul_inv_cancel_right]
    _ = _ := by unfold move; group

private theorem action (hq : A.T.Represents q p.val.mu) :
    ∃ ρ : Gal F →* MulAut A.T.incl.range,
      (∀ σ n, Lift p q σ n → ∀ t, (ρ σ t).val = move σ n t.val) ∧
      ∀ t, IsLocallyConstant fun σ => ρ σ t := by
  obtain ⟨n,hnc,hn⟩ := locally hq
  let f (σ : Gal F) (t : A.T.incl.range) : A.T.incl.range :=
    ⟨move σ (n σ) t.val,move_range (hn σ).1 σ t⟩
  have ho (t : A.T.incl.range) : f 1 t = t := by
    have h : p.val.ω 1 = 1 := by
      have h' : p.val.ω 1 * A.T.gal 1 = 1 := p.val.action.map_one
      rwa [map_one,mul_one] at h'
    have hc := (hn 1).1
    rw [h] at hc
    apply Subtype.ext
    exact (move_eq hc A.T.carries_one 1 t).trans (by simp [move])
  have hm (σ τ : Gal F) (t : A.T.incl.range) : f (σ * τ) t = f σ (f τ t) := by
    have hc : A.T.Carries A.T (n σ * (σ • n τ)) (p.val.ω (σ * τ)) := by
      rw [p.val.cocycle,mul_assoc,mul_assoc]
      exact ((hn τ).1.galois_conj σ).trans (hn σ).1
    apply Subtype.ext
    refine (move_eq (hn (σ * τ)).1 hc (σ * τ) t).trans ?_
    change move (σ * τ) (n σ * (σ • n τ)) t.val = move σ (n σ) (move τ (n τ) t.val)
    simp only [move,smul_mul',smul_inv',mul_smul]
    group
  let e (σ : Gal F) : MulAut A.T.incl.range :=
    { toFun := f σ
      invFun := f σ⁻¹
      left_inv := fun t => by rw [← hm,inv_mul_cancel,ho]
      right_inv := fun t => by rw [← hm,mul_inv_cancel,ho]
      map_mul' := fun t u => by
        apply Subtype.ext
        change move σ (n σ) (t.val * u.val) = move σ (n σ) t.val * move σ (n σ) u.val
        unfold move
        rw [smul_mul']
        group }
  let ρ := MonoidHom.mk' e (fun σ τ => MulEquiv.ext (hm σ τ))
  refine ⟨ρ,fun σ m h t => move_eq (hn σ).1 h.1 σ t,fun t => ?_⟩
  have hL := L.quasiSplit.isConnectedReductive
  let := hL.smooth
  let := hL.isAffineHom
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro σ
  filter_upwards [hnc.eventually_eq σ,
    (StableIndexCount.smul_locallyConstant L.group t.val).eventually_eq σ] with τ he hg
  change τ • t.val = σ • t.val at hg
  apply Subtype.ext
  change move τ (n τ) t.val = move σ (n σ) t.val
  rw [move,move,he,hg]

end DescentBased

open DescentBased

theorem descentBased : DescentBasedStatement := by
  intro F _ _ L G θ A D p q hq
  refine ⟨locally hq, ?_, fun n hn σ τ => ⟨toral hn σ τ, relative hq hn σ τ⟩, action hq⟩
  intro σ n hn g
  exact (MW.Neutral.conjugation (D.z_central σ) hn.2.1 (σ • g)).trans (MW.Neutral.galois σ q g)

end Langlands.Stabilization.Descent
