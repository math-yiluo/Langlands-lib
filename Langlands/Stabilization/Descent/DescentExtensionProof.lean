import Langlands.Stabilization.Descent.DescentExtension
import Langlands.Stabilization.TwistedElliptic.MWAssociationProof

/-! # Gluing the actions on the factors of the stable centralizer -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option maxRecDepth 3500
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Topology

namespace Langlands.Stabilization.Descent

open GroupScheme TwistedElliptic DescentBased
open MW.Association EndoscopicTorus InnerFormTransport
open private conn_le split_stable central_carries torus_stable from
  Langlands.Stabilization.TwistedElliptic.MWAssociationProof
open private fixed_of_mem_I from Langlands.Stabilization.TwistedElliptic.EndoscopicTorusDescentProof

namespace DescentExtension

variable {F : Type} [Field F] [NumberField F] {L : QuasiSplitChart F}
  {G : GroupScheme (Spec (CommRingCat.of F))} {θ : G ≅ G}
  {A : MW.Frame L} {D : TwistedInnerForm θ L}
  {p : MW.Parameter A D} {q z : Geom L.group}

omit [NumberField F] in
private theorem central_torus (A : MW.Frame L) (h : ∀ g, Commute z g) : z ∈ A.T.incl.range :=
  (A.faithful.2 _).mp (central_carries A h)

omit [NumberField F] in
private theorem central_smul (σ : Gal F) (h : ∀ g, Commute z g) : ∀ g, Commute (σ • z) g := by
  intro g
  change σ • z * g = g * (σ • z)
  simpa only [smul_mul',smul_inv_smul] using congrArg (fun x => σ • x) (h (σ⁻¹ • g)).eq

private theorem central_mem (hq : q ∈ A.T.incl.range) (σ : Gal F)
    (hz : z ∈ L.I q) (h : ∀ g, Commute z g) : σ • z ∈ L.I q := by
  have he := fixed_of_mem_I hz
  change z⁻¹ * q * geomAut L.twist z = q at he
  rw [mul_assoc, inv_mul_eq_iff_eq_mul, (h q).eq] at he
  have hf := mul_left_cancel he
  apply torus_stable hq (central_torus A (central_smul σ h))
  change (σ • z)⁻¹ * q * geomAut L.twist (σ • z) = q
  rw [← smul_geomAut, hf, mul_assoc, ← (central_smul σ h q).eq, inv_mul_cancel_left]

private theorem stable (hq : A.T.Represents q p.val.mu) (σ : Gal F) (n : Geom L.group)
    (hn : Lift p q σ n) (i : Geom L.group) : move σ n i ∈ L.I q ↔ i ∈ L.I q := by
  have ht : q ∈ A.T.incl.range := ⟨hq.choose,hq.choose_spec.1⟩
  have hm (x : Geom L.group) : move σ n x ∈ L.connectedPoints q ↔ x ∈ L.connectedPoints q :=
    (MW.Neutral.conjugation (D.z_central σ) hn.2.1 (σ • x)).trans (MW.Neutral.galois σ q x)
  constructor
  · intro h
    obtain ⟨z,hz,hc,hx⟩ := split_stable h
    have hd : (σ⁻¹ • z)⁻¹ * i ∈ L.connectedPoints q := by
      rw [← hm, move, smul_mul', smul_inv',smul_inv_smul, ← mul_assoc,
        ← (hc n).inv_left.eq, mul_assoc, mul_assoc, ← mul_assoc n]
      exact hx
    exact ((L.I q).mul_mem_cancel_left (inv_mem (central_mem ht σ⁻¹ hz hc))).mp (conn_le q hd)
  · intro h
    obtain ⟨z,hz,hc,hx⟩ := split_stable h
    have hd := conn_le q ((hm _).mpr hx)
    rw [move,smul_mul',smul_inv',← mul_assoc,← (central_smul σ hc n).inv_left.eq,
      mul_assoc, mul_assoc, ← mul_assoc n] at hd
    exact ((L.I q).mul_mem_cancel_left (inv_mem (central_mem ht σ hz hc))).mp hd

private theorem decompose (i : L.I q) :
    ∃ z : Geom L.group, ∃ x : L.connectedPoints q, (∀ g, Commute z g) ∧ i.val = z * x.val := by
  obtain ⟨z,_,hc,hx⟩ := split_stable i.property
  exact ⟨z,⟨_,hx⟩,hc,(mul_inv_cancel_left z i.val).symm⟩

private theorem formula (hq : A.T.Represents q p.val.mu)
    (α : Gal F →* MulAut (L.connectedPoints q))
    (ht : ∀ σ n, Lift p q σ n → ∀ x : L.connectedPoints q, x.val ∈ A.T.incl.range →
      (α σ x).val = move σ n x.val) (σ : Gal F) (i : L.I q) :
    ∃ y : L.I q, ∀ z : Geom L.group, ∀ x : L.connectedPoints q, (∀ g, Commute z g) →
      i.val = z * x.val → y.val = σ • z * (α σ x).val := by
  obtain ⟨a,u,ha,he⟩ := decompose i
  have ha' : a ∈ L.I q := by
    apply ((L.I q).mul_mem_cancel_right (conn_le q u.property)).mp
    rw [← he]
    exact i.property
  have hq' : q ∈ A.T.incl.range := ⟨hq.choose,hq.choose_spec.1⟩
  refine ⟨⟨_,mul_mem (central_mem hq' σ ha' ha) (conn_le q (α σ u).property)⟩, ?_⟩
  intro z x hz hx
  have hu : (u * x⁻¹).val = a⁻¹ * z := by
    change u.val * x.val⁻¹ = _
    rw [eq_inv_mul_iff_mul_eq, ← mul_assoc, ← he, hx, mul_inv_cancel_right]
  have hc (g) : Commute (a⁻¹ * z) g := (ha g).inv_left.mul_left (hz g)
  obtain ⟨n,hn⟩ := p.property q hq σ
  have hd := ht σ n hn (u * x⁻¹) (hu.symm ▸ central_torus A hc)
  rw [move,hu,← (central_smul σ hc n).eq, mul_inv_cancel_right,smul_mul',smul_inv',
    map_mul,map_inv, Subgroup.coe_mul, Subgroup.coe_inv, mul_inv_eq_iff_eq_mul,
    mul_assoc, eq_inv_mul_iff_mul_eq] at hd
  exact hd

end DescentExtension

open DescentExtension

theorem descentExtension : DescentExtensionStatement := by
  intro F _ _ L G θ A D p q hq
  refine ⟨stable hq, ?_⟩
  intro α hc ht
  choose f hf using formula hq α ht
  have ho (i : L.I q) : f 1 i = i := by
    obtain ⟨z,x,hz,he⟩ := decompose i
    apply Subtype.ext
    rw [hf 1 i z x hz he,one_smul,map_one,he]
    rfl
  have hm (σ τ : Gal F) (i : L.I q) : f (σ * τ) i = f σ (f τ i) := by
    obtain ⟨z,x,hz,he⟩ := decompose i
    apply Subtype.ext
    rw [hf _ i z x hz he, hf _ _ _ _ (central_smul τ hz) (hf τ i z x hz he),mul_smul,map_mul]
    rfl
  have he (σ : Gal F) (i j : L.I q) : f σ (i * j) = f σ i * f σ j := by
    obtain ⟨a,x,ha,hx⟩ := decompose i
    obtain ⟨b,y,hb,hy⟩ := decompose j
    have hab (g) : Commute (a * b) g := (ha g).mul_left (hb g)
    have h : (i * j).val = a * b * (x * y).val := by
      rw [Subgroup.coe_mul,hx,hy,Subgroup.coe_mul, ← mul_assoc, mul_assoc a,
        ← (hb x.val).eq, mul_assoc,mul_assoc,mul_assoc]
    apply Subtype.ext
    rw [hf _ _ _ _ hab h,Subgroup.coe_mul,hf _ i _ _ ha hx,hf _ j _ _ hb hy,
      smul_mul',map_mul,Subgroup.coe_mul,mul_assoc,mul_assoc,
      ← mul_assoc (σ • b), (central_smul σ hb _).eq, mul_assoc]
  let e (σ : Gal F) : MulAut (L.I q) :=
    { toFun := f σ
      invFun := f σ⁻¹
      left_inv := fun i => by rw [← hm,inv_mul_cancel,ho]
      right_inv := fun i => by rw [← hm,mul_inv_cancel,ho]
      map_mul' := he σ }
  let β := MonoidHom.mk' e (fun σ τ => MulEquiv.ext (hm σ τ))
  refine ⟨β,⟨?_,?_,?_,?_⟩,?_⟩
  · intro i
    obtain ⟨z,x,hz,hx⟩ := decompose i
    have hL := L.quasiSplit.isConnectedReductive
    let := hL.smooth
    let := hL.isAffineHom
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro σ
    filter_upwards [(hc x).eventually_eq σ,
      (StableIndexCount.smul_locallyConstant L.group z).eventually_eq σ] with τ ha hg
    change τ • z = σ • z at hg
    change α τ x = α σ x at ha
    apply Subtype.ext
    change (f τ i).val = (f σ i).val
    rw [hf _ i z x hz hx,hf _ i z x hz hx,ha,hg]
  · intro σ i x h
    change (f σ i).val = _
    simpa only [smul_one,one_mul] using
      hf σ i 1 x (fun _ => Commute.one_left _) (h.trans (one_mul _).symm)
  · intro σ i h
    change (f σ i).val = _
    simpa only [map_one,Subgroup.coe_one,mul_one] using
      hf σ i i.val 1 h (mul_one _).symm
  · intro σ n hn i hi
    obtain ⟨z,x,hz,hx⟩ := decompose i
    have h : x.val ∈ A.T.incl.range := by
      rw [hx] at hi
      exact (A.T.incl.range.mul_mem_cancel_left (central_torus A hz)).mp hi
    change (f σ i).val = _
    rw [hf _ i z x hz hx, ht σ n hn x h, hx, move,move,smul_mul', ← mul_assoc n,
      ← (central_smul σ hz n).eq]
    simp only [mul_assoc]
  · rintro beta ⟨-,hx,hz,-⟩
    apply MonoidHom.ext
    intro σ
    apply MulEquiv.ext
    intro i
    obtain ⟨z,x,h,hxi⟩ := decompose i
    have hi : z ∈ L.I q := by
      apply ((L.I q).mul_mem_cancel_right (conn_le q x.property)).mp
      rw [← hxi]
      exact i.property
    let a : L.I q := ⟨z,hi⟩
    let b : L.I q := ⟨x.val,conn_le q x.property⟩
    apply Subtype.ext
    change (beta σ i).val = (f σ i).val
    rw [hf σ i z x h hxi, show i = a * b from Subtype.ext hxi, map_mul, Subgroup.coe_mul,
      hz σ a h, hx σ b x rfl]

end Langlands.Stabilization.Descent
