import Langlands.Stabilization.Descent.ParameterCoordinates
import Langlands.Stabilization.Descent.ParameterRootsProof
import Langlands.Stabilization.TwistedElliptic.MWNeutral

/-! # The contracted product and translated actions in a geometric frame -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Descent.PrenormParameters

open GroupScheme TwistedElliptic

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {F : Type} [Field F] [NumberField F] {L : QuasiSplitChart F}
  {G : GroupScheme (Spec (CommRingCat.of F))} {θ : G ≅ G}
  (A : MW.Frame L) (D : TwistedInnerForm θ L)

omit [NumberField F] in
private theorem presentation :
    ∃ p : A.T.Points → Origin A → A.T.Target,
      (∀ t (z : centre A), p t (QuotientGroup.mk z) = A.T.conorm (t * z.val)) ∧
      (∀ m, ∃ t e, p t e = m) ∧
      ∀ t e t' e', p t e = p t' e' ↔
        ∃ (z : centre A) (s : A.T.Points), t' = t * z.val * (s / A.T.twist s) ∧
          e' = (originAction A).smul z⁻¹ e := by
  have hk : differences A ≤ (A.T.conorm.comp (centre A).subtype).ker := by
    rintro z ⟨u, hu⟩
    change u.val / A.T.twist u.val = z.val at hu
    exact (A.T.conorm_one_iff A.geometric z.val).mpr ⟨u.val, hu.symm.trans (div_eq_mul_inv ..)⟩
  let c := QuotientGroup.lift (differences A) (A.T.conorm.comp (centre A).subtype) hk
  let p := fun (t : A.T.Points) (e : Origin A) => A.T.conorm t * c e
  have hp (t : A.T.Points) (z : centre A) :
      p t (QuotientGroup.mk z) = A.T.conorm (t * z.val) := (map_mul _ _ _).symm
  refine ⟨p, hp, ?_, ?_⟩
  · intro m
    obtain ⟨t, rfl⟩ := A.geometric.2.2.2.2.1 m
    exact ⟨t, 1, by simp [p]⟩
  intro t e t' e'
  constructor
  · obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective e
    obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective e'
    intro he
    rw [hp, hp] at he
    let z : centre A := a / b
    have h : A.T.conorm (t' / (t * z.val)) = 1 := by
      rw [map_div, div_eq_one]
      change _ = A.T.conorm (t * (a.val / b.val))
      rw [← mul_div_assoc, map_div, he, map_mul, mul_div_cancel_right]
    obtain ⟨s, hs⟩ := (A.T.conorm_one_iff A.geometric _).mp h
    refine ⟨z, s, ?_, ?_⟩
    · rw [div_eq_mul_inv, mul_comm (t * _)]
      exact div_eq_iff_eq_mul.mp hs
    · change QuotientGroup.mk b = (QuotientGroup.mk ((a / b)⁻¹ * a) : Origin A)
      rw [inv_div, div_mul_cancel]
  · rintro ⟨z, s, rfl, rfl⟩
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective e
    change _ = p _ (QuotientGroup.mk (z⁻¹ * a))
    have hs : A.T.conorm (s / A.T.twist s) = 1 :=
      (A.T.conorm_one_iff A.geometric _).mpr ⟨s, div_eq_mul_inv ..⟩
    rw [hp, hp, map_mul, map_mul, map_mul, hs, mul_one]
    change _ = A.T.conorm (t * z.val) * A.T.conorm (z.val⁻¹ * a.val)
    rw [← map_mul, ← map_mul, mul_assoc, mul_inv_cancel_left]

/-- Inverse translation by a cocycle turns a linear action into a permutation action. -/
private theorem translated {Γ X : Type*} [Group Γ] [CommGroup X]
    (f : Γ → X →* X) (h1 : ∀ x, f 1 x = x)
    (hm : ∀ σ τ x, f (σ * τ) x = f σ (f τ x))
    (c : Γ → X) (hc : ∀ σ τ, c (σ * τ) = c σ * f σ (c τ)) :
    ∃ b : Γ →* Equiv.Perm X, ∀ σ x, b σ x = (c σ)⁻¹ * f σ x := by
  have hu : c 1 = 1 := by
    have h := hc 1 1
    rw [one_mul, h1] at h
    exact mul_left_cancel (h.symm.trans (mul_one _).symm)
  let : MulAction Γ X := {
    smul := fun σ x => (c σ)⁻¹ * f σ x
    one_smul := fun x => by change (c 1)⁻¹ * f 1 x = x; rw [hu, h1, inv_one, one_mul]
    mul_smul := fun σ τ x => by
      change (c (σ * τ))⁻¹ * f (σ * τ) x = (c σ)⁻¹ * f σ ((c τ)⁻¹ * f τ x)
      rw [hc, hm, mul_inv, map_mul, map_inv, mul_assoc] }
  exact ⟨MulAction.toPermHom Γ X, fun _ _ => rfl⟩

omit [NumberField F] in
private theorem centreLift {z : Geom L.group} (hz : IsCentralPoint z) :
    ∃ u : centre A, A.T.incl u.val = z := by
  obtain ⟨x, hx⟩ := A.geometric.2.1 _ hz
  refine ⟨⟨x, ?_⟩, hx⟩
  change A.T.incl x ∈ Subgroup.center _
  rw [hx]
  exact Subgroup.mem_center_iff.mpr fun g =>
    (InnerFormTransport.commute_of_isCentralPoint hz g).eq.symm

omit [NumberField F] in
/-- First descend the linear action, then kill the defect of the chosen central lifts. -/
private theorem onOrigins :
    ∃ b : Gal F →* Equiv.Perm (Origin A), ∀ (σ : Gal F) (z : centre A),
      ∃ u : centre A, A.T.incl u.val = (D.z σ)⁻¹ * (σ • A.T.incl z.val) ∧
        b σ (QuotientGroup.mk z) = QuotientGroup.mk u := by
  have hc (σ : Gal F) (z : centre A) : σ • z.val ∈ centre A := by
    change A.T.incl (σ • z.val) ∈ Subgroup.center _
    rw [A.T.incl_smul, Subgroup.mem_center_iff]
    intro g
    obtain ⟨x, rfl⟩ := MulAction.surjective σ g
    rw [← smul_mul', ← smul_mul', Subgroup.mem_center_iff.mp z.property x]
  let f (σ : Gal F) : centre A →* centre A := MonoidHom.mk'
    (fun z => ⟨σ • z.val, hc σ z⟩) (fun x y => Subtype.ext (smul_mul' σ x.val y.val))
  have stable (σ : Gal F) : differences A ≤ (differences A).comap (f σ) := by
    rintro z ⟨x, hx⟩
    change x.val / A.T.twist x.val = z.val at hx
    refine ⟨f σ x, ?_⟩
    change (σ • x.val) / A.T.twist (σ • x.val) = σ • z.val
    have ht : σ • A.T.twist x.val = A.T.twist (σ • x.val) :=
      InnerFormTransport.smul_geomAut A.T.twistT σ x.val
    rw [← hx, div_eq_mul_inv, div_eq_mul_inv, smul_mul', smul_inv', ht]
  let g (σ : Gal F) := QuotientGroup.map (differences A) (differences A) (f σ) (stable σ)
  have g1 (e : Origin A) : g 1 e = e := by
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective e
    exact congrArg QuotientGroup.mk (show f 1 x = x from Subtype.ext (one_smul (Gal F) x.val))
  have gm (σ τ : Gal F) (e : Origin A) : g (σ * τ) e = g σ (g τ e) := by
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective e
    exact congrArg QuotientGroup.mk (show f (σ * τ) x = f σ (f τ x) from
      Subtype.ext (mul_smul σ τ x.val))
  choose c h using fun σ => centreLift A (D.z_central σ)
  let k (σ : Gal F) : Origin A := QuotientGroup.mk (c σ)
  have hk (σ τ : Gal F) : k (σ * τ) = k σ * g σ (k τ) := by
    symm
    change (QuotientGroup.mk (c σ * f σ (c τ)) : Origin A) = QuotientGroup.mk (c (σ * τ))
    apply QuotientGroup.eq_iff_div_mem.mpr
    obtain ⟨a, ha⟩ := centreLift A (D.defect_central σ τ)
    refine ⟨a, ?_⟩
    change a.val / A.T.twist a.val = (c σ).val * (σ • (c τ).val) / (c (σ * τ)).val
    apply A.geometric.1
    rw [div_eq_mul_inv, div_eq_mul_inv, map_mul, map_inv, A.geometric.2.2.1, ha,
      map_mul, map_mul, map_inv, A.T.incl_smul, h, h, h]
    exact (D.defect_eq σ τ).symm
  obtain ⟨b, hb⟩ := translated g g1 gm k hk
  refine ⟨b, fun σ z => ⟨(c σ)⁻¹ * f σ z, ?_, hb σ _⟩⟩
  change A.T.incl ((c σ).val⁻¹ * (σ • z.val)) = _
  rw [map_mul, map_inv, h, A.T.incl_smul]

omit [NumberField F] in
private theorem onWeyl : ∃ g : Gal F →* MulAut A.T.weyl,
    ∀ σ w, (g σ w).val = A.T.gal σ * w.val * (A.T.gal σ)⁻¹ := by
  have stable (σ : Gal F) (w : A.T.weyl) :
      A.T.gal σ * w.val * (A.T.gal σ)⁻¹ ∈ A.T.weyl := by
    obtain ⟨n, hn⟩ := w.property
    exact ⟨_, hn.galois_conj σ⟩
  let : MulDistribMulAction (Gal F) A.T.weyl := {
    smul := fun σ w => ⟨_, stable σ w⟩
    one_smul := fun w => Subtype.ext (show A.T.gal 1 * w.val * (A.T.gal 1)⁻¹ = w.val by simp)
    mul_smul := fun σ τ w => Subtype.ext (show
      A.T.gal (σ * τ) * w.val * (A.T.gal (σ * τ))⁻¹ =
        A.T.gal σ * (A.T.gal τ * w.val * (A.T.gal τ)⁻¹) * (A.T.gal σ)⁻¹ by rw [map_mul]; group)
    smul_one := fun σ => Subtype.ext (show A.T.gal σ * 1 * (A.T.gal σ)⁻¹ = 1 by simp)
    smul_mul := fun σ w v => Subtype.ext (show
      A.T.gal σ * (w.val * v.val) * (A.T.gal σ)⁻¹ =
        A.T.gal σ * w.val * (A.T.gal σ)⁻¹ * (A.T.gal σ * v.val * (A.T.gal σ)⁻¹) by group) }
  exact ⟨MulDistribMulAction.toMulAut _ _, fun _ _ => rfl⟩

theorem parameterCoordinates : ParameterCoordinatesStatement := by
  intro F _ _ L G θ A D
  obtain ⟨p, hp, onto, fibres⟩ := presentation A
  obtain ⟨o, ho⟩ := onOrigins A D
  obtain ⟨g, hg⟩ := onWeyl A
  obtain ⟨b, hb⟩ : ∃ b : Gal F →* Equiv.Perm A.T.Target,
      ∀ σ x, b σ x = (A.T.centralTwist D σ)⁻¹ * (σ • x) :=
    translated (fun σ => (A.T.gal σ).toMonoidHom) (one_smul (Gal F))
      (fun σ τ x => mul_smul σ τ x) _ (A.T.centralTwist_cocycle D A.geometric)
  obtain ⟨fin, he, hz, hw⟩ := parameterRoots A
  have h (a : A.T.OrbitRoot) : ∃ w : A.T.weyl, A.T.Reflects a.endoPair w.val := by
    obtain ⟨w, hw, ha⟩ := he a
    exact ⟨⟨w, hw⟩, ha⟩
  choose r hr using h
  let norm (a : A.T.OrbitRoot) := (GeometricRoot.evHom a.normRoot).comp A.T.conorm
  let central (m : A.T.Target) :=
    (Subgroup.closure (A.T.signedReflections m)).comap A.T.weyl.subtype
  have iff_local (q : Geom L.group) (m : A.T.Target) (hq : A.T.Represents q m) (w : A.T.weyl) :
      w ∈ central m ↔ w.val ∈ A.localWeyl q := by
    rw [hw q m hq]
    rfl
  refine ⟨{
    present := p
    present_mk := hp
    onto := onto
    fibres := fibres
    origin := o
    origin_mk := ho
    gal := g
    gal_apply := hg
    base := b
    base_apply := hb
    base_present := ?_
    compatible := ?_
    finiteRoot := fin
    norm := norm
    norm_apply := fun _ _ => rfl
    reflection := r
    reflects := hr
    central := central
    central_iff := iff_local
    generated := ?_
    conjugate := ?_ }⟩
  · intro σ t e
    obtain ⟨z, rfl⟩ := QuotientGroup.mk_surjective e
    obtain ⟨u, hu, he⟩ := ho σ z
    obtain ⟨x, hx, hq⟩ := A.T.centralTwist_represents D A.geometric σ
    have hu' : u.val = x⁻¹ * (σ • z.val) := by
      apply A.geometric.1
      rw [hu, map_mul, map_inv, hx, A.T.incl_smul]
    rw [hb, hp, he, hp, hu', ← hq, ← A.T.conorm_smul, ← map_inv, ← map_mul,
      smul_mul', mul_left_comm]
  · intro σ w m
    have hfix : (g σ w).val (A.T.centralTwist D σ) = A.T.centralTwist D σ := by
      obtain ⟨_, hn⟩ := (g σ w).property
      exact hn.centralTwist D A.geometric A.geometric σ
    rw [hb, hb, map_mul, map_inv, hfix, hg]
    change _ = _ * A.T.gal σ (w.val ((A.T.gal σ).symm (A.T.gal σ m)))
    rw [MulEquiv.symm_apply_apply]
    rfl
  · intro t e
    obtain ⟨z, rfl⟩ := QuotientGroup.mk_surjective e
    let I := {a : A.T.OrbitRoot | (¬ a.toRoot.Long ∧ norm a t = 1) ∨
      (a.toRoot.Long ∧ norm a t = -1)}
    have active (a : A.T.OrbitRoot) : a.active (p t (QuotientGroup.mk z)) ↔ a ∈ I := by
      unfold EndoscopicTorus.OrbitRoot.active
      rw [hp, map_mul, GeometricRoot.ev_mul, hz a z.val z.property, mul_one]
      by_cases hl : a.toRoot.Long <;> simp [I, hl] <;> rfl
    have gen : A.T.signedReflections (p t (QuotientGroup.mk z)) =
        A.T.weyl.subtype '' (r '' I) := by
      ext w
      constructor
      · rintro ⟨a, ha, hwa⟩
        exact ⟨r a, ⟨a, (active a).mp ha, rfl⟩,
          MulEquiv.ext fun x => (hr a x).trans (hwa x).symm⟩
      · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
        exact ⟨a, (active a).mpr ha, hr a⟩
    unfold central
    rw [gen, ← MonoidHom.map_closure, Subgroup.comap_map_eq_self_of_injective
      A.T.weyl.subtype_injective]
  · intro m w a ha
    obtain ⟨q, hq⟩ := A.has_representative m
    obtain ⟨q', hq'⟩ := A.has_representative (w.val m)
    obtain ⟨n, hn, hqeq⟩ := A.lift hq hq' w.property rfl
    have hi := MW.Neutral.conjugation (z := 1) (Subgroup.one_mem _)
      (hqeq.trans (one_mul q').symm)
    exact (iff_local q' _ hq' _).mpr (hi.conj_local hn ((iff_local q _ hq a).mp ha))

end Langlands.Stabilization.Descent.PrenormParameters
