import Langlands.Stabilization.Conventions.TwistedGroupStatement

/-! # Proof of the dictionary of twisted groups and twisted spaces -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Stabilization.Conventions

open Langlands.Endoscopy Langlands.Endoscopy.Parameter Langlands.Endoscopy.Generic
open SemidirectProduct

universe u v w

section Points

variable {G : Type u} [Group G]

/-- `ad δ` is the automorphism `φ` as soon as `δ g = φ(g) δ` for all `g`. -/
theorem ad_eq_of {X : Type v} (B : TwistedSpace G X) (δ : X) (φ : G ≃* G)
    (h : ∀ g, B.right δ g = B.left (φ g) δ) : B.ad δ = φ := by
  ext g
  apply (B.chart δ).injective
  change B.left (B.ad δ g) δ = B.left (φ g) δ
  rw [← TwistedSpace.right_eq_left_ad, h]

theorem ad_iso {X : Type v} {Y : Type w} {B : TwistedSpace G X} {C : TwistedSpace G Y}
    (e : TwistedSpaceIso B C) (p : X) : C.ad (e.toEquiv p) = B.ad p := by
  apply ad_eq_of
  intro g
  rw [← e.map_right, ← e.map_left, ← TwistedSpace.right_eq_left_ad]

theorem ofAut_ad (θ : G ≃* G) (g : G) :
    (TwistedSpace.ofAut θ).ad g = θ.trans (MulAut.conj g) := by
  apply ad_eq_of
  intro h
  change g * θ h = (θ.trans (MulAut.conj g)) h * g
  simp only [MulEquiv.trans_apply, MulAut.conj_apply, inv_mul_cancel_right]

/-- Equal automorphisms give isomorphic models. -/
def ofAutCongr {θ θ' : G ≃* G} (h : θ = θ') :
    TwistedSpaceIso (TwistedSpace.ofAut θ) (TwistedSpace.ofAut θ') := by
  subst h
  exact TwistedSpaceIso.refl _

/-- Right multiplication by `c⁻¹` identifies the models `G ⋊ θ` and `G ⋊ Int(c) θ`. -/
def ofAutConj (θ : G ≃* G) (c : G) :
    TwistedSpaceIso (TwistedSpace.ofAut θ) (TwistedSpace.ofAut (θ.trans (MulAut.conj c))) where
  toEquiv := Equiv.mulRight c⁻¹
  map_left g p := mul_assoc g p c⁻¹
  map_right p g := by
    change p * θ g * c⁻¹ = p * c⁻¹ * (θ.trans (MulAut.conj c)) g
    simp only [MulEquiv.trans_apply, MulAut.conj_apply]
    group

theorem arthur_ad (θ : G ≃* G) (g : G) :
    (arthurTwistedGroup θ).ad (arthurMk θ g) = θ.trans (MulAut.conj g) := by
  rw [← ad_iso (arthurIso θ) (arthurMk θ g)]
  exact ofAut_ad θ g

theorem arthur_ad_point (θ : G ≃* G) : (arthurTwistedGroup θ).ad (arthurPoint θ) = θ := by
  rw [arthurPoint, arthur_ad]
  ext h
  simp

theorem mwToArthur {X : Type v} (B : TwistedSpace G X) (δ : X) :
    ∃ e : TwistedSpaceIso B (arthurTwistedGroup (B.ad δ)),
      e.toEquiv δ = arthurPoint (B.ad δ) := by
  refine ⟨(chartIso B δ).symm.trans (arthurIso (B.ad δ)).symm, ?_⟩
  change (arthurCoord (B.ad δ)).symm ((B.chart δ).symm δ) = arthurMk (B.ad δ) 1
  rw [(B.chart δ).symm_apply_eq.mpr (B.one_left δ).symm]
  rfl

theorem arthurClassification (θ θ' : G ≃* G) :
    Nonempty (TwistedSpaceIso (arthurTwistedGroup θ) (arthurTwistedGroup θ')) ↔
      ∃ c : G, θ' = θ.trans (MulAut.conj c) := by
  constructor
  · rintro ⟨e⟩
    set c := arthurCoord θ' (e.toEquiv (arthurPoint θ))
    have hq : e.toEquiv (arthurPoint θ) = arthurMk θ' c :=
      ((arthurCoord θ').symm_apply_apply _).symm
    have hθ : θ'.trans (MulAut.conj c) = θ := by
      rw [← arthur_ad, ← hq, ad_iso, arthur_ad_point]
    refine ⟨c⁻¹, ?_⟩
    rw [← hθ]
    ext h
    simp only [MulEquiv.trans_apply, MulAut.conj_apply]
    group
  · rintro ⟨c, rfl⟩
    exact ⟨(arthurIso θ).trans ((ofAutConj θ c).trans (arthurIso _).symm)⟩

theorem innerTwist {X : Type v} (B : TwistedSpace G X) :
    (∃ (δ : X) (c : G), B.ad δ = MulAut.conj c) ↔
      Nonempty (TwistedSpaceIso B (TwistedSpace.ordinary G)) := by
  constructor
  · rintro ⟨δ, c, h⟩
    have h' : B.ad δ = (MulEquiv.refl G).trans (MulAut.conj c) := by
      rw [h]
      rfl
    exact ⟨((chartIso B δ).symm.trans (ofAutCongr h')).trans (ofAutConj _ c).symm⟩
  · rintro ⟨e⟩
    obtain ⟨δ⟩ := B.nonempty
    refine ⟨δ, e.toEquiv δ, ?_⟩
    rw [← ad_iso e δ]
    exact ofAut_ad (MulEquiv.refl G) (e.toEquiv δ)

theorem transport_ad {H : Type w} [Group H] (ψ : G ≃* H) {X : Type v} (B : TwistedSpace G X)
    (p : X) : (transport ψ B).ad p = (ψ.symm.trans (B.ad p)).trans ψ := by
  apply ad_eq_of
  intro h
  change B.right p (ψ.symm h) = B.left (ψ.symm (((ψ.symm.trans (B.ad p)).trans ψ) h)) p
  simp only [MulEquiv.trans_apply, MulEquiv.symm_apply_apply]
  exact TwistedSpace.right_eq_left_ad B p _

end Points

section Dual

variable {W : Type u} [Group W]

theorem arthurDual (L : Data.TwistedMatrixLGroup W) (a : W → ComplexGL L.n)
    (ha : ∀ w, a w ∈ Data.center L.toMatrixLGroup) (s : ComplexGL L.n) (hs : s ∈ L.dual)
    (y : ComplexGL L.n × W) :
    ArthurCentralizes L a s y ↔
      (s * L.twist, (1 : W)) * y * (s * L.twist, (1 : W))⁻¹ = (a y.2, (1 : W)) * y := by
  have hc : s * a y.2 = a y.2 * s := Subgroup.mem_centralizer_iff.mp (ha y.2).2 s hs
  have hc' : s * (a y.2)⁻¹ = (a y.2)⁻¹ * s := (Commute.inv_right hc).eq
  have key : s * ((a y.2)⁻¹ * (L.twist * y.1 * L.twist⁻¹)) * s⁻¹ =
      (a y.2)⁻¹ * (s * L.twist * y.1 * (s * L.twist)⁻¹) := by
    rw [← mul_assoc s, hc']
    group
  rw [ArthurCentralizes, arthurLTheta, Prod.ext_iff, Prod.ext_iff]
  simp only [Prod.fst_mul, Prod.snd_mul, Prod.fst_inv, Prod.snd_inv, one_mul, mul_one,
    inv_one, and_true]
  rw [key, inv_mul_eq_iff_eq_mul]

end Dual

theorem twistedGroupDictionary : TwistedGroupDictionary.{u, v, w} := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro G _ θ x₁ x₂
    constructor
    · ext
      · simp [arthurMk, arthurGenerator, map_mul]
      · simp [arthurMk]
    · ext
      · simp [arthurMk, arthurGenerator]
      · simp [arthurMk]
  · intro G _ θ g
    exact ⟨arthur_ad θ g, arthur_ad_point θ⟩
  · intro G _ X Y B C e p
    exact ad_iso e p
  · intro G _ X B δ δ'
    obtain ⟨c, hc⟩ := (B.left_bijective δ).2 δ'
    have hc' : B.left c δ = δ' := hc
    subst hc'
    exact ⟨c, TwistedSpace.ad_left B δ c⟩
  · intro G _ X B δ
    exact mwToArthur B δ
  · intro G _ θ θ'
    exact arthurClassification θ θ'
  · intro G _ X B
    exact innerTwist B
  · intro G _ H _ ψ
    refine ⟨fun X B p => transport_ad ψ B p, fun θ g => ?_⟩
    have h : (transport ψ (arthurTwistedGroup θ)).ad (arthurPoint θ) =
        (ψ.symm.trans θ).trans ψ := by
      rw [transport_ad, arthur_ad_point]
    exact ⟨(((chartIso _ (arthurPoint θ)).symm.trans (ofAutCongr h)).trans
      (ofAutConj _ g)).trans (arthurIso _).symm⟩
  · intro G _
    refine ⟨arthurIso (MulEquiv.refl G), fun g => rfl, arthur_ad_point _, ?_⟩
    change (TwistedSpace.ofAut (MulEquiv.refl G)).ad 1 = MulEquiv.refl G
    rw [ofAut_ad]
    ext h
    simp
  · intro W _ L a ha s hs
    refine ⟨fun y => arthurDual L a ha s hs y, fun h1 g => ?_⟩
    rw [arthurDual L a ha s hs]
    simp only [h1, Prod.ext_iff, Prod.fst_mul, Prod.snd_mul, Prod.fst_inv, Prod.snd_inv,
      one_mul, mul_one, inv_one, and_true]
    exact mul_inv_eq_iff_eq_mul
  · intro W _ _ L a D
    refine ⟨D.s_mem, fun y hy => ?_⟩
    rw [arthurDual L D.cocycle D.isCocycle.2.1 _ D.s_mem, inv_mul_cancel_right]
    exact D.conj y hy
  · intro W _ L s y
    show (s, (1 : W)) * (((1 : ComplexGL L.n)⁻¹, (1 : W)) *
        (((1 : ComplexGL L.n), (1 : W)) * y * ((1 : ComplexGL L.n), (1 : W))⁻¹)) *
        (s, (1 : W))⁻¹ = y ↔ _
    rw [inv_one, ← Prod.one_eq_mk, one_mul, one_mul, inv_one, mul_one, mul_inv_eq_iff_eq_mul]

end Langlands.Stabilization.Conventions
