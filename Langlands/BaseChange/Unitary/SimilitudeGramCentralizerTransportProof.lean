import Langlands.BaseChange.Unitary.SimilitudeGramCentralizerTransport

/-! # Centralizers in Gram coordinates -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

open Langlands.Shimura Langlands.TraceFormula

namespace Langlands.BaseChange.Unitary

section Conjugation

variable {G : Type} [Group G]

private theorem transport_commutativity (e : G ≃* G) {a n : G} (he : e a = n)
    (hc : ∀ b c, Commute b a → Commute c a → Commute b c) :
    ∀ b c, Commute b n → Commute c n → Commute b c := by
  intro b c hb hc'
  have ha : e.symm n = a := e.symm_apply_eq.mpr he.symm
  have h := hc _ _ (ha ▸ hb.map e.symm : Commute (e.symm b) a)
    (ha ▸ hc'.map e.symm : Commute (e.symm c) a)
  simpa only [MulEquiv.apply_symm_apply] using h.map e

private theorem twist_iff_fixed {W y z b : G} (T : G →* G)
    (h : Commute b (W * y * (T W)⁻¹)) (hz : z = W⁻¹ * b * W) :
    y * T z = z * y ↔ T b = b := by
  have hz' : W * z = b * W := by rw [hz, ← mul_assoc, mul_inv_cancel_left]
  have h1 : W * (y * T z) = W * y * (T W)⁻¹ * T b * T W := by
    rw [mul_assoc _ (T b), ← map_mul, ← hz', map_mul, mul_assoc (W * y),
      inv_mul_cancel_left, mul_assoc]
  have h2 : W * (z * y) = W * y * (T W)⁻¹ * b * T W := by
    rw [← h.eq, mul_assoc b, inv_mul_cancel_right, ← mul_assoc, hz', mul_assoc]
  rw [← mul_right_inj W, h1, h2, mul_left_inj, mul_right_inj]

end Conjugation

section Similitudes

variable {R A : Type} [CommRing R] [Ring A] [Algebra R A] (s : AlgebraInvolution R A)

private theorem sim_commute_iff (p q : s.similitudes) :
    Commute p q ↔ Commute (s.underlyingUnit p) (s.underlyingUnit q) := by
  refine ⟨fun h => h.map s.underlyingUnit, fun h => ?_⟩
  apply Subtype.ext
  apply Prod.ext
  · change s.underlyingUnit (p * q) = s.underlyingUnit (q * p)
    rw [map_mul, map_mul, h.eq]
  · change s.multiplier (p * q) = s.multiplier (q * p)
    rw [map_mul, map_mul, mul_comm]

private theorem exists_centralizing_conjugate {g n : s.similitudes} {W : Aˣ}
    (hc : ∀ b c, Commute b (s.underlyingUnit g) → Commute c (s.underlyingUnit g) → Commute b c)
    (hw : W⁻¹ * s.underlyingUnit g * W = s.underlyingUnit n)
    (hm : s.multiplier n = s.multiplier g) (p : s.similitudes) (hp : Commute p g) :
    ∃ z : s.similitudes, Commute z n ∧
      s.underlyingUnit z = W⁻¹ * s.underlyingUnit p * W ∧ s.multiplier z = s.multiplier p := by
  obtain ⟨hg, _⟩ := SimilitudeTorus.exists_gram_conjugate s hw hm
  have hu := hp.map s.underlyingUnit
  refine ⟨s.conjugateByWithGram p W (hc _ _ hg hu), ?_, rfl, rfl⟩
  apply (sim_commute_iff s _ _).mpr
  rw [s.underlyingUnit_conjugateByWithGram, ← hw]
  simpa only [MulAut.conj_apply, inv_inv] using hu.map (MulAut.conj W⁻¹)

private theorem twisted_mem_iff_fixed (θ : s.similitudes →* s.similitudes)
    (T : Aˣ →* Aˣ) (S : Rˣ →* Rˣ)
    (hu : ∀ z, s.underlyingUnit (θ z) = T (s.underlyingUnit z))
    (hm : ∀ z, s.multiplier (θ z) = S (s.multiplier z))
    {p y z : s.similitudes} {W : Aˣ}
    (hc : Commute (s.underlyingUnit p) (W * s.underlyingUnit y * (T W)⁻¹))
    (hz : s.underlyingUnit z = W⁻¹ * s.underlyingUnit p * W)
    (hz' : s.multiplier z = s.multiplier p) :
    z ∈ twistedCentralizer θ y ↔ θ p = p := by
  rw [mem_twistedCentralizer, mul_assoc, inv_mul_eq_iff_eq_mul]
  have he (v w : s.similitudes) : v = w ↔
      s.underlyingUnit v = s.underlyingUnit w ∧ s.multiplier v = s.multiplier w :=
    ⟨fun h => by rw [h]; exact ⟨rfl, rfl⟩, fun h => Subtype.ext (Prod.ext h.1 h.2)⟩
  rw [he, he (θ p), map_mul, map_mul, hu, twist_iff_fixed T hc hz, map_mul, map_mul, hm,
    hz', mul_comm (s.multiplier p), mul_right_inj, hu, hm]

end Similitudes

/-- Conjugate the ordinary centralizer and restrict to the fixed subgroup. -/
theorem similitudeGramCentralizerTransport : SimilitudeGramCentralizerTransport := by
  intro R A X _ _ _ _ s i θ T S l hi hfix hu hm hθ x y W a n hc hw hn
  let u := s.underlyingUnit
  let m := s.multiplier
  have hix (p : X) : θ (i p) = i p := (hfix _).mpr ⟨p, rfl⟩
  have hw' : W * u n = a * W := by rw [← hw, ← mul_assoc, mul_inv_cancel_left]
  have ht : T W * T (u n) = a * T W := by
    have ha : T a = a := (hu (i x)).symm.trans (congrArg u (hix x))
    rw [← map_mul, hw', map_mul, ha]
  have hr : (u y)⁻¹ * u n * u y = T (u n) := by
    rw [mul_assoc, inv_mul_eq_iff_eq_mul, ← hu, ← map_mul, ← map_mul]
    exact congrArg u (similitudeOrderedNorm_rotate (T := θ) (hθ y)).symm
  have hy := commute_of_norm_conjugator hw' ht hr
  have mem (p z : s.similitudes) (hp : Commute p (i x))
      (hz : u z = W⁻¹ * u p * W) (hmz : m z = m p) :
      z ∈ twistedCentralizer θ y ↔ θ p = p :=
    twisted_mem_iff_fixed s θ T S hu hm (hc _ _ (hp.map u) hy) hz hmz
  have ord (p : X) : p ∈ twistedCentralizer (MonoidHom.id _) x ↔ Commute p x := by
    rw [twistedCentralizer_id, Subgroup.mem_centralizer_singleton_iff]
    rfl
  have exists_z (p : twistedCentralizer (MonoidHom.id _) x) :
      ∃ z : twistedCentralizer θ y, u z.val = W⁻¹ * u (i p.val) * W ∧ m z.val = m (i p.val) := by
    have hp := ((ord _).mp p.property).map i
    obtain ⟨z, _, hz, hmz⟩ := exists_centralizing_conjugate s hc hw hn _ hp
    exact ⟨⟨z, (mem _ _ hp hz hmz).mpr (hix p.val)⟩, hz, hmz⟩
  choose f hf hmf using exists_z
  let F : twistedCentralizer (MonoidHom.id _) x →* twistedCentralizer θ y :=
    { toFun := f
      map_one' := by
        apply Subtype.ext
        apply Subtype.ext
        apply Prod.ext
        · change u (f 1).val = u 1
          rw [hf, Subgroup.coe_one, map_one, map_one, mul_one, inv_mul_cancel]
        · change m (f 1).val = m 1
          rw [hmf, Subgroup.coe_one, map_one]
      map_mul' := by
        intro p q
        apply Subtype.ext
        apply Subtype.ext
        apply Prod.ext
        · change u (f (p * q)).val = u ((f p).val * (f q).val)
          rw [hf, Subgroup.coe_mul, map_mul, map_mul, map_mul, hf, hf]
          group
        · change m (f (p * q)).val = m ((f p).val * (f q).val)
          rw [hmf, Subgroup.coe_mul, map_mul, map_mul, map_mul, hmf, hmf] }
  have hinj : Function.Injective F := by
    intro p q h
    apply Subtype.ext
    apply hi
    apply Subtype.ext
    apply Prod.ext
    · have h' : u (f p).val = u (f q).val := congrArg (fun z : twistedCentralizer θ y => u z.val) h
      rwa [hf, hf, mul_left_inj, mul_right_inj] at h'
    · have h' : m (f p).val = m (f q).val := congrArg (fun z : twistedCentralizer θ y => m z.val) h
      rwa [hmf, hmf] at h'
  have hsurj : Function.Surjective F := by
    intro z
    have hcn := transport_commutativity (MulAut.conj W⁻¹) (a := a) (n := u n)
      (by rw [MulAut.conj_apply, inv_inv]; exact hw) hc
    have hrev : (W⁻¹)⁻¹ * u n * W⁻¹ = u (i x) := by
      rw [inv_inv, hw', mul_inv_cancel_right]
    have hz : Commute z.val n := commute_orderedNorm_of_mem_twistedCentralizer θ l hθ z.property
    obtain ⟨p, hp, hup, hmp⟩ := exists_centralizing_conjugate s hcn hrev hn.symm _ hz
    have hzp : u z.val = W⁻¹ * u p * W := by
      rw [hup, inv_inv, mul_assoc _ _ W, inv_mul_cancel_right, inv_mul_cancel_left]
    obtain ⟨q, rfl⟩ := (hfix p).mp ((mem p _ hp hzp hmp.symm).mp z.property)
    have hq : Commute q x := hi (by rw [map_mul, map_mul]; exact hp.eq)
    let r : twistedCentralizer (MonoidHom.id _) x := ⟨q, (ord q).mpr hq⟩
    exact ⟨r, Subtype.ext (Subtype.ext (Prod.ext ((hf r).trans hzp.symm) ((hmf r).trans hmp)))⟩
  exact ⟨MulEquiv.ofBijective F ⟨hinj, hsurj⟩, fun p => ⟨hf p, hmf p⟩⟩

end Langlands.BaseChange.Unitary
