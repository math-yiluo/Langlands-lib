import Langlands.Endoscopy.TransferFactor.AdelicIndependenceStatement

/-! # Invariance and normalization of the ordinary adelic factor -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj TensorProduct
open Langlands.Stabilization.Elliptic Langlands.Endoscopy.LocalDuality
open Langlands.GroupScheme Langlands.Global Langlands.Endoscopy.Data

namespace Langlands.Endoscopy.TransferFactor.Global

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe v w

set_option maxHeartbeats 1600000 in
theorem adelicIndependence : AdelicIndependenceStatement.{v,w} := by
  intro dual nat vanishes orbit F _ _ G G₀ H _ _ _ _ W _ _ Wv _ _ p E hE
  have cmp := orbit p hE.twist
  have image : ∀ {γH δ δ'}, IsAdelicImage p E γH δ → IsConj δ δ' →
      IsAdelicImage p E γH δ' := by
    rintro γH δ δ' ⟨c, hc, h⟩ hconj
    obtain ⟨x, rfl⟩ := isConj_iff.mp hconj
    exact ⟨c, hc, (cmp _ _ (hE.orbit c hc)).2.2.1 δ x h⟩
  have compare : ∀ {γH γH' δ δ' v v'}, Stable γH γH' → IsConj δ δ' →
      HasDValue p E γH δ v → HasDValue p E γH' δ' v' → v' = v := by
    rintro γH γH' δ δ' z z' hs hconj ⟨c, e, hc, he, y, κ, hy, hκ, hv⟩
      ⟨c', e', hc', he', y', κ', hy', hκ', hv'⟩
    obtain ⟨x, rfl⟩ := isConj_iff.mp hconj
    obtain ⟨r, hr⟩ := hE.transport c c' hc hc' hs e e' he he' κ κ' hκ hκ'
    obtain ⟨l, hl⟩ := hE.liftable c' hc' e' he'
    have hkl : l.val = κ' := Subtype.ext (hl.trans hκ'.symm)
    have hm := (cmp _ _ (hE.orbit c hc)).2.2.2.2 _ _ (hE.orbit c' hc') r δ y hy
    have hdiff := (cmp _ _ (hE.orbit c' hc')).2.2.2.1 δ x _ _ hm hy'
    have h1 := vanishes _ p.quasiSplit.isConnectedReductive _ hdiff l
    rw [hkl] at h1
    have hval := nat r.e.hom (p.choice c.a).scPreimage_isTorus
      (p.choice c'.a).scPreimage_isTorus κ' κ hr y z hv
    obtain ⟨u, hu, -⟩ := (dual F (p.choice c'.a).scTorus (p.choice c'.a).scPreimage_isTorus).2
    have hprod := (hu _ _ _).2 h1
    rw [map_mul, map_inv, MonoidHom.mul_apply, MonoidHom.inv_apply,
      (hu _ _ _).2 hv', (hu _ _ _).2 hval] at hprod
    exact mul_inv_eq_one.mp hprod
  have unique : ∀ γH δ, IsAdelicImage p E γH δ → ∃! z, HasDValue p E γH δ z := by
    rintro γH δ ⟨c, hc, h⟩
    obtain ⟨y, hy⟩ := (cmp _ _ (hE.orbit c hc)).1 δ h
    obtain ⟨e, he⟩ := hE.dual c hc
    obtain ⟨κ, hκ⟩ := hE.liftable c hc e he
    obtain ⟨u, hu, -⟩ := (dual F (p.choice c.a).scTorus (p.choice c.a).scPreimage_isTorus).2
    have hz : HasDValue p E γH δ (u y (component _ κ.val)) :=
      ⟨c, e, hc, he, y, κ.val, hy, hκ, (hu _ _ _).1 rfl⟩
    exact ⟨_, hz, fun _ hv => compare (IsConj.refl _) (IsConj.refl _) hz hv⟩
  have eqD : ∀ {γH γH' δ δ'}, Stable γH γH' → IsConj δ δ' →
      IsAdelicImage p E γH δ → IsAdelicImage p E γH' δ' → d p E γH δ = d p E γH' δ' := by
    intro γH γH' δ δ' hs hconj h h'
    obtain ⟨v, hv⟩ := (unique _ _ h).exists
    obtain ⟨v', hv'⟩ := (unique _ _ h').exists
    rw [d_eq _ _ _ _ (unique _ _ h) hv, d_eq _ _ _ _ (unique _ _ h') hv', compare hs hconj hv hv']
  have eqA : ∀ {γH γH' δ δ'}, d p E γH δ = d p E γH' δ' →
      deltaA p E γH δ = deltaA p E γH' δ' := by
    intro γH γH' δ δ' hd
    unfold deltaA deltaWith
    rw [hd]
  have conjD : ∀ γH δ δ', IsConj δ δ' → d p E γH δ = d p E γH δ' := by
    intro γH δ δ' hconj
    by_cases h : IsAdelicImage p E γH δ
    · exact eqD (IsConj.refl _) hconj h (image h hconj)
    · rw [d_of_not_image _ _ _ _ h, d_of_not_image _ _ _ _ (fun h' => h (image h' hconj.symm))]
  have ref : ∀ r : Reference p E, d p E r.γH (diagonal F G r.γG) = 1 := by
    intro r
    obtain ⟨c, hc, h⟩ := r.image
    obtain ⟨e, he⟩ := hE.dual c hc
    obtain ⟨κ, hκ⟩ := hE.liftable c hc e he
    obtain ⟨u, hu, -⟩ := (dual F (p.choice c.a).scTorus (p.choice c.a).scPreimage_isTorus).2
    have hz : HasDValue p E r.γH (diagonal F G r.γG) 1 :=
      ⟨c, e, hc, he, 1, κ.val, (cmp _ _ (hE.orbit c hc)).2.1 r.γG h, hκ,
        (hu _ _ _).1 (by rw [map_one, MonoidHom.one_apply])⟩
    exact (d_eq _ _ _ _ (unique _ _ r.image) hz).trans Units.val_one
  have aux : ∀ (r : Reference p E) γH δ, deltaA p E γH δ = deltaWith p E r γH δ := by
    intro r γH δ
    rw [deltaA, dite_eq_left (show Nonempty (Reference p E) from ⟨r⟩)]
    unfold deltaWith
    rw [ref, ref]
  refine ⟨unique, ?_, ?_, ref, aux, ?_⟩
  · intro γH γH' δ hs h h'
    have hd := eqD hs (IsConj.refl _) h h'
    exact ⟨hd, eqA hd⟩
  · intro γH δ δ' hx
    exact ⟨conjD _ _ _ hx, eqA (conjD _ _ _ hx)⟩
  · rintro γH δ h ⟨x, δ₀, hx⟩
    have hconj := isConj_iff.mpr ⟨x, hx⟩
    let r : Reference p E := ⟨γH, δ₀, image h hconj⟩
    have hd : d p E γH δ = 1 := (conjD _ _ _ hconj).trans (ref r)
    rw [aux r, deltaWith, ref, hd, div_one]

end Langlands.Endoscopy.TransferFactor.Global
