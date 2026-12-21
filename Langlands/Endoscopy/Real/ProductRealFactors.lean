import Langlands.Endoscopy.Real.ProductRealProjection

/-! # Real standard factors with separated angular exponents -/

noncomputable section
set_option autoImplicit false
open scoped Classical Matrix

namespace Langlands.Endoscopy.Real.ProductGlobalization

open Parameter Parameter.GlobalGL Weil.Archimedean _root_.Matrix CM Blocks Cartan

universe u
variable {s : Shape} {k : s.I → ℕ} {D : RealData.{u} s} {x : RealSum} {n : ℕ}
  {α : LRep .archimedean RealWeil (2 * (s.NS / 2))} {β : LRep .archimedean RealWeil n}

/-- Representatives in the real standard image with odd angular exponents on the
symplectic side and even angular exponents on the orthogonal side. -/
structure AngularFactors (s : Shape) (x : RealSum)
    (α : LRep .archimedean RealWeil (2 * (s.NS / 2))) {n : ℕ}
    (β : LRep .archimedean RealWeil n) : Prop where
  left : ForOddSO (s.NS / 2) α.val
  right : HasParity (.untwisted _) β.val 1
  odd : ∀ z, weilCircleTrace α (-z) = -weilCircleTrace α z
  even : ∀ z, weilCircleTrace β (-z) = weilCircleTrace β z
  image : (Even s.NO ∧ n = 2 * (s.NO / 2) ∧ GeneralLinearGroup.det.comp β.val = realMark s.eta ∧
      Presents s x α β 1) ∨
    (Odd s.NO ∧ n = 2 * (s.NO / 2) + 1 ∧ GeneralLinearGroup.det.comp β.val = 1 ∧
      Presents s x α β (realMark s.eta))

namespace AngularFactors

theorem standardImage (h : AngularFactors s x α β) : StandardImage s (realMark s.eta) x := by
  refine ⟨α,h.left,?_⟩
  rcases h.image with ⟨he,rfl,hd,hp⟩ | ⟨ho,rfl,hd,hp⟩
  · exact .inl ⟨he,β,⟨h.right,hd⟩,hp⟩
  · exact .inr ⟨ho,β,⟨h.right,hd⟩,hp⟩

theorem sumCircleTrace_eq (h : AngularFactors s x α β) :
    sumCircleTrace x = weilCircleTrace α + weilCircleTrace β := by
  rcases h.image with ⟨_,_,_,hp⟩ | ⟨_,_,_,hp⟩ <;> exact hp.sumCircleTrace_eq (fun _ => rfl)

theorem trace_eq (h : AngularFactors s x α β) :
    weilCircleTrace β = evenCircleTrace (sumCircleTrace x) := by
  rw [h.sumCircleTrace_eq, evenCircleTrace_add h.odd h.even]

theorem circleTrace_iff (h : AngularFactors s x α β) (hx : Discrete D x k) (e : Index s → ℤ) :
    circleTrace e = weilCircleTrace β ↔ SignedSpectrum x e := by
  rw [h.trace_eq, hx.evenCircleTrace_iff]

end AngularFactors

private theorem sides (hx : Discrete D x k) (q : Fin n ≃ OIndex s) :
    ∃ (α : LRep .archimedean RealWeil (2 * (s.NS / 2))) (β : LRep .archimedean RealWeil n),
      ForOddSO (s.NS / 2) α.val ∧ HasParity (.untwisted _) β.val 1 ∧
      (∀ z, weilCircleTrace α (-z) = -weilCircleTrace α z) ∧
      (∀ z, weilCircleTrace β (-z) = weilCircleTrace β z) ∧
      GeneralLinearGroup.det.comp β.val = realMark s.eta ∧ Presents s x α β 1 := by
  obtain ⟨α,β,ha,hb,hp⟩ := hx.assembled (enumerateS s) q
  have hd : GeneralLinearGroup.det.comp α.val = 1 := by
    apply MonoidHom.ext
    intro t
    rw [MonoidHom.comp_apply, ha.det, MonoidHom.one_apply]
    apply Finset.prod_eq_one
    intro i _
    rw [← MonoidHom.comp_apply, rowRep_det (hx.weights i.1), i.2, Kind.detSign, map_one,
      MonoidHom.one_apply]
  refine ⟨α,β,⟨ha.parity (.inr rfl) ?_,hd⟩,hb.parity (.inl rfl) ?_,ha.odd_circle hx,
    hb.even_circle hx,?_,hp⟩
  · intro i
    have he := rowRep_parity (hx.weights i.1)
    rw [ite_eq_left i.2] at he
    exact he
  · intro i
    have he := rowRep_parity (hx.weights i.1)
    rw [ite_eq_right i.2] at he
    exact he
  · apply MonoidHom.ext
    intro t
    have he := hp.det t
    rw [(weightModel_iff _ _ _).mp hx.weightModel, sumDet_realSum s k hx.weights,
      ← MonoidHom.comp_apply GeneralLinearGroup.det α.val, hd, MonoidHom.one_apply,
      one_pow, one_mul, one_mul] at he
    exact he.symm

theorem Discrete.angularFactors (hx : Discrete D x k) :
    ∃ (α : LRep .archimedean RealWeil (2 * (s.NS / 2))) (β : LRep .archimedean RealWeil s.NO),
      AngularFactors s x α β := by
  rcases Nat.even_or_odd s.NO with he | ho
  · have hn : 2 * (s.NO / 2) = s.NO := by have := he.two_dvd; omega
    suffices ∃ (α : LRep .archimedean RealWeil (2 * (s.NS / 2)))
        (β : LRep .archimedean RealWeil (2 * (s.NO / 2))), AngularFactors s x α β from
      hn ▸ this
    obtain ⟨α,β,ha,hb,h₁,h₂,hd,hp⟩ := sides hx (enumerateEven he)
    exact ⟨α,β,ha,hb,h₁,h₂,.inl ⟨he,rfl,hd,hp⟩⟩
  · have hn : 2 * (s.NO / 2) + 1 = s.NO := by obtain ⟨a,ha⟩ := ho; omega
    suffices ∃ (α : LRep .archimedean RealWeil (2 * (s.NS / 2)))
        (β : LRep .archimedean RealWeil (2 * (s.NO / 2) + 1)), AngularFactors s x α β from
      hn ▸ this
    obtain ⟨α,β,ha,hb,h₁,h₂,hd,hp⟩ := sides hx (enumerateOdd ho)
    obtain ⟨⟨hbt,hdt⟩,hpt⟩ := realOddTwist hb hd hp
    refine ⟨α,_,ha,hbt,h₁,?_,.inr ⟨ho,rfl,hdt,hpt⟩⟩
    rw [weilCircleTrace_twist]
    exact h₂

end Langlands.Endoscopy.Real.ProductGlobalization
