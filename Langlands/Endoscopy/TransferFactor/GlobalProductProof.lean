import Langlands.Endoscopy.TransferFactor.GlobalProductStatement

/-! # From the four products and the relative pairing to LS Corollary 6.4.B -/

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.Stabilization.Elliptic Langlands.GroupScheme Langlands.Global
open Langlands.Endoscopy.LocalDuality

namespace Langlands.Endoscopy.TransferFactor.Global

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u

section Products
variable {α M N : Type*} [CommMonoid M] [CommMonoid N]

theorem HasFiniteProduct.map {f : α → M} {x : M} (hf : HasFiniteProduct f x)
    (g : M →* N) : HasFiniteProduct (fun v => g (f v)) (g x) :=
  ⟨hf.1.comp g.map_one, (g.map_finprod hf.1).symm.trans (congrArg g hf.2)⟩

theorem HasFiniteProduct.mul {f g : α → M} {x y : M} (hf : HasFiniteProduct f x)
    (hg : HasFiniteProduct g y) : HasFiniteProduct (fun v => f v * g v) (x * y) :=
  ⟨hf.1.mul hg.1, (finprod_mul_distrib hf.1 hg.1).trans (congrArg₂ (· * ·) hf.2 hg.2)⟩

theorem HasFiniteProduct.div {f g : α → ℂ} {x y : ℂ} (hf : HasFiniteProduct f x)
    (hg : HasFiniteProduct g y) : HasFiniteProduct (fun v => f v / g v) (x / y) :=
  ⟨hf.1.div hg.1, (finprod_div_distrib hf.1 hg.1).trans (congrArg₂ (· / ·) hf.2 hg.2)⟩

end Products

/-- The four rational terms cancel and the localized pairing contributes the
reference value divided by the value on the given adelic class. -/
theorem globalProduct : GlobalProductStatement.{u} := by
  intro hTN hloc hnat hvan horbit hind hpair hroot htorus F _ _ G G₀ H _ _ _ _ W _ _ Wv _ _
    p _ _ E hreal
  obtain ⟨huniq, -, -, -, href, -⟩ := hind hTN hnat hvan horbit p E hreal
  have part : ∀ {i γH δ} (a : PairData p E i γH δ), HasFiniteProduct a.part 1 := by
    intro i γH δ a
    obtain ⟨L, _, _, _, _, b, A, χ, χv, -, hR, hRH, hsub, hpoint, hreg, ha, hχ, hv,
      hsecond, hfourth⟩ := a.roots
    obtain ⟨h₂, h₄⟩ := (hroot F L b _ _ _ _ _ A χ χv hR hRH hsub hpoint hreg ha hχ hv).2
    rw [← hsecond] at h₂
    rw [← hfourth] at h₄
    obtain ⟨P, hP⟩ := a.weil
    have h₁ := (htorus hTN hloc (F := F)).1 _ i _ _ a.splitting
    have h₃ := (htorus hTN hloc (F := F)).2 P _ _ hP
    have h := (((h₁.map (Units.coeHom ℂ)).mul h₂).mul (h₃.map (Units.coeHom ℂ))).mul
      (h₄.map Complex.ofRealHom.toMonoidHom)
    rw [map_one, map_one, one_mul, one_mul, one_mul] at h
    exact h
  have value : ∀ {i γH δ} (a : PairData p E i γH δ), ∃ z,
      HasAdelicTorusValue F (p.choice a.c.a).scTorus a.y a.κ z ∧ d p E γH δ = (z : ℂ) := by
    intro i γH δ a
    obtain ⟨e, he, -⟩ := (hTN F (p.choice a.c.a).scTorus (p.choice a.c.a).scPreimage_isTorus).2
    let z := e a.y (component _ a.κ)
    have hz := (he a.y a.κ z).1 rfl
    have hd : HasDValue p E γH δ z :=
      ⟨a.c, a.e, a.strong, a.dual, a.y, a.κ, a.invariant, a.restrict, hz⟩
    exact ⟨z, hz, d_eq p E γH δ (huniq _ _ (HasDValue.image p E γH δ hd)) hd⟩
  have rel : ∀ {i γH δ γH' δ'} (a : PairData p E i γH δ) (b : PairData p E i γH' δ')
      (m : RelativeData a b), HasFiniteProduct m.factor (d p E γH' δ' / d p E γH δ) := by
    intro i γH δ γH' δ' a b m
    obtain ⟨x, hx, hdx⟩ := value a
    obtain ⟨y, hy, hdy⟩ := value b
    obtain ⟨hs, hv⟩ := hloc m.r.U m.r.quotient.isTorus i _ _ m.assembled m.κ m.z m.pairing
    have hz : HasFiniteProduct m.z (y / x) :=
      ⟨hs, ((hpair hTN hnat m.r m.κ a.κ b.κ m.left m.right a.y b.y x y hx hy).1 _).mp hv⟩
    have h := ((part a).div (part b)).mul (hz.map (Units.coeHom ℂ))
    rw [div_one, one_mul] at h
    rw [hdx, hdy, ← Units.val_div_eq_div_val]
    exact h
  refine ⟨part, rel, ?_⟩
  intro γH Δ hΔ δ hδ
  obtain ⟨i, r, base, hb, hm⟩ := hΔ
  obtain ⟨a, b, m, -, heq⟩ := hm δ hδ
  have h := hb.mul (rel a b m)
  rw [one_mul] at h
  rw [funext heq, href r γH δ]
  exact h

end Langlands.Endoscopy.TransferFactor.Global
