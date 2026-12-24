import Langlands.Endoscopy.TransferFactor.GlobalWhittakerStatement

/-! # The product formula with a global Whittaker datum -/

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.Stabilization.Elliptic Langlands.GroupScheme Langlands.Global

namespace Langlands.Endoscopy.TransferFactor.Global

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u

/-- The root numbers and the rational part each cancel. The inverse class
pairing gives the full adelic factor in the quasi-split case. -/
theorem globalWhittaker : GlobalWhittakerStatement.{u} := by
  intro hTN hloc hnat hvan horbit hind hpair hroot htorus hprod F _ _ G H _ _ _ _ W _ _ Wv _ _
    p _ _ E hreal w ε hε
  have hG := hε _ E.dG.isSplitTorus w.ψ w.onField
  have hH := hε _ E.dH.isSplitTorus w.ψ w.onField
  have hv : HasFiniteProduct (w.epsilon ε) 1 := by
    refine ⟨hG.1.div hH.1, ?_⟩
    unfold WhittakerData.epsilon
    rw [finprod_div_distrib hG.1 hH.1, hG.2, hH.2, div_one]
  refine ⟨hv, ?_⟩
  intro γH Δ hΔ δ hδ
  obtain ⟨i, h⟩ := hΔ
  obtain ⟨a, x, z, -, hx, hz, hfin, hinf⟩ := h δ hδ
  have hp := (hprod hTN hloc hnat hvan horbit hind hpair hroot htorus p E hreal).1 a
  obtain ⟨hs, hy⟩ := hloc (p.choice a.c.a).scTorus (p.choice a.c.a).scPreimage_isTorus
    i a.y x hx a.κ z hz
  obtain ⟨hu, -, -, hrat, href, -⟩ := hind hTN hnat hvan horbit p E hreal
  have hd : HasDValue p E γH δ (∏ᶠ v, z v) :=
    ⟨a.c, a.e, a.strong, a.dual, a.y, a.κ, a.invariant, a.restrict, hy⟩
  have him : IsAdelicImage p E γH (diagonal F G (a.c.a.point a.c.image)) := by
    refine ⟨a.c, a.strong, 1, ?_⟩
    rw [ConjugatesTo, map_one, one_mul, inv_one, mul_one, w.diagonal_eq]
  let r : Reference p E := ⟨γH, a.c.a.point a.c.image, him⟩
  have heq : (fun v => Δ v (AdelicGroupPoints.atPlace F G v δ)) =
      fun v => (w.epsilon ε v : ℂ) * (a.part v / (z v : ℂ)) := by
    funext v
    cases v with
    | inl v => exact hinf v
    | inr v => exact finite_whittaker_eq E (hfin v)
  have he : (fun v => (w.epsilon ε v : ℂ)).HasFiniteMulSupport :=
    hv.1.comp (Units.coeHom ℂ).map_one
  have hs' : (fun v => (z v : ℂ)).HasFiniteMulSupport := hs.comp (Units.coeHom ℂ).map_one
  rw [heq, href r, deltaWith, hrat r, d_eq p E γH δ (hu _ _ hδ) hd]
  have hfrac : (fun v => a.part v / (z v : ℂ)).HasFiniteMulSupport := hp.1.div hs'
  refine ⟨he.mul hfrac, ?_⟩
  rw [finprod_mul_distrib he hfrac, finprod_div_distrib hp.1 hs', hp.2]
  have he' : (∏ᶠ v, (w.epsilon ε v : ℂ)) = 1 := by
    exact ((Units.coeHom ℂ).map_finprod hv.1).symm.trans
      ((congrArg (Units.coeHom ℂ) hv.2).trans (Units.coeHom ℂ).map_one)
  rw [he', one_mul, show (∏ᶠ v, (z v : ℂ)) = ↑(∏ᶠ v, z v) from
    ((Units.coeHom ℂ).map_finprod hs).symm]

end Langlands.Endoscopy.TransferFactor.Global
