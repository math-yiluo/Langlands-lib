import Langlands.Endoscopy.Tempered.CompositeTemperedCycleMatchStatement

/-! # Proof of cycle matching for composite twisted endoscopic data with tempered parameters -/

noncomputable section

namespace Langlands.Endoscopy.Tempered

open Langlands.Endoscopy.Classification MeasureTheory HarmonicAnalysis BaseChange Whittaker

universe u v w i g r o a a₀ e l b c d k t

/-- Cancel the product identity of the middle datum to its composite identity; apply the
composite block to the middle datum for its Whittaker-normalized extension `A₀`; induce it by
the twisted induction hypothesis; descend with the composite tempered block for exactness and
totality; and apply the cycle extension to the induced extension. -/
theorem compositeTemperedCycleMatch :
    CompositeTemperedCycleMatchStatement.{u,v,w,i,g,r,o,a,a₀,e,l,b,c,d,k,t} := by
  intro hBlock hCTB hC W _ _ K B yp ym yp₀ ym₀ Q Q₀ hQ₀ hT F _ E _ _ _ _ _ κ _ _ n d
    _ _ _ _ _ _ _ _ _ _ σ hσ μ _ ν _ α α₀ hμ₀ hα₀ U _ _ ρ hρ eρ Y _ _ I q hq N₀ χ₀ Ω T hΩ
    hext V _ _ π ha N χ ct hind hlevi m η hη
  have hId : Q₀.Identity := by
    obtain ⟨M, P, hagree, hnz, hprod⟩ := hQ₀
    choose x hx using hnz
    intro f k hp hm hmatch
    have h := hprod f k hp hm hmatch x
    have htw : ∏ j, (P j).twisted (x j) = ∏ j, (P j).stable (x j) :=
      Finset.prod_congr rfl fun j _ => by rw [hagree j]
    have hne : ∏ j, (P j).stable (x j) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ => hx j
    rw [htw] at h
    exact mul_right_cancel₀ hne h
  obtain ⟨A₀, hA₀q, hA₀ℓ, hA₀match⟩ :=
    hBlock Q₀ hId (d none) σ hσ (ν none) α₀ hμ₀ hα₀ (ρ none) (hρ none) eρ I q hq N₀ χ₀ Ω T
      hΩ hext
  obtain ⟨A, hAℓ, hAind⟩ := hind A₀ hA₀q hA₀ℓ
  obtain ⟨-, hexact, htotal⟩ :=
    hCTB Q Q₀ n d σ hσ μ ν α α₀ π ha A ρ hρ
      (Function.update (fun i => (1 : Module.End ℂ (U i))) none A₀.toLinearMap) ct hAind
      (fun j => Function.update_of_ne (Option.some_ne_none j) _ _)
      (fun b z hbz => by rw [Function.update_self]; exact hA₀match b z hbz) hlevi
  have htot : ∀ f, ∃ z, CompositeMatch Q α f z := htotal hT
  obtain ⟨A', hA'1, -, -, hA'4⟩ := hC μ π ha (glTwist σ n hσ) A m η hη
  obtain ⟨hct, hcm⟩ := hA'4 (CompositeMatch Q α) htot hexact
  exact ⟨hId, A, hAℓ, htot, hexact, A', hA'1, hct, hcm⟩

end Langlands.Endoscopy.Tempered
