import Langlands.Endoscopy.Tempered.CompositeTemperedBlockStatement

/-! # Proof of the composite twisted endoscopic character identities for tempered parameters -/

noncomputable section

namespace Langlands.Endoscopy.Tempered

open Langlands.Endoscopy.Classification MeasureTheory HarmonicAnalysis BaseChange

universe u v w i g r o a a₀ e l b c k

/-- A matching test has its twisted trace computed on the twisted constant term, a sum of
product tests; the trace of each product test is the product of the middle twisted trace,
given by the composite matching relation of the middle datum, and the ordinary characters of
the pair blocks. Finite combinations follow by linearity. -/
theorem compositeTemperedBlock :
    CompositeTemperedBlockStatement.{u,v,w,i,g,r,o,a,a₀,e,l,b,c,k} := by
  intro W _ _ K B yp ym yp₀ ym₀ Q Q₀ F _ E _ _ _ _ _ κ _ _ n d _ _ _ _ _ _ _ _ _ _ σ hσ μ _ ν _
    α α₀ V _ _ π ha A U _ _ ρ hρ C ct hind hpair hmid hlevi
  have single : ∀ (f : SchwartzBruhat (GeneralLinear n E)) (m : ℕ)
      (hp : Fin m → B.S.ConnectedTest (B.P yp).group)
      (hm : Fin m → B.S.ConnectedTest (B.P ym).group),
      Q.Matches (Hecke.TestFunction.pullback α.symm.toHomeomorph f) hp hm →
      twistedDistribution μ π ha A.toLinearMap f = Q.value hp hm := by
    intro f m hp hm hf
    obtain ⟨N, a, z, hct, hz, hval⟩ := hlevi f m hp hm hf
    rw [hind f, hct, map_sum, hval]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [twistedDistribution_external_piTensor ν ρ hρ C (a l), Fintype.prod_option,
      hmid _ _ (hz l)]
    congr 1
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [hpair j, twistedDistribution_one]
  refine ⟨single, ?_, ?_⟩
  · rintro f z ⟨N, c', φ, m, hp, hm, hmatch, hf, rfl⟩
    have hf' : f = ∑ k, c' k • (Hecke.TestFunction.pullback α.symm.toHomeomorph).symm (φ k) := by
      rw [← (Hecke.TestFunction.pullback α.symm.toHomeomorph).symm_apply_apply f, hf, map_sum]
      simp only [map_smul]
    rw [hf', map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_smul, single _ _ _ _ (by rw [LinearEquiv.apply_symm_apply]; exact hmatch k),
      smul_eq_mul]
  · intro htot f
    obtain ⟨m, hp, hm, h⟩ := htot (Hecke.TestFunction.pullback α.symm.toHomeomorph f)
    exact ⟨Q.value hp hm, 1, fun _ => 1,
      fun _ => Hecke.TestFunction.pullback α.symm.toHomeomorph f, fun _ => m, fun _ => hp,
      fun _ => hm, fun _ => h, by simp, by simp⟩

end Langlands.Endoscopy.Tempered
