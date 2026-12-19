import Langlands.Endoscopy.Tempered.CompositeCycleMatchStatement

noncomputable section

namespace Langlands.Endoscopy.Tempered

open Langlands.Endoscopy.Classification MeasureTheory HarmonicAnalysis BaseChange Whittaker

universe u v w i g r o a e l b d t

namespace CompositeData

variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
  {B : PacketTable.{u,v,w,i,g,r,o} K} {yp ym : Key K}

/-- Cancel the other local factors, using one test with nonzero stable value at each. -/
theorem identity_of_productIdentity (Q : CompositeData.{u,v,w,i,g,r,o,a} B yp ym)
    (hQ : Q.ProductIdentity.{u,v,w,i,g,r,o,a,t}) : Q.Identity := by
  obtain ⟨M, P, hagree, hnz, hprod⟩ := hQ
  choose x hx using hnz
  intro f k hp hm hmatch
  have h := hprod f k hp hm hmatch x
  have htw : ∏ j, (P j).twisted (x j) = ∏ j, (P j).stable (x j) :=
    Finset.prod_congr rfl fun j _ => by rw [hagree j]
  have hne : ∏ j, (P j).stable (x j) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ => hx j
  rw [htw] at h
  exact mul_right_cancel₀ hne h

end CompositeData

/-- A single transfer of the pulled-back test to a finite sum of tensors is a
match with one term. -/
theorem compositeMatch_total {W : Type u} [Group W] [TopologicalSpace W]
    {K : Option (Quadratic W)} {B : PacketTable.{u,v,w,i,g,r,o} K} {yp ym : Key K}
    (Q : CompositeData.{u,v,w,i,g,r,o,a} B yp ym)
    {H : Type e} [Group H] [TopologicalSpace H] (α : H ≃ₜ* Q.glGroup.X)
    (hT : ∀ φ : SchwartzBruhat Q.glGroup.X, ∃ (k : ℕ)
      (hp : Fin k → B.S.ConnectedTest (B.P yp).group)
      (hm : Fin k → B.S.ConnectedTest (B.P ym).group), Q.Matches φ hp hm)
    (f : SchwartzBruhat H) : ∃ z, CompositeMatch Q α f z := by
  obtain ⟨k, hp, hm, h⟩ := hT (Hecke.TestFunction.pullback α.symm.toHomeomorph f)
  exact ⟨Q.value hp hm, 1, fun _ => 1,
    fun _ => Hecke.TestFunction.pullback α.symm.toHomeomorph f, fun _ => k,
    fun _ => hp, fun _ => hm, fun _ => h, by simp, by simp⟩

theorem compositeCycleMatch :
    CompositeCycleMatchStatement.{u,v,w,i,g,r,o,a,e,l,b,d,t} := by
  intro hBlock hC W _ _ K B yp ym Q hQ hT F _ E _ _ _ _ _ n _ _ _ _ _ σ hσ μ _ α
    hμ hα V _ _ Y _ _ π ha eπ I q hq U χ Ω T hΩ hext m η hη
  have hId : Q.Identity := Q.identity_of_productIdentity hQ
  obtain ⟨A, hAq, hAℓ, hAmatch⟩ :=
    hBlock Q hId n σ hσ μ α hμ hα π ha eπ I q hq U χ Ω T hΩ hext
  have htot : ∀ f, ∃ z, CompositeMatch Q α f z := compositeMatch_total Q α hT
  obtain ⟨A', hA'1, -, -, hA'4⟩ := hC μ π ha (glTwist σ n hσ) A m η hη
  obtain ⟨hct, hcm⟩ := hA'4 (CompositeMatch Q α) htot hAmatch
  exact ⟨hId, A, hAq, hAℓ, htot, hAmatch, A', hA'1, hct, hcm⟩

end Langlands.Endoscopy.Tempered
