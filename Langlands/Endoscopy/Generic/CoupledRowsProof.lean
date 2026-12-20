import Langlands.Endoscopy.Generic.CoupledRows
import Langlands.Endoscopy.Generic.PrincipalAdjointProof
import Langlands.Endoscopy.Generic.GermSymmetryProof
import Langlands.Endoscopy.Generic.OrbitSymmetryProof

/-! # Averaging endoscopic transfers by coupled actions on Lie rows -/

noncomputable section
open scoped Classical Topology
namespace Langlands.Endoscopy.Generic
open Tempered HarmonicAnalysis MeasureTheory Packet ECR MulAction Filter ClassicalPacket
open QuotientIntegration Hecke ActionOrbital
universe u v w i g r o j b h z e a m p k l n q s

section
variable {F : Type} [Field F]
    {Y Z : Type} [AddCommGroup Y] [Module F Y] [TopologicalSpace Y]
    [AddCommGroup Z] [Module F Z] [TopologicalSpace Z]

/-- The mean of a Lie algebra test and its pullback by the inverse lift. -/
private def lieAverage (E : Y ≃L[F] Y) (f : SchwartzBruhat Y) :=
  (2 : ℂ)⁻¹ • (f + TestFunction.pullback E.symm.toHomeomorph f)

variable {G : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G] {μ : Measure G}
    [MulAction G Y]

/-- Transport each integral on its stabilizer quotient and reindex the weighted sum. -/
private theorem RowTransport.value {A B : OrbitRow μ Y} {c : G ≃ₜ* G} {E : Y ≃L[F] Y}
    {z : ℂ} (ht : RowTransport A B c E z) (hi : Function.Involutive E)
    (heq : ∀ (g : G) x, E (g • x) = c g • E x) (f : SchwartzBruhat Y) :
    A.value (TestFunction.pullback E.symm.toHomeomorph f) = z * B.value f := by
  obtain ⟨σ, hσ⟩ := ht
  simp only [OrbitRow.value, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
    Finset.mul_sum]
  refine Fintype.sum_equiv σ _ _ fun i => ?_
  obtain ⟨hw, h, hx, htr⟩ := hσ i
  let := (A.term i).space
  let := (A.term i).borel
  let := (B.term (σ i)).space
  let := (B.term (σ i)).borel
  obtain ⟨e, he, he'⟩ := htr.measure
  rw [hw, mul_assoc]
  congr 2
  change (∫ q, orbitFunction G _ (TestFunction.pullback E.symm.toHomeomorph f) q
    ∂(A.term i).ν) = ∫ q, orbitFunction G _ f q ∂(B.term (σ i)).ν
  rw [← he.integral_comp e.toMeasurableEquiv.measurableEmbedding]
  apply integral_congr_ae
  filter_upwards with q
  induction q using Quotient.inductionOn with
  | h g =>
    rw [he']
    change f (E.symm (g⁻¹ • (A.term i).x)) = f ((h * c g)⁻¹ • (B.term (σ i)).x)
    have hs (x) : E.symm x = E x := E.injective ((E.apply_symm_apply x).trans (hi x).symm)
    rw [hs, heq, map_inv, hx, mul_inv_rev, mul_smul]

variable {H : Type h} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [LocallyCompactSpace H] [MeasurableSpace H] [BorelSpace H] {ν : Measure H}
    [MulAction H Z]

/-- The same row `j` and multiplier `z` enter the two pullback terms at `i`. -/
private theorem CoupledRows.average {Q : Type s} {A : Q → OrbitRow μ Y} {B : Q → OrbitRow ν Z}
    {c : G ≃ₜ* G} {d : H ≃ₜ* H} {E : Y ≃L[F] Y} {E' : Z ≃L[F] Z}
    (ht : CoupledRows A B c d E E') (hi : Function.Involutive E) (hi' : Function.Involutive E')
    (he : ∀ (g : G) x, E (g • x) = c g • E x) (he' : ∀ (h : H) y, E' (h • y) = d h • E' y)
    {f : SchwartzBruhat Y} {g : SchwartzBruhat Z} (hfg : LieMatches A B f g) :
    LieMatches A B (lieAverage E f) (lieAverage E' g) := by
  intro i
  obtain ⟨j, z, ha, hb⟩ := ht i
  simp only [lieAverage, map_smul, map_add, ha.value hi he, hb.value hi' he', hfg i, hfg j]
end

/-- Apply the chart formula at three tests to pass the average through `C n`
for all large `n`, without a linearity hypothesis on `C n`. -/
private theorem GermModel.Scaled.average {F : Type} [Field F] [CharZero F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {ψ : UnitaryAdditiveCharacter F}
    {G : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
    [MeasurableSpace G] [BorelSpace G] {μ : Measure G} [μ.IsHaarMeasure]
    {I : Type i} {π : CharacterFamily.{g,i,v} G I} {O : Type o} [Fintype O]
    (A : GermModel.{g,i,v,o,k} ψ μ π O) (c : G ≃ₜ* G)
    (E : A.Y ≃L[F] A.Y) (t : ℕ → Fˣ) (C : ℕ → SchwartzBruhat A.Y → SchwartzBruhat G)
    (hC : A.Scaled t C)
    (hnear : ∀ᶠ x in 𝓝 (1 : G), E.symm (A.e.symm x) = A.e.symm (c.symm x))
    (f : SchwartzBruhat A.Y) :
    ∀ᶠ n in atTop, C n (lieAverage E f) = outerAverage c (C n f) := by
  let τ := TestFunction.pullback E.symm.toHomeomorph
  filter_upwards [hC.1 f, hC.1 (τ f), hC.1 (lieAverage E f),
    hC.pullback_eq A c E t C hnear f] with n hf hτ hav hp
  unfold outerAverage
  rw [← hp]
  ext x
  change C n (lieAverage E f) x = (2 : ℂ)⁻¹ * (C n f x + C n (τ f) x)
  by_cases hx : x ∈ A.e.target
  · rw [← A.e.right_inv hx, hav.2.2 _ (A.e.map_target hx), hf.2.2 _ (A.e.map_target hx),
      hτ.2.2 _ (A.e.map_target hx)]
    let y := ((t n ^ 2)⁻¹ : Fˣ) • A.e.symm x
    let a := dilationRadius (t n) ^ A.D.dim /
      (dilationRadius (t n) ^ 2) ^ Module.finrank F A.Y
    change a * ((2 : ℂ)⁻¹ * (f y + τ f y)) = (2 : ℂ)⁻¹ * (a * f y + a * τ f y)
    ring
  · rw [Function.notMem_support.mp (mt (@hav.2.1 x) hx),
      Function.notMem_support.mp (mt (@hf.2.1 x) hx),
      Function.notMem_support.mp (mt (@hτ.2.1 x) hx), add_zero, mul_zero]

private theorem twice_average {G : Type g} [Group G] [TopologicalSpace G]
    (c : G ≃ₜ* G) (hc : Function.Involutive c) (f : SchwartzBruhat G) :
    outerAverage c (outerAverage c f) = outerAverage c f := by
  have hi : TestFunction.pullback c.symm.toHomeomorph
      (TestFunction.pullback c.symm.toHomeomorph f) = f := by
    ext x
    change f (c.symm (c.symm x)) = f x
    have hs (y) : c.symm y = c y := c.injective ((c.apply_symm_apply y).trans (hc y).symm)
    rw [hs, c.apply_symm_apply]
  unfold outerAverage
  rw [map_smul, map_add, hi, add_comm _ f]
  module

/-- Simultaneously transporting the Lie equations gives the two independent
factor averages because the source average is idempotent. -/
theorem coupledRows : CoupledRowsStatement.{u,v,w,i,g,r,o,j,b,h,z,e,a,m,p,k,l,n,q,s} := by
  intro F _ _ _ _ _ C S P X w' s₀ D U V N _ _ ψ O _ R _ plus minus M J A B _ _ Q Y Z E E₁ E₂
    c₁ c₂ hA hB hL hreg hreg' hE h₁ h₂ ht₁ ht₂
  subst A
  subst B
  have hL' := eq_of_heq hL
  obtain ⟨hi, hnear, hβ, hact, hx⟩ := hE
  obtain ⟨hi₁, hnear₁, hβ₁, hact₁, hx₁⟩ := h₁
  obtain ⟨hi₂, hnear₂, hβ₂, hact₂, hx₂⟩ := h₂
  refine ⟨⟨ψ, O, R, plus, minus, ⟨J.A, J.B, J.r₀, J.source, J.target, J.orbital, J.forms,
    J.kottwitz, J.Δ, J.orbit, J.t, J.tendsto, J.L, ?_⟩, ?_, ?_, ?_⟩⟩
  · intro C C' hC hC'
    have h := J.transfer C C' hC hC'
    refine ⟨h.1, ?_, h.2.2⟩
    intro f g hfg
    rw [hL'] at hfg
    -- The order of the two actions on the product is the one in `productAverage`.
    have ha := ht₁.average hi hi₁ hact hact₁ hfg
    have hb := ht₂.average hi hi₂ hact hact₂ ha
    rw [← hL'] at hb
    filter_upwards [h.2.1 _ _ hb, hC.average J.A U.c E J.t C hnear f,
      hC.average J.A U.c E J.t C hnear (lieAverage E f),
      hC'.average J.B c₁ E₁ J.t C' hnear₁ g,
      hC'.average J.B c₂ E₂ J.t C' hnear₂ (lieAverage E₁ g)] with n hn hf hf' hg hg'
    change M (C n (lieAverage E (lieAverage E f))) (C' n (lieAverage E₂ (lieAverage E₁ g))) at hn
    rw [hf', hf, twice_average U.c U.involutive, hg', hg] at hn
    exact hn
  · exact orbitSymmetry J.A U.c E inferInstance hi hnear hβ hact hx hreg
  · exact orbitSymmetry J.B c₁ E₁ inferInstance hi₁ hnear₁ hβ₁ hact₁ hx₁ hreg'
  · exact orbitSymmetry J.B c₂ E₂ inferInstance hi₂ hnear₂ hβ₂ hact₂ hx₂ hreg'

end Langlands.Endoscopy.Generic
