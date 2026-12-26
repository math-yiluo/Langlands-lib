import Langlands.Endoscopy.Generic.TensorAveraging
import Langlands.Endoscopy.Generic.QuotientOrbitsProof
import Langlands.Endoscopy.Generic.PrincipalAdjointProof
import Langlands.Endoscopy.Generic.GermSymmetryProof
import Langlands.HarmonicAnalysis.Distribution.TensorProductProof

/-! # Matching after two independent averages on a product -/

noncomputable section
open scoped Classical Topology
namespace Langlands.Endoscopy.Generic
open Tempered HarmonicAnalysis MeasureTheory Packet ECR MulAction Filter ClassicalPacket
open QuotientIntegration Hecke ActionOrbital HarmonicAnalysis.Distribution.TensorProductProof
universe u v w i g r o j b h z e a m p q k l d n

namespace TensorAveraging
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
private theorem rowValue {A B : OrbitRow μ Y} {c : G ≃ₜ* G} {E : Y ≃L[F] Y}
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
end

/-- Apply the chart formula at three tests to pass the average through `C n`
for all large `n`, without a linearity hypothesis on `C n`. -/
private theorem scaledAverage {F : Type} [Field F] [CharZero F] [ValuativeRel F]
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

private theorem tensorValue {Y Z : Type} [TopologicalSpace Y] [T2Space Y]
    [LocallyCompactSpace Y] [TotallyDisconnectedSpace Y] [TopologicalSpace Z]
    [T2Space Z] [LocallyCompactSpace Z] [TotallyDisconnectedSpace Z]
    (a : Y ≃ₜ Y) (b : Z ≃ₜ Z) (D D' : Distribution Y) (E E' : Distribution Z)
    (z w : ℂ) (ha : ∀ f, D (TestFunction.pullback a f) = z * D' f)
    (hb : ∀ f, E (TestFunction.pullback b f) = w * E' f) (f : SchwartzBruhat (Y × Z)) :
    Distribution.tensor D E (TestFunction.pullback (a.prodCongr b) f) =
      (z*w) * Distribution.tensor D' E' f := by
  obtain ⟨n, u, v, rfl⟩ := exists_eq_sum_tensor f
  rw [map_sum, map_sum, map_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  have he : TestFunction.pullback (a.prodCongr b) (SchwartzBruhat.tensor (u j) (v j)) =
      SchwartzBruhat.tensor (TestFunction.pullback a (u j))
        (TestFunction.pullback b (v j)) := by ext x; rfl
  rw [he, Distribution.tensor_apply_tensor, Distribution.tensor_apply_tensor, ha, hb]
  ring

private theorem paired {F : Type} [Field F] {G H K : Type h}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
    [MeasurableSpace G] [BorelSpace G] {μ : Measure G}
    [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [LocallyCompactSpace H]
    [MeasurableSpace H] [BorelSpace H] {ν : Measure H}
    [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [LocallyCompactSpace K]
    [MeasurableSpace K] [BorelSpace K] {ρ : Measure K}
    {Y Z W : Type} [TopologicalSpace Y] [TopologicalSpace Z] [TopologicalSpace W]
    [AddCommGroup Y] [Module F Y] [AddCommGroup Z] [Module F Z] [AddCommGroup W] [Module F W]
    [T2Space Z] [T2Space W] [LocallyCompactSpace Z] [LocallyCompactSpace W]
    [TotallyDisconnectedSpace Z] [TotallyDisconnectedSpace W]
    [MulAction G Y] [MulAction H Z] [MulAction K W] {Q : Type n}
    {A : Q → OrbitRow μ Y} {B : Q → OrbitRow ν Z} {D : Q → OrbitRow ρ W}
    {c : G ≃ₜ* G} {b : H ≃ₜ* H} {d : K ≃ₜ* K}
    (E : Y ≃L[F] Y) (J : Z ≃L[F] Z) (L : W ≃L[F] W)
    (h : TripleTransport A B D c b d E J L)
    (he : Function.Involutive E) (hj : Function.Involutive J) (hl : Function.Involutive L)
    (ae : ∀ (g : G) x, E (g • x) = c g • E x)
    (aj : ∀ (g : H) x, J (g • x) = b g • J x)
    (al : ∀ (g : K) x, L (g • x) = d g • L x)
    [SecondCountableTopology H] [SecondCountableTopology K]
    [MulAction (H × K) (Z × W)] {T : Q → OrbitRow (ν.prod ρ) (Z × W)}
    (ht : ∀ i, (T i).value = Distribution.tensor (B i).value (D i).value)
    {f : SchwartzBruhat Y} {g : SchwartzBruhat (Z × W)} (hfg : LieMatches A T f g) :
    LieMatches A T (lieAverage E f) (lieAverage (J.prodCongr L) g) := by
  intro i
  obtain ⟨j,z,w,ha,hb,hd⟩ := h i
  have ht' : (T i).value (TestFunction.pullback (J.prodCongr L).symm.toHomeomorph g) =
      (z*w) * (T j).value g := by
    rw [ht i, ht j]
    exact tensorValue J.symm.toHomeomorph L.symm.toHomeomorph _ _ _ _ z w
      (rowValue hb hj aj) (rowValue hd hl al) g
  simp only [lieAverage, map_smul, map_add, rowValue ha he ae, ht', hfg i, hfg j]

end TensorAveraging
open TensorAveraging

set_option maxHeartbeats 1600000 in
theorem tensorAveraging : TensorAveragingStatement.{u,v,w,i,g,r,o,j,b,h,z,e,a,m,p,q,k,l,d,n} := by
  intro F _ _ _ _ _ C S P X w' s₀ D U V N ψ O R R' _ _ _ A B B' T E J J' Q Y Z Z' W t Δ
  let := t2Space_of_finiteDimensional F B.Y
  let := t2Space_of_finiteDimensional F B'.Y
  let := locallyCompactSpace_of_finiteDimensional F B.Y
  let := locallyCompactSpace_of_finiteDimensional F B'.Y
  let := B.totallyDisconnectedSpace
  let := B'.totallyDisconnectedSpace
  let : MulAction (D.pos.G × D.neg.G) (B.Y × B'.Y) := T.model.act
  intro M hE hJ hJ' ht ht₁ ht₂ htr C₁ C₂ h₁ h₂
  obtain ⟨he, ne, _, ae, _⟩ := hE
  obtain ⟨hj, nj, _, aj, _⟩ := hJ
  obtain ⟨hl, nl, _, al, _⟩ := hJ'
  have hm := htr C₁ C₂ h₁ h₂
  refine ⟨hm.1, ?_, hm.2.2⟩
  intro f g hfg
  let L₁ := J.prodCongr (ContinuousLinearEquiv.refl F B'.Y)
  let L₂ := (ContinuousLinearEquiv.refl F B.Y).prodCongr J'
  let c₁ := productAut V.c (.refl D.neg.G)
  let c₂ := productAut (.refl D.pos.G) N.c
  have near₁ : ∀ᶠ x in 𝓝 (1 : D.pos.G × D.neg.G),
      L₁.symm (T.model.e.symm x) = T.model.e.symm (c₁.symm x) := by
    filter_upwards [(continuous_fst.tendsto (1 : D.pos.G × D.neg.G)).eventually nj] with x hx
    exact Prod.ext hx rfl
  have near₂ : ∀ᶠ x in 𝓝 (1 : D.pos.G × D.neg.G),
      L₂.symm (T.model.e.symm x) = T.model.e.symm (c₂.symm x) := by
    filter_upwards [(continuous_snd.tendsto (1 : D.pos.G × D.neg.G)).eventually nl] with x hx
    exact Prod.ext rfl hx
  have p₁ := paired E J (ContinuousLinearEquiv.refl F B'.Y) (T := W) ht₁ he hj
    (fun _ => rfl) ae aj (fun _ _ => rfl) ht hfg
  have p₂ := paired E (ContinuousLinearEquiv.refl F B.Y) J' (T := W) ht₂ he
    (fun _ => rfl) hl ae (fun _ _ => rfl) al ht p₁
  filter_upwards [hm.2.1 _ _ p₂, scaledAverage A U.c E t C₁ h₁ ne f,
    scaledAverage A U.c E t C₁ h₁ ne (lieAverage E f),
    scaledAverage T.model c₁ L₁ t C₂ h₂ near₁ g,
    scaledAverage T.model c₂ L₂ t C₂ h₂ near₂ (lieAverage L₁ g)] with i hi hf hf' hg hg'
  change M (C₁ i (lieAverage E (lieAverage E f))) (C₂ i (lieAverage L₂ (lieAverage L₁ g))) at hi
  rw [hf', hf, twice_average U.c U.involutive] at hi
  exact (congrArg (M (outerAverage U.c (C₁ i f)))
    (hg'.trans (congrArg (outerAverage c₂) hg))).mp hi

end Langlands.Endoscopy.Generic
