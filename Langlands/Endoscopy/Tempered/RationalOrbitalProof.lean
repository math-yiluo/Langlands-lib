import Langlands.Endoscopy.Tempered.RationalOrbitalStatement
import Langlands.Analysis.Local.QuotientCompatibleScaling
import Langlands.Analysis.Local.QuotientCompactOpenOrbitProof

/-! # Rational classes in a full twisted orbit: proof -/

noncomputable section
namespace Langlands.Endoscopy.Tempered

open MeasureTheory MeasureTheory.Measure TraceFormula QuotientIntegration HarmonicAnalysis Topology

universe m g i j

attribute [local instance high] quotientMeasurable
attribute [local instance] quotientBorel

namespace RationalOrbital

/-- If finitely many measure-preserving embeddings `a i` translate the image of a
measurable embedding `e` onto pieces partitioning `Y`, and `μ` is the comap of `ν`
along `e`, then integration over `Y` is the sum of the integrals over the pieces. -/
private theorem integral_eq_sum_translates {X : Type m} {Y : Type g}
    [MeasurableSpace X] [MeasurableSpace Y] (e : X → Y) (he : MeasurableEmbedding e)
    (μ : Measure X) (ν : Measure Y) (hμ : μ = ν.comap e)
    {I : Type i} [Fintype I] (a : I → Y → Y)
    (ha : ∀ i, MeasurableEmbedding (a i)) (hp : ∀ i, MeasurePreserving (a i) ν ν)
    (hall : ∀ y, ∃! i, ∃ x, a i (e x) = y) (f : Y → ℂ) (hf : Integrable f ν) :
    (∫ y, f y ∂ν) = ∑ i, ∫ x, f (a i (e x)) ∂μ := by
  let S := fun i => Set.range (a i ∘ e)
  have hs (i : I) : MeasurableSet (S i) := ((ha i).comp he).measurableSet_range
  have hd : Pairwise fun i j => Disjoint (S i) (S j) := by
    intro i j hij
    exact Set.disjoint_left.mpr fun y hy hy' => hij ((hall y).unique hy hy')
  have hu : ⋃ i, S i = Set.univ := by
    exact Set.eq_univ_of_forall fun y => Set.mem_iUnion.mpr (hall y).exists
  have h := integral_iUnion_fintype hs hd (fun i => hf.integrableOn (s := S i))
  rw [hu, Measure.restrict_univ] at h
  rw [h]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hk : a i ⁻¹' S i = Set.range e := by
    ext y
    exact ⟨fun ⟨x,hx⟩ => ⟨x,(ha i).injective hx⟩, fun ⟨x,hx⟩ => ⟨x,congrArg (a i) hx⟩⟩
  rw [← ((hp i).restrict_preimage (hs i)).map_eq, hk, (ha i).integral_map,
    ← he.map_comap, he.integral_map, hμ]

/-- A continuous compactly supported function on `D \ G` is the quotient average of
a continuous compactly supported function on `G`. -/
private theorem exists_compact_lift {G : Type g} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (D : Subgroup G) (hD : IsClosed (D : Set G)) (η : Measure D)
    [IsMulRightInvariant η] [IsFiniteMeasureOnCompacts η] [η.IsOpenPosMeasure]
    (φ : LeftQuotient D → ℂ) (hφ : Continuous φ) (hc : HasCompactSupport φ) :
    ∃ f : G → ℂ, Continuous f ∧ HasCompactSupport f ∧ quotientAverage D η f = φ := by
  obtain ⟨b,_,hb⟩ := exists_compactNormalization_of_isMulRightInvariant D hD η (tsupport φ) hc
  refine ⟨fun x => φ (leftQuotientMap D x) * (b x : ℂ),
    (hφ.comp (leftQuotient_isOpenQuotientMap D).continuous).mul
      (Complex.continuous_ofReal.comp b.continuous), ?_, ?_⟩
  · exact HasCompactSupport.mul_left
      (f := φ ∘ leftQuotientMap D) (b.hasCompactSupport.comp_left (g := Complex.ofReal) rfl)
  · funext q
    rw [quotientAverage_pullback_mul, quotientAverage_ofReal]
    by_cases hz : φ q = 0
    · rw [hz, zero_mul]
    induction q using Quotient.inductionOn with
    | h x =>
      rw [quotientAverageReal_mk, hb x (subset_tsupport φ hz), Complex.ofReal_one, mul_one]

/-- Two elements with the same twisted conjugate of `δ` differ by an element of
the twisted centralizer of `δ`. -/
private theorem mul_inv_mem_of_twistedConj_eq {G : Type*} [Group G] (θ : G →* G) (δ x y : G)
    (h : twistedConj θ x δ = twistedConj θ y δ) :
    x * y⁻¹ ∈ twistedCentralizer θ δ := by
  change twistedConj θ (x * y⁻¹) δ = δ
  rw [← twistedConj_mul, h, twistedConj_mul, mul_inv_cancel, twistedConj_one]

/-- The translates `b i j * a i * e(L)` partition `G`. -/
private theorem rational_partition {L : Type m} [Group L] {G : Type g} [Group G]
    (e : L →* G) (he : Function.Injective e)
    (σ : L →* L) (θ : G →* G) (δ : G) {I : Type i} (p : I → L) (a : I → G)
    (ha : ∀ i x, twistedConj θ (a i * e x) δ = e (twistedConj σ x (p i)))
    (hall : ∀ y, ∃! i, ∃ x, twistedConj θ y δ = e (twistedConj σ x (p i)))
    (c : ∀ i, twistedCentralizer σ (p i) →* twistedCentralizer θ δ)
    (hc : ∀ i x, (c i x : G) = a i * e x * (a i)⁻¹)
    {J : I → Type j} (b : ∀ i, J i → twistedCentralizer θ δ)
    (hb : ∀ i y, ∃! j, ∃ x, b i j * c i x = y) (y : G) :
    ∃! k : Σ i, J i, ∃ x, (b k.1 k.2 : G) * a k.1 * e x = y := by
  obtain ⟨i, ⟨x, hx⟩, hi⟩ := hall y
  let d : twistedCentralizer θ δ :=
    ⟨y * (a i * e x)⁻¹, mul_inv_mem_of_twistedConj_eq θ δ _ _ (hx.trans (ha i x).symm)⟩
  obtain ⟨j, ⟨u, hu⟩, hj⟩ := hb i d
  refine ⟨⟨i,j⟩, ⟨u * x, ?_⟩, ?_⟩
  · have h := congrArg (fun t : twistedCentralizer θ δ => (t : G) * (a i * e x)) hu
    simp only [Subgroup.coe_mul, hc, d, inv_mul_cancel, mul_one, inv_mul_cancel_left,
      mul_assoc] at h
    simpa only [map_mul, mul_assoc] using h
  · rintro ⟨k,l⟩ ⟨z, hz⟩
    change (b k l : G) * a k * e z = y at hz
    have heq : twistedConj θ y δ = e (twistedConj σ z (p k)) := by
      rw [← hz, mul_assoc, ← ha k z]
      exact twistedConj_left_mul θ δ (b k l) _
    have hki := hi k ⟨z,heq⟩
    subst k
    let t : twistedCentralizer σ (p i) :=
      ⟨z * x⁻¹, mul_inv_mem_of_twistedConj_eq σ (p i) z x (he (heq.symm.trans hx))⟩
    have hlj : l = j := by
      refine hj l ⟨t, Subtype.ext ?_⟩
      change (b i l : G) * (c i t : G) = y * (a i * e x)⁻¹
      rw [hc, ← hz]
      simp only [t, map_mul, map_inv, mul_inv_rev, mul_assoc]
    subst l
    rfl

end RationalOrbital

open RationalOrbital

set_option maxHeartbeats 2400000 in
/-- Proof of `RationalOrbitalStatement`. -/
theorem rationalOrbital : RationalOrbitalStatement.{m,g,i,j} := by
  intro L _ _ _ _ _ _ _ G _ _ _ _ _ _ _ e μ ν _ he hμ σ θ hσ hθ htw δ Q I _ p P data
    f
  obtain @⟨hleft,ho,a,hp,hall,c,hc,hη,J,hfin,b,hb⟩ := data
  let D := twistedCentralizer θ δ
  let C := fun i => twistedCentralizer σ (p i)
  have hD : IsClosed (D : Set G) :=
    isClosed_eq ((continuous_inv.mul continuous_const).mul hθ) continuous_const
  have hc' (i : I) : IsClosedEmbedding (c i) := by
    have hC : IsClosed (C i : Set L) :=
      isClosed_eq ((continuous_inv.mul continuous_const).mul hσ) continuous_const
    apply IsClosedEmbedding.of_comp (g := D.subtype) IsEmbedding.subtypeVal
    rw [show D.subtype ∘ c i = (Homeomorph.mulRight (a i)⁻¹) ∘
      (Homeomorph.mulLeft (a i)) ∘ e ∘ (C i).subtype from funext (hc i)]
    exact (Homeomorph.mulRight _).isClosedEmbedding.comp
      ((Homeomorph.mulLeft _).isClosedEmbedding.comp
        (he.comp hC.isClosedEmbedding_subtypeVal))
  have ha (i : I) (x : L) : twistedConj θ (a i * e x) δ = e (twistedConj σ x (p i)) := by
    rw [← twistedConj_mul, hp]
    simp only [twistedConj, map_mul, map_inv, htw]
  let φ := twistedOrbitFunction θ δ f
  have hφeq : φ = ⇑f ∘ twistedOrbitFunction θ δ id := by
    funext q
    induction q using Quotient.inductionOn with
    | h x => rfl
  obtain ⟨F,hF,hFc,hφ⟩ := exists_compact_lift D hD Q.center φ
    (by rw [hφeq]; exact f.continuous.comp ho.continuous)
    (by rw [hφeq]; exact f.hasCompactSupport.comp_isClosedEmbedding ho)
  let v := fun (i : I) (j : J i) (x : L) => (b i j : G) * a i * e x
  have hv (i : I) (j : J i) : IsClosedEmbedding (v i j) :=
    (Homeomorph.mulLeft _).isClosedEmbedding.comp he
  let ψ := fun i => twistedOrbitFunction σ (p i) (⇑f ∘ e)
  have hψ (i : I) : ψ i = fun q => ∑ j, quotientAverage (C i) (P i).center (F ∘ v i j) q := by
    funext q
    induction q using Quotient.inductionOn with
    | h x =>
      have hi : ψ i (Quotient.mk _ x) = φ (Quotient.mk _ (a i * e x)) :=
        congrArg f (ha i x).symm
      rw [hi, ← hφ, quotientAverage_mk]
      let w := fun y : D => (y : G) * (a i * e x)
      have hw : IsClosedEmbedding w :=
        (Homeomorph.mulRight _).isClosedEmbedding.comp hD.isClosedEmbedding_subtypeVal
      have hInt := (hF.comp hw.continuous).integrable_of_hasCompactSupport
        (μ := Q.center) (hFc.comp_isClosedEmbedding hw)
      refine (integral_eq_sum_translates (c i) (hc' i).measurableEmbedding (P i).center
        Q.center (hη i) (fun j y => b i j * y)
        (fun j => (Homeomorph.mulLeft (b i j)).isClosedEmbedding.measurableEmbedding)
        (fun j => measurePreserving_mul_left _ _) (hb i) (F ∘ w) hInt).trans ?_
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [quotientAverage_mk]
      apply integral_congr_ae
      filter_upwards with z
      simp only [Function.comp_apply, w, v, Subgroup.coe_mul, hc, map_mul, mul_assoc,
        inv_mul_cancel_left]
  have hterm (i : I) : (∫ q, ψ i q ∂(P i).quotient) = ∑ j, ∫ x, F (v i j x) ∂μ := by
    rw [hψ, integral_finsetSum _ (fun j _ => (P i).compatible.averaging_integrable _
      (hF.comp (hv i j).continuous) (hFc.comp_isClosedEmbedding (hv i j)))]
    exact Finset.sum_congr rfl fun j _ => (P i).compatible.integral_formula _
      (hF.comp (hv i j).continuous) (hFc.comp_isClosedEmbedding (hv i j))
  change (∫ q, φ q ∂Q.quotient) = ∑ i, ∫ q, ψ i q ∂(P i).quotient
  rw [← hφ, Q.compatible.integral_formula F hF hFc, Finset.sum_congr rfl (fun i _ => hterm i)]
  have hp' := rational_partition e he.injective σ θ δ p a ha hall c hc b hb
  have hpart := integral_eq_sum_translates e he.measurableEmbedding μ ν hμ
    (fun (k : Σ i, J i) y => (b k.1 k.2 : G) * a k.1 * y)
    (fun k => (Homeomorph.mulLeft _).isClosedEmbedding.measurableEmbedding)
    (fun k => measurePreserving_mul_left _ _) hp' F (hF.integrable_of_hasCompactSupport hFc)
  rw [Fintype.sum_sigma] at hpart
  exact hpart

end Langlands.Endoscopy.Tempered
