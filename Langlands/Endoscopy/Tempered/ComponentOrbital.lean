import Langlands.Endoscopy.Tempered.ComponentOrbitalStatement
import Langlands.Analysis.Local.QuotientCompatibleScaling
import Langlands.Analysis.Local.QuotientCompactOpenOrbitProof

noncomputable section
namespace Langlands.Endoscopy.Tempered
open MeasureTheory MeasureTheory.Measure TraceFormula QuotientIntegration HarmonicAnalysis Topology

universe m g i j

attribute [local instance high] quotientMeasurable
attribute [local instance] quotientBorel

namespace ComponentOrbital

/-- Integration over a finite partition of `Y` into the translates `a i (e X)` of
a measurably embedded subspace: when each translation preserves `ν` and every
point lies in exactly one translate, the integral of an integrable function
over `Y` is the sum over `i` of the integrals of `f ∘ a i ∘ e` against the
pullback measure `ν.comap e`. -/
theorem integral_partition {X : Type m} {Y : Type g}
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

/-- Every continuous compactly supported function on `D \ G`, for a closed
subgroup `D` with a right-invariant measure finite on compacts and positive on
opens, is the `D`-average of a continuous compactly supported function on `G`. -/
theorem exists_quotient_lift {G : Type g} [Group G] [TopologicalSpace G]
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

end ComponentOrbital
open ComponentOrbital

/-- The finite index formula `|J| · O^θ_{e δ}(f) = ∑ i, O^σ_δ(f_i)` of
`ComponentOrbitalStatement`, with `f_i(x) = f(a_i⁻¹ e(x) θ(a_i))`. -/
theorem componentOrbital : ComponentOrbitalStatement.{m,g,i,j} := by
  intro L _ _ _ _ _ _ _ G _ _ _ _ _ _ _ e μ ν _ _ he hμ I _ a ha σ θ hθ hσ δ
    P Q _ c hc hη J _ b hb ho f
  let C := twistedCentralizer σ δ
  let D := twistedCentralizer θ (e δ)
  have hD : IsClosed (D : Set G) :=
    isClosed_eq ((continuous_inv.mul continuous_const).mul hθ) continuous_const
  have hC : IsClosed (C : Set L) := by
    have hj : (C : Set L) = e ⁻¹' (D : Set G) := by
      ext x
      change x⁻¹ * δ * σ x = δ ↔ (e x)⁻¹ * e δ * θ (e x) = e δ
      rw [hσ, ← map_inv, ← map_mul, ← map_mul, he.injective.eq_iff]
    rw [hj]
    exact hD.preimage he.continuous
  have hc' : IsClosedEmbedding c := by
    apply IsClosedEmbedding.of_comp (g := D.subtype) IsEmbedding.subtypeVal
    rw [show D.subtype ∘ c = e ∘ C.subtype from funext hc]
    exact he.comp hC.isClosedEmbedding_subtypeVal
  let φ := twistedOrbitFunction θ (e δ) f
  have hφeq : φ = ⇑f ∘ twistedOrbitFunction θ (e δ) id := by
    funext q
    induction q using Quotient.inductionOn with
    | h x => rfl
  obtain ⟨F,hF,hFc,hφ⟩ := exists_quotient_lift D hD Q.center φ
    (by rw [hφeq]; exact f.continuous.comp ho.continuous)
    (by rw [hφeq]; exact f.hasCompactSupport.comp_isClosedEmbedding ho)
  let v := fun i j (x : L) => (b j : G) * (e x * a i)
  have hv (i : I) (j : J) : IsClosedEmbedding (v i j) :=
    (Homeomorph.mulLeft (b j : G)).isClosedEmbedding.comp
      ((Homeomorph.mulRight (a i)).isClosedEmbedding.comp he)
  let ψ := fun i => twistedOrbitFunction σ δ (fun x => f (twistedConj θ (a i) (e x)))
  have hψ (i : I) : ψ i = fun q => ∑ j, quotientAverage C P.center (F ∘ v i j) q := by
    funext q
    induction q using Quotient.inductionOn with
    | h x =>
      have hi : ψ i (Quotient.mk _ x) = φ (Quotient.mk _ (e x * a i)) := by
        change f (twistedConj θ (a i) (e (twistedConj σ x δ))) =
          f (twistedConj θ (e x * a i) (e δ))
        rw [← twistedConj_mul]
        simp only [twistedConj, map_mul, map_inv, hσ]
      rw [hi, ← hφ, quotientAverage_mk]
      let w := fun y : D => (y : G) * (e x * a i)
      have hw : IsClosedEmbedding w :=
        (Homeomorph.mulRight (e x * a i)).isClosedEmbedding.comp hD.isClosedEmbedding_subtypeVal
      have hInt := (hF.comp hw.continuous).integrable_of_hasCompactSupport
        (μ := Q.center) (hFc.comp_isClosedEmbedding hw)
      refine (integral_partition c hc'.measurableEmbedding P.center Q.center hη
        (fun j y => b j * y) (fun j => (Homeomorph.mulLeft (b j)).isClosedEmbedding.measurableEmbedding)
        (fun j => measurePreserving_mul_left _ _) hb (F ∘ w) hInt).trans ?_
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [quotientAverage_mk]
      apply integral_congr_ae
      filter_upwards with z
      simp only [Function.comp_apply, w, v, Subgroup.coe_mul, hc, map_mul, mul_assoc]
  have hsum (j : J) : (∑ i, ∫ x, F (v i j x) ∂μ) = ∫ y, F y ∂ν := by
    have hw := (Homeomorph.mulLeft (b j : G)).isClosedEmbedding
    have hi := (hF.comp hw.continuous).integrable_of_hasCompactSupport
      (μ := ν) (hFc.comp_isClosedEmbedding hw)
    exact (integral_partition e he.measurableEmbedding μ ν hμ (fun i y => y * a i)
      (fun i => (Homeomorph.mulRight (a i)).isClosedEmbedding.measurableEmbedding)
      (fun i => measurePreserving_mul_right _ _) ha _ hi).symm.trans
        (integral_mul_left_eq_self F (b j : G))
  have hterm (i : I) : (∫ q, ψ i q ∂P.quotient) = ∑ j, ∫ x, F (v i j x) ∂μ := by
    rw [hψ, integral_finsetSum _ (fun j _ => P.compatible.averaging_integrable _
      (hF.comp (hv i j).continuous) (hFc.comp_isClosedEmbedding (hv i j)))]
    exact Finset.sum_congr rfl fun j _ => P.compatible.integral_formula _
      (hF.comp (hv i j).continuous) (hFc.comp_isClosedEmbedding (hv i j))
  change (Fintype.card J : ℂ) * (∫ q, φ q ∂Q.quotient) = ∑ i, ∫ q, ψ i q ∂P.quotient
  rw [← hφ, Q.compatible.integral_formula F hF hFc, Finset.sum_congr rfl (fun i _ => hterm i),
    Finset.sum_comm]
  simp only [hsum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

end Langlands.Endoscopy.Tempered
