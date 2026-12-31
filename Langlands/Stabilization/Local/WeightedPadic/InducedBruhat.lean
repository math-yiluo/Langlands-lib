import Langlands.Representation.Aubert.General.NormalizedInductionUnitarity
import Langlands.Representation.Induction.CompactQuotientDuality

/-! # Change of automorphism in the positive form on smooth induction -/

noncomputable section
open MeasureTheory MeasureTheory.Measure Langlands.Induction
open scoped NNReal

namespace Langlands.Stabilization.Local.WeightedPadic.InducedSections

variable {G : Type*} [Group G] [TopologicalSpace G] [NonarchimedeanGroup G]
  [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  (P : Subgroup G) [LocallyCompactSpace P] [CompactSpace (LeftQuotient P)]

omit [LocallyCompactSpace G] [T2Space G] [CompactSpace (LeftQuotient P)] in
private theorem changed_density (e : G ≃ₜ* G) (a : P ≃ₜ* P)
    (ha : ∀ q : P, (a q : G) = e q)
    (β : G → ℝ) (hB : ∀ x : G, ∫ q : P, β ((q : G)⁻¹ * x) ∂haar = 1) (x : G) :
    ∫ q : P, (mulEquivHaarChar a : ℝ) * β (e ((q : G)⁻¹ * x)) ∂haar = 1 := by
  have hh := mulEquivHaarChar_smul_integral_map (haar : Measure P)
    (f := fun q : P => β ((q : G)⁻¹ * e x)) a
  have hm : MeasurableEmbedding a := a.toHomeomorph.toMeasurableEquiv.measurableEmbedding
  rw [hB, hm.integral_map] at hh
  rw [integral_const_mul]
  simp only [map_mul, map_inv]
  simpa only [ha, NNReal.smul_def, smul_eq_mul] using hh

/-- A twist acting on coefficient pairings by the Haar character of its restriction
preserves the integral form, even if it moves the chosen Bruhat function. -/
theorem exists_twisted_form (hP : IsClosed (P : Set G))
    (hG : ∀ g : G, modularCharacter g = 1) (e : G ≃ₜ* G) (a : P ≃ₜ* P)
    (he : mulEquivHaarChar e = 1) (ha : ∀ q : P, (a q : G) = e q)
    {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (σ : Representation ℂ P V) (b : InnerProductSpace.Core ℂ V)
    (hc : ∀ (f j : SmoothFunctions P σ) (q : P) (x : G),
      b.inner (eval P σ f ((q : G) * x)) (eval P σ j ((q : G) * x)) =
        ((modularCharacter q : ℝ) : ℂ) * b.inner (eval P σ f x) (eval P σ j x))
    {ρ : Representation ℂ G W} (i : ρ.IntertwiningMap (smoothInduced P σ))
    (hi : Function.Injective i) (T : W → W)
    (hT : ∀ v w x, b.inner (eval P σ (i (T v)) (e x)) (eval P σ (i (T w)) (e x)) =
      ((mulEquivHaarChar a : ℝ) : ℂ) * b.inner (eval P σ (i v) x) (eval P σ (i w) x)) :
    ∃ H : InvariantPositiveForm ρ, ∀ v w, H.inner (T v) (T w) = H.inner v w := by
  obtain ⟨γ, β, U, hγ, hγs, hβ, hβs, hn, hU, h1, hpos, hA, hB⟩ :=
    exists_bruhat_functions P hP
  let φ (f j : SmoothFunctions P σ) (x : G) := b.inner (eval P σ f x) (eval P σ j x)
  have hφ (f j : SmoothFunctions P σ) : Continuous (φ f j) :=
    (pairing_isLocallyConstant P σ b f j).continuous
  have key (f j : SmoothFunctions P σ) (δ : G → ℝ) (hδ : Continuous δ)
      (hs : HasCompactSupport δ) (hd : ∀ x : G, ∫ q : P, δ ((q : G)⁻¹ * x) ∂haar = 1) :
      ∫ x, (δ x : ℂ) * φ f j x ∂haar = ∫ k : (⊤ : Subgroup G), φ f j k ∂bruhatMeasure β := by
    have cmp := fun (δ : G → ℝ) (hδ : Continuous δ) (hs : HasCompactSupport δ)
        (hd : ∀ x : G, ∫ q : P, δ ((q : G)⁻¹ * x) ∂haar = 1) =>
      integral_bruhat_eq P hP haar haar (fun q => (modularCharacter q : ℝ))
        (continuous_modularCharacter_of_isClosed P hP) modularCharacter_inv_mul_self
        δ γ hδ hs hγ hγs hA hd (φ f j) (hφ f j) (hc f j)
    rw [integral_bruhatMeasure β hβ.measurable hn (φ f j)]
    exact (cmp δ hδ hs hd).trans (cmp β hβ hβs hB).symm
  have hpair (f j : SmoothFunctions P σ) (g : G) :
      Integrable (fun k : (⊤ : Subgroup G) => φ f j ((k : G) * g)) (bruhatMeasure β) ∧
      (∫ k : (⊤ : Subgroup G), φ f j ((k : G) * g) ∂bruhatMeasure β) =
        ∫ k : (⊤ : Subgroup G), φ f j k ∂bruhatMeasure β := by
    refine ⟨(integrable_bruhatMeasure_iff β hβ.measurable hn (fun x => φ f j (x * g))).mpr ?_, ?_⟩
    · exact ((Complex.continuous_ofReal.comp hβ).mul
        ((hφ f j).comp (continuous_id.mul continuous_const))).integrable_of_hasCompactSupport
        ((hβs.comp_left Complex.ofReal_zero).mul_right)
    · have h := Induction.integral_mul_right_haar (fun x => (β (x * g⁻¹) : ℂ) * φ f j x) g
      rw [hG g, NNReal.coe_one, one_smul] at h
      simp only [mul_inv_cancel_right] at h
      refine (integral_bruhatMeasure β hβ.measurable hn (fun x => φ f j (x * g))).trans
        (h.trans (key f j (fun x => β (x * g⁻¹)) (hβ.comp (continuous_id.mul continuous_const))
          (hβs.comp_homeomorph (Homeomorph.mulRight g⁻¹)) ?_))
      intro x
      simpa only [mul_assoc] using hB (x * g⁻¹)
  let H := integralInvariantPositiveForm_of_pos P σ b ⊤ (bruhatMeasure β)
    (bruhatMeasure_pos β hβ.measurable U hU h1 hpos) hpair
  refine ⟨H.comap i hi, ?_⟩
  intro v w
  change (∫ k : (⊤ : Subgroup G), φ (i (T v)) (i (T w)) k ∂bruhatMeasure β) =
    ∫ k : (⊤ : Subgroup G), φ (i v) (i w) k ∂bruhatMeasure β
  rw [integral_bruhatMeasure β hβ.measurable hn (φ (i (T v)) (i (T w)))]
  have hmap := mulEquivHaarChar_smul_map (haar : Measure G) e
  rw [he, one_smul] at hmap
  have h := e.toHomeomorph.toMeasurableEquiv.measurableEmbedding.integral_map
    (μ := (haar : Measure G)) (fun x => (β x : ℂ) * φ (i (T v)) (i (T w)) x)
  change (∫ x, _ ∂(haar : Measure G).map e) = ∫ x, (β (e x) : ℂ) * φ (i (T v)) (i (T w)) (e x) ∂haar at h
  rw [hmap] at h
  rw [h]
  refine Eq.trans ?_ (key (i v) (i w) (fun x => (mulEquivHaarChar a : ℝ) * β (e x))
    (continuous_const.mul (hβ.comp e.continuous)) (hβs.comp_homeomorph e.toHomeomorph).mul_left
    (changed_density P e a ha β hB))
  apply integral_congr_ae
  filter_upwards with x
  simp only [φ, hT, Complex.ofReal_mul, mul_assoc, mul_left_comm]

end Langlands.Stabilization.Local.WeightedPadic.InducedSections
