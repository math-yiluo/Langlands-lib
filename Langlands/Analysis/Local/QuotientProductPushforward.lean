import Langlands.Analysis.Local.QuotientNormalizingFunction
import Langlands.Analysis.Local.QuotientCompactOpenOrbitProof

/-! # Product integration on compatible left quotients -/

noncomputable section

namespace Langlands.QuotientIntegration

open MeasureTheory MeasureTheory.Measure Topology
open scoped ENNReal NNReal

universe u v w

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {M : Type v} [Group M] [TopologicalSpace M] [IsTopologicalGroup M]
  {X : Type w}
  (A : Subgroup M) (H : Subgroup G) (ι : M →ₜ* G) (t : X → G)

/-- The map `(A m, x) ↦ H (ι(m) t(x))` for a parameterized factorization. -/
def quotientProductMap (hι : ∀ a : A, ι a.val ∈ H) (p : LeftQuotient A × X) :
    LeftQuotient H :=
  descend A (fun m : M => fun x : X => leftQuotientMap H (ι m * t x)) (by
    intro a m
    funext x
    rw [map_mul, mul_assoc]
    exact leftQuotientMap_subgroup_mul H ⟨ι a.val, hι a⟩ _) p.1 p.2

omit [IsTopologicalGroup G] [IsTopologicalGroup M] in
@[simp] theorem quotientProductMap_mk (hι : ∀ a : A, ι a.val ∈ H) (m : M) (x : X) :
    quotientProductMap A H ι t hι (leftQuotientMap A m, x) =
      leftQuotientMap H (ι m * t x) := rfl

theorem continuous_quotientProductMap [TopologicalSpace X] (ht : Continuous t)
    (hι : ∀ a : A, ι a.val ∈ H) : Continuous (quotientProductMap A H ι t hι) := by
  apply ((leftQuotient_isOpenQuotientMap A).prodMap
    (IsOpenQuotientMap.id (X := X))).isQuotientMap.continuous_iff.mpr
  exact continuous_quotient_mk'.comp ((ι.continuous.comp continuous_fst).mul
    (ht.comp continuous_snd))

variable [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
  [T2Space M] [LocallyCompactSpace M] [SecondCountableTopology M]
  [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
  [MeasurableSpace G] [BorelSpace G] [MeasurableSpace M] [BorelSpace M]
  [MeasurableSpace A] [BorelSpace A] [MeasurableSpace H] [BorelSpace H]
  [MeasurableSpace (LeftQuotient A)] [BorelSpace (LeftQuotient A)]
  [MeasurableSpace (LeftQuotient H)] [BorelSpace (LeftQuotient H)]

/-- A product formula for the ambient measure pushes to the compatible quotient measures
with the same scalar when the subgroup measures are transported along the factor embedding. -/
theorem quotientMeasure_eq_smul_map_product
    (hA : IsClosed (A : Set M)) (hH : IsClosed (H : Set G)) (ht : Continuous t)
    (e : A ≃ₜ* H) (he : ∀ a : A, (e a).val = ι a.val)
    (μM : Measure M) [IsFiniteMeasureOnCompacts μM]
    (μG : Measure G) [IsFiniteMeasureOnCompacts μG]
    (μA : Measure A) [IsFiniteMeasureOnCompacts μA] [μA.IsMulRightInvariant]
    (μH : Measure H) [μH.IsHaarMeasure] [μH.IsMulRightInvariant]
    (hmap : μA.map e = μH) (μX : Measure X) [SFinite μX]
    (νA : Measure (LeftQuotient A)) (νH : Measure (LeftQuotient H))
    (hνA : IsCompatible A μM μA νA) (hνH : IsCompatible H μG μH νH)
    (c : ℝ≥0) (hG : μG = c • (μM.prod μX).map (fun p : M × X => ι p.1 * t p.2)) :
    νH = c • (νA.prod μX).map (quotientProductMap A H ι t (fun a => he a ▸ (e a).property)) := by
  let : SecondCountableTopology (LeftQuotient A) :=
    (leftQuotient_isOpenQuotientMap A).secondCountableTopology
  let : LocallyCompactSpace (LeftQuotient A) := leftQuotient_locallyCompactSpace A
  let : νA.Regular := hνA.regular
  let qmap := quotientProductMap A H ι t (fun a => he a ▸ (e a).property)
  let prodMap : M × X → G := fun p => ι p.1 * t p.2
  have hprodMap : Measurable prodMap :=
    ((ι.continuous.comp continuous_fst).mul (ht.comp continuous_snd)).measurable
  have hqmap : Measurable qmap := (continuous_quotientProductMap A H ι t ht _).measurable
  obtain ⟨ρ, _, hρ, _⟩ := exists_continuous_isNormalizingFunction H hH μH
  let b (g : G) : ℝ≥0∞ := ρ g
  apply Measure.ext_of_lintegral
  intro f hf
  let F (g : G) : ℝ≥0∞ := f (leftQuotientMap H g) * b g
  have hF : Measurable F := (hf.comp continuous_quotient_mk'.measurable).mul hρ.measurable
  have hslice (x : X) : (∫⁻ m, F (ι m * t x) ∂μM) =
      ∫⁻ q, f (qmap (q, x)) ∂νA := by
    rw [hνA.lintegral_eq_lintegral_quotientAverageENNReal hA (fun m => F (ι m * t x))
      (hF.comp (ι.continuous.mul_const (t x)).measurable)]
    apply lintegral_congr
    intro q
    induction q using Quotient.inductionOn with
    | h m =>
      rw [quotientAverageENNReal_mk]
      change (∫⁻ a : A, F (ι (a.val * m) * t x) ∂μA) =
        f (leftQuotientMap H (ι m * t x))
      let g := ι m * t x
      have hmul (a : A) : ι (a.val * m) * t x = (e a).val * g := by
        rw [map_mul, he, mul_assoc]
      simp_rw [hmul, F, leftQuotientMap_subgroup_mul]
      have hb : Measurable (fun a : A => b ((e a).val * g)) :=
        hρ.measurable.comp ((continuous_subtype_val.comp e.continuous).mul_const g).measurable
      rw [lintegral_const_mul _ hb]
      calc
        f (leftQuotientMap H g) * (∫⁻ a : A, b ((e a).val * g) ∂μA) =
            f (leftQuotientMap H g) * (∫⁻ h : H, b (h.val * g) ∂μH) := by
          rw [← hmap]
          congr 1
          exact (lintegral_map_equiv (fun h : H => b (h.val * g))
            e.toHomeomorph.toMeasurableEquiv).symm
        _ = _ := by rw [hρ.lintegral_eq_one, mul_one]
  calc (∫⁻ q, f q ∂νH) = ∫⁻ g, F g ∂μG := hνH.lintegral_eq_lintegral_mul_comp hH hρ hf
    _ = (c : ℝ≥0∞) * ∫⁻ x, ∫⁻ m, F (ι m * t x) ∂μM ∂μX := by
      rw [hG, lintegral_smul_measure, lintegral_map hF hprodMap]
      rw [lintegral_prod_symm (fun p => F (prodMap p)) (hF.comp hprodMap).aemeasurable]
      rfl
    _ = (c : ℝ≥0∞) * ∫⁻ x, ∫⁻ q, f (qmap (q, x)) ∂νA ∂μX := by simp_rw [hslice]
    _ = ∫⁻ q, f q ∂(c • (νA.prod μX).map qmap) := by
      rw [lintegral_smul_measure, lintegral_map hf hqmap,
        lintegral_prod_symm (fun p => f (qmap p)) (hf.comp hqmap).aemeasurable]
      rfl

end Langlands.QuotientIntegration
