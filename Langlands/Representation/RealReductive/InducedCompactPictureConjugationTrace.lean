import Langlands.Representation.RealReductive.InducedCompactPictureTraceIntegral
import Langlands.Representation.RealReductive.ParabolicLeviLangSubstitution

/-! # The compact-picture trace on conjugates of the Levi slice -/

noncomputable section

open Function MeasureTheory MeasureTheory.Measure Langlands.Analysis.OperatorIdeals
open scoped CompactlySupported NNReal

set_option autoImplicit false

namespace Langlands.RealReductive.ParabolicPair

universe u v w

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A] [TopologicalSpace A]
  [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup A G} (P : ParabolicPair R)

attribute [local instance] RealReductiveGroup.maximalCompactMeasurableSpace
  RealReductiveGroup.maximalCompactBorelSpace

/-- Conjugate the Levi element by the product of the compact and nilradical coordinates. -/
def leviNilradicalConjugation (p : R.maximalCompact × (P.leviSlice × P.nilradicalSubgroup)) :
    R.zeroGroup :=
  let k := (R.maximalCompactZeroGroupEquiv p.1 : R.zeroGroup)
  let n : R.zeroGroup := ⟨p.2.2, P.nilradicalSubgroup_le_zeroGroup p.2.2.property⟩
  (k * n) * (p.2.1 : R.zeroGroup) * (k * n)⁻¹

variable (δ : HilbertRepresentation.{v, w} P.zeroLeviSubgroup) (ν : P.ComplexDual)

/-- The scalar compact-picture trace integrand after substituting the nilradical Lang map. -/
def inducedCompactPictureConjugationIntegrand (f : C_c(R.zeroGroup, ℂ))
    (p : R.maximalCompact × (P.leviSlice × P.nilradicalSubgroup)) : ℂ :=
  let z : P.leviSubgroup := ⟨(p.2.1 : R.zeroGroup), p.2.1.property⟩
  f (P.leviNilradicalConjugation p) *
    Complex.exp (ν (P.splitCoord z) + (P.rho (P.splitCoord z) : ℂ)) *
    operatorTrace (δ.action (P.zeroLeviPart z))

variable [FiniteDimensional ℂ δ.Space]

theorem inducedCompactPictureTraceIntegrand_comp_langMap (f : C_c(R.zeroGroup, ℂ)) :
    P.inducedCompactPictureTraceIntegrand δ ν f ∘ Prod.map id P.leviNilradicalLangMap =
      P.inducedCompactPictureConjugationIntegrand δ ν f := by
  funext ⟨k, z, n⟩
  rw [comp_apply]
  change P.inducedCompactPictureTraceIntegrand δ ν f
    (k, z, P.nilradicalLangMap ⟨(z : R.zeroGroup), z.property⟩ n) = _
  rw [P.inducedCompactPictureTraceIntegrand_apply]
  dsimp only [inducedCompactPictureConjugationIntegrand]
  congr 3
  apply Subtype.ext
  change _ * (_ * (P.nilradicalLangMap ⟨(z : R.zeroGroup), z.property⟩ n : G)) * _⁻¹ =
    ((R.maximalCompactZeroGroupEquiv k : R.zeroGroup) : G) * (n : G) * (z : G) *
      (((R.maximalCompactZeroGroupEquiv k : R.zeroGroup) : G) * (n : G))⁻¹
  rw [P.coe_nilradicalLangMap]
  group

variable [MeasurableSpace R.zeroGroup] [BorelSpace R.zeroGroup]
  [MeasurableSpace P.nilradicalSubgroup] [BorelSpace P.nilradicalSubgroup]
  (μL : Measure P.leviSlice) [IsHaarMeasure μL]
  (μN : Measure P.nilradicalSubgroup) [IsHaarMeasure μN]

/-- The compact-picture trace is an absolutely convergent integral over Levi conjugates,
using the Levi measure weighted by the nilradical Lang Jacobian and the scalar of the
forward Haar formula. -/
theorem exists_pos_map_and_hasTraceOn_inducedCompactPictureConjugationIntegrand
    (μ : Measure R.zeroGroup) [IsHaarMeasure μ] (hR : R.IsConnectedRealPoints) (hδ : δ.IsUnitary) :
    ∃ c : ℝ≥0, 0 < c ∧
      μ = c • Measure.map P.inducingSliceCompactMul ((μL.prod μN).prod R.maximalCompactHaar) ∧
      ∀ {χ : R.splitComponent →* ℂˣ} (f : TestFunction R χ),
        let hI := connectedRealPointsInnerType A G R hR
        let w := globalTestWeight (R.zeroReductive hI) (globalTestFunction_restrictToZeroGroup hI f)
        let I := P.inducedCompactPictureConjugationIntegrand δ ν w
        let σ := R.maximalCompactHaar.prod ((μL.withDensity P.leviNilradicalLangDensity).prod μN)
        Integrable I σ ∧
          HasTraceOn (P.normalizedInduction δ ν).action R.zeroGroup μ f
            (((c : ℝ) : ℂ) * ∫ p, I p ∂σ) := by
  let := R.locallyCompactSpace_zeroGroup
  let := R.secondCountableTopology_zeroGroup
  let := R.locallyCompactSpace
  let := R.secondCountableTopology
  let : LocallyCompactSpace P.leviSlice := P.isClosed_leviSlice.locallyCompactSpace
  let : SecondCountableTopology P.leviSlice :=
    TopologicalSpace.Subtype.secondCountableTopology (P.leviSlice : Set R.zeroGroup)
  have hN : IsClosed (P.nilradicalSubgroup : Set G) := by
    convert P.isClosed_contractUnits.preimage R.isEmbedding.continuous using 1
    ext n
    exact P.toUnits_mem_contractUnits_iff.symm
  let : LocallyCompactSpace P.nilradicalSubgroup := hN.locallyCompactSpace
  let : SecondCountableTopology P.nilradicalSubgroup :=
    TopologicalSpace.Subtype.secondCountableTopology (P.nilradicalSubgroup : Set G)
  let μJ := μL.withDensity P.leviNilradicalLangDensity
  let : SigmaFinite μJ := SigmaFinite.withDensity_of_ne_top' (fun _ => ENNReal.ofReal_ne_top)
  have hmap := (MeasurePreserving.id R.maximalCompactHaar).prod
    (P.measurePreserving_leviNilradicalLangMap hR μL μN)
  let hI := connectedRealPointsInnerType A G R hR
  obtain ⟨c, hc, hμ, h⟩ := P.exists_pos_map_and_hasTraceOn_inducedCompactPictureTraceIntegrand
    δ ν μL μN μ hI hδ
  refine ⟨c, hc, hμ, fun {χ} f => ?_⟩
  obtain ⟨hi, ht⟩ := h f
  dsimp only at hi ht ⊢
  let w := globalTestWeight (R.zeroReductive hI) (globalTestFunction_restrictToZeroGroup hI f)
  let F := P.inducedCompactPictureTraceIntegrand δ ν w
  have hcomp := hmap.integrable_comp_of_integrable hi
  rw [P.inducedCompactPictureTraceIntegrand_comp_langMap] at hcomp
  refine ⟨hcomp, ?_⟩
  have hint : ∫ p, P.inducedCompactPictureConjugationIntegrand δ ν w p
      ∂(R.maximalCompactHaar.prod (μJ.prod μN)) =
      ∫ p, F p ∂(R.maximalCompactHaar.prod (μL.prod μN)) := by
    rw [← P.inducedCompactPictureTraceIntegrand_comp_langMap]
    have hm : AEStronglyMeasurable F
        (Measure.map (Prod.map id P.leviNilradicalLangMap) (R.maximalCompactHaar.prod (μJ.prod μN))) := by
      rw [hmap.map_eq]
      exact hi.aestronglyMeasurable
    have he := integral_map hmap.measurable.aemeasurable hm
    rw [hmap.map_eq] at he
    exact he.symm
  rw [hint, integral_prod F hi]
  have hiter : (∫ k, ∫ x, F (k, x) ∂(μL.prod μN) ∂R.maximalCompactHaar) =
      ∫ k, ∫ z, ∫ n, F (k, z, n) ∂μN ∂μL ∂R.maximalCompactHaar := by
    apply integral_congr_ae
    filter_upwards [hi.prod_right_ae] with k hk
    exact integral_prod _ hk
  rw [hiter]
  exact ht

/-- The compact-picture trace is an absolutely convergent integral over Levi conjugates,
using the Levi measure weighted by the nilradical Lang Jacobian. -/
theorem exists_pos_hasTraceOn_inducedCompactPictureConjugationIntegrand
    (μ : Measure R.zeroGroup) [IsHaarMeasure μ] (hR : R.IsConnectedRealPoints) (hδ : δ.IsUnitary) :
    ∃ c : ℝ≥0, 0 < c ∧
      ∀ {χ : R.splitComponent →* ℂˣ} (f : TestFunction R χ),
        let hI := connectedRealPointsInnerType A G R hR
        let w := globalTestWeight (R.zeroReductive hI) (globalTestFunction_restrictToZeroGroup hI f)
        let I := P.inducedCompactPictureConjugationIntegrand δ ν w
        let σ := R.maximalCompactHaar.prod ((μL.withDensity P.leviNilradicalLangDensity).prod μN)
        Integrable I σ ∧
          HasTraceOn (P.normalizedInduction δ ν).action R.zeroGroup μ f
            (((c : ℝ) : ℂ) * ∫ p, I p ∂σ) := by
  obtain ⟨c, hc, _, h⟩ :=
    P.exists_pos_map_and_hasTraceOn_inducedCompactPictureConjugationIntegrand δ ν μL μN μ hR hδ
  exact ⟨c, hc, fun f => h f⟩

end Langlands.RealReductive.ParabolicPair
