import Langlands.Representation.RealReductive.LanglandsClassification.TemperedOppositeCoefficientLimitStatement
import Langlands.Representation.RealReductive.LanglandsClassification.OppositeXiIntegrability

/-! # The open-chamber coefficient limit -/

set_option autoImplicit false

noncomputable section

namespace Langlands.RealReductive

open Filter Langlands.Archimedean MeasureTheory

open private isUnitary_of_temperedInducing from
  Langlands.Representation.RealReductive.LanglandsClassification.LanglandsQuotientUniqueFromInputs

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G}

/-- The open-chamber scalar coefficient limit for tempered normalized induction. -/
theorem temperedOppositeCoefficientLimit : TemperedOppositeCoefficientLimitStatement.{u, v, w} R := by
  intro hR P σ ν h
  let N := P.coverNbar (MonoidHom.id G)
  let Q := G ⧸ P.inducingSubgroup
  let : MeasurableSpace N := borel N
  let : BorelSpace N := ⟨rfl⟩
  let : MeasurableSpace Q := borel Q
  let : BorelSpace Q := ⟨rfl⟩
  refine ⟨P.oppositeHaar, P.isHaarMeasure_oppositeHaar hR, P.integral_oppositeCompactWeight hR, ?_⟩
  intro F₁ F₂ hF₁ hF₂ m H hH
  obtain ⟨S, hS⟩ := exists_minimal_refinement P
  have hu := isUnitary_of_temperedInducing P σ h.1
  obtain ⟨ε, C, hε, _, hmajor⟩ :=
    ParabolicPair.exists_rescaledOppositeCoefficient_majorant hS σ ν hR h.2 h.1 hu F₁ F₂ hF₁ hF₂ m
  have hint := (ParabolicPair.integrable_oppositeXiWeight hS hR hε).const_mul C
  obtain ⟨hcoeff, hlim⟩ := P.tendsto_rescaled_integral_of_dominated σ ν F₁ F₂ m H hH _
    hint ⟨0, ae_of_all _ fun n t ht => hmajor H hH t ht n⟩
  refine ⟨hcoeff, ?_⟩
  simpa only [P.rescale_induced_coefficient σ ν hR hu F₁ F₂ m] using hlim

end Langlands.RealReductive
