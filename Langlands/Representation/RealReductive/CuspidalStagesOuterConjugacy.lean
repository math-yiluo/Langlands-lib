import Langlands.Representation.RealReductive.CuspidalStagesSubrepresentation
import Langlands.Representation.RealReductive.LanglandsClassification.LanglandsQuotientInjectiveProof
import Langlands.Representation.RealReductive.Bridge.HarishChandraTransport
import Langlands.Representation.RealReductive.HilbertSubquotient
import Langlands.Representation.RealReductive.HarishChandraAdmissibility
import Langlands.Representation.RealReductive.KFiniteLaplacian
import Langlands.Representation.Archimedean.RealGKSubmodule

/-! # Outer Langlands data of two inductions sharing an irreducible representation -/

set_option autoImplicit false
noncomputable section

namespace Langlands.RealReductive

open Langlands.Archimedean
open private isUnitary_of_temperedInducing from
  Langlands.Representation.RealReductive.LanglandsClassification.LanglandsQuotientUniqueFromInputs

universe u v w

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup A G}

section Embedding

variable (R) {τ π : HilbertRepresentation.{v,w} G} (f : τ.Space →L[ℂ] π.Space)
  (hf : ∀ g x, f (τ.action g x) = π.action g (f x))

/-- The compact intertwiner on the canonical Harish-Chandra modules induced by
an intertwining continuous linear map. -/
def harishChandraCompactMap : (hilbertGKModule R τ).compactAction.IntertwiningMap
    (hilbertGKModule R π).compactAction where
  toLinearMap := harishChandraSpaceMap R f hf
  isIntertwining' k := by
    ext x
    exact Subtype.ext (hf k x.val)

include hf in
theorem admissible_of_hilbert_injection (hi : Function.Injective f)
    (ha : IsAdmissibleLC π.action R.maximalCompact) : IsAdmissibleLC τ.action R.maximalCompact := by
  have hK : IsAdmissibleGKModule (hilbertGKModule R π).compactAction :=
    finiteDimensional_gkIntertwiners R π.toFrechet ha (isHarishChandraModuleOf_harishChandra R _).1
  exact isAdmissibleLC_of_admissible_harishChandra R τ.toFrechet
    (isHarishChandraModuleOf_harishChandra R _).1
    (hK.of_injective (harishChandraCompactMap R f hf) (harishChandraSpaceMap_injective R f hf hi))

end Embedding

variable (P : ParabolicPair R) (σ : HilbertRepresentation.{v,w} P.zeroLeviSubgroup)
  (ν : P.ComplexDual)

private theorem normalizedInduction_opposite_opposite :
    P.opposite.opposite.normalizedInduction σ ν = P.normalizedInduction σ ν := by
  let F (a : A) (ha : a ∈ P.splitPart) (hs : ∀ Y ∈ R.lieAlgebra, a * Y = Y * a →
      ∀ H ∈ P.splitPart, H * Y = Y * H) :=
    ({P with regular := a, regular_mem := ha, regular_spec := hs} : ParabolicPair R).normalizedInduction σ ν
  have he (a b : A) (ha hb hsa hsb) (e : a = b) : F a ha hsa = F b hb hsb := by subst b; rfl
  exact he _ _ P.opposite.opposite.regular_mem P.regular_mem P.opposite.opposite.regular_spec
    P.regular_spec (neg_neg P.regular)

/-- An irreducible Hilbert representation injecting into the negative-chamber
induction gives a Langlands quotient for the opposite pair. -/
theorem langlandsQuotient_of_injection (hR : R.IsInnerType)
    (hd : IsLanglandsData P.opposite σ ν) {τ : HilbertRepresentation.{v, max v w} G}
    (ht : τ.IsIrreducible)
    (h : ∃ f : τ.Space →L[ℂ] (P.normalizedInduction σ ν).Space, Function.Injective f ∧
      ∀ g x, f (τ.action g x) = (P.normalizedInduction σ ν).action g (f x)) :
    IsLanglandsQuotient P.opposite σ ν (hilbertGKModule R τ) := by
  rw [← normalizedInduction_opposite_opposite] at h
  obtain ⟨f, hi, hf⟩ := h
  let π := P.opposite.opposite.normalizedInduction σ ν
  have hu := isUnitary_of_temperedInducing P.opposite σ hd.1
  have ha : IsAdmissibleLC π.action R.maximalCompact :=
    P.opposite.opposite.isAdmissible_normalizedInduction_of_isIrreducible σ ν hu hd.1.1
  have hat := admissible_of_hilbert_injection R (τ := τ) (π := π) f hf hi ha
  have hc := isHarishChandraModuleOf_harishChandra R τ.toFrechet
  have hirr : (hilbertGKModule R τ).IsIrreducible :=
    (isTopologicallyIrreducibleLC_iff_isIrreducibleGKModule hat hc).mp ht
  refine oppositeInductionSubmodule inductionBasicStatement normalizedInductionSmoothComparison
    (temperedOppositeIntertwining R) temperedOppositeCoefficientLimit hR P.opposite σ ν hd
    (hilbertGKModule R τ) hirr (harishChandraSpaceMap R (π₁ := τ) (π₂ := π) f hf)
    ⟨?_, ?_⟩ (harishChandraSpaceMap_injective R f hf hi)
  · intro k x
    exact Subtype.ext (hf k x.val)
  · exact harishChandraSpaceMap_lie R f hf hc (isHarishChandraModuleOf_harishChandra R π.toFrechet)

namespace CuspidalInductionSummands

variable {P ν} {P' : ParabolicPair R} {ν' : P'.ComplexDual}
  {δ : HilbertRepresentation.{v, max v w} P.zeroLeviSubgroup}
  {δ' : HilbertRepresentation.{v, max v w} P'.zeroLeviSubgroup}
  {d : CuspidalInductionStages P δ ν} {d' : CuspidalInductionStages P' δ' ν'}
  (S : CuspidalInductionSummands d) (S' : CuspidalInductionSummands d') (i : Fin S.count)
  (j : Fin S'.count)

/-- A common irreducible source forces conjugacy of the outer Langlands data.
The two embeddings need only be injective continuous intertwiners. -/
theorem outer_conjugacy (hR : R.IsInnerType) {τ : HilbertRepresentation.{v, max v w} G}
    (ht : τ.IsIrreducible)
    (h : ∃ f : τ.Space →L[ℂ] (S.induce i).Space, Function.Injective f ∧
      ∀ g x, f (τ.action g x) = (S.induce i).action g (f x))
    (h' : ∃ f : τ.Space →L[ℂ] (S'.induce j).Space, Function.Injective f ∧
      ∀ g x, f (τ.action g x) = (S'.induce j).action g (f x)) :
    IsKConjugateLanglandsData d.refiningParabolic.opposite (S.outerCoefficient i) d.refiningExponent
      d'.refiningParabolic.opposite (S'.outerCoefficient j) d'.refiningExponent := by
  have hq := langlandsQuotient_of_injection d.refiningParabolic (S.outerCoefficient i)
    d.refiningExponent hR (S.opposite_data i) ht h
  have hq' := langlandsQuotient_of_injection d'.refiningParabolic (S'.outerCoefficient j)
    d'.refiningExponent hR (S'.opposite_data j) ht h'
  exact (langlandsQuotientInjective R hR _ _ _ _ _ _ _ _ (S.opposite_data i)
    (S'.opposite_data j) hq hq').mp ⟨LinearEquiv.refl ℂ _, fun _ _ => rfl, fun _ _ => rfl⟩

end CuspidalInductionSummands
end Langlands.RealReductive
