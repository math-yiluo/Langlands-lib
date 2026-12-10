import Langlands.Representation.RealReductive.LanglandsClassification.LanglandsQuotientConjugation
import Langlands.Representation.RealReductive.LanglandsClassification.LanglandsQuotientUniqueFromInputs

/-!
# Equivalence of quotients for compact-conjugate data

Transport of quotient maps and uniqueness for a fixed datum give the
compact-conjugate direction of Langlands quotient disjointness.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.RealReductive

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G}

/-- Two Langlands quotients for compact-conjugate data are equivalent
under the hypotheses of the fixed-datum uniqueness reduction. -/
def ConjugateLanglandsQuotientsStatement (R : RealReductiveGroup 𝔸 G) : Prop :=
  InductionBasicStatement.{u, v, w} →
  TemperedOppositeIntertwiningStatement.{u, v, w} R →
  TemperedOppositeCoefficientLimitStatement.{u, v, w} R →
  R.IsInnerType →
  ∀ (P : ParabolicPair R) (σ : HilbertRepresentation.{v, w} P.zeroLeviSubgroup) (ν : P.ComplexDual)
    (P' : ParabolicPair R) (σ' : HilbertRepresentation.{v, w} P'.zeroLeviSubgroup)
    (ν' : P'.ComplexDual) (Y Y' : GKModule.{u, v, max v w} R),
    IsLanglandsData P σ ν → IsLanglandsQuotient P σ ν Y →
    IsLanglandsQuotient P' σ' ν' Y' → IsKConjugateLanglandsData P σ ν P' σ' ν' →
    Y.IsEquivalent Y'

theorem conjugateLanglandsQuotients : ConjugateLanglandsQuotientsStatement.{u, v, w} R := by
  intro hBasic hIntegral hLimit hR P σ ν P' σ' ν' Y Y' hData hY hY' hConj
  have hTransport := (langlandsQuotientConjugation P σ ν P' σ' ν' Y' hConj).mpr hY'
  obtain ⟨_, _, _, _, Z, _, _, _, _, _, hUnique⟩ :=
    langlandsQuotientUniqueFromInputs hBasic hIntegral hLimit hR P σ ν hData
  obtain ⟨e, he⟩ := hUnique Y hY
  obtain ⟨e', he'⟩ := hUnique Y' hTransport
  refine ⟨e.trans e'.symm, ⟨fun k x => e'.injective ?_, fun A x => e'.injective ?_⟩⟩
  · change e' (e'.symm (e (Y.compactAction k x))) =
      e' (Y'.compactAction k (e'.symm (e x)))
    have h := he'.1 k (e'.symm (e x))
    change e' (Y'.compactAction k (e'.symm (e x))) =
      Z.compactAction k (e' (e'.symm (e x))) at h
    rw [e'.apply_symm_apply, h, e'.apply_symm_apply]
    exact he.1 k x
  · change e' (e'.symm (e (Y.lieAction A x))) =
      e' (Y'.lieAction A (e'.symm (e x)))
    have h := he'.2 A (e'.symm (e x))
    change e' (Y'.lieAction A (e'.symm (e x))) =
      Z.lieAction A (e' (e'.symm (e x))) at h
    rw [e'.apply_symm_apply, h, e'.apply_symm_apply]
    exact he.2 A x

end Langlands.RealReductive
