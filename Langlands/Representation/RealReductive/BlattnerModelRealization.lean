import Langlands.Representation.RealReductive.CompactCartanSplitCenter
import Langlands.Representation.RealReductive.DiscreteSeriesCartanMomentRecognition
import Langlands.Representation.RealReductive.DiscreteSeriesRegularCharacterStatement
import Langlands.Representation.RealReductive.FinitelyGeneratedAdmissibleGKFiniteLengthReductionProof
import Langlands.Representation.RealReductive.FullSliceBlattnerRealization
import Langlands.Representation.RealReductive.IrreducibleAdmissibleCharactersProof
import Langlands.Representation.RealReductive.UnitaryAdmissibility

/-! # Realization of discrete-series parameters from Blattner models -/

noncomputable section

open MeasureTheory
open scoped TensorProduct

set_option autoImplicit false

namespace Langlands.RealReductive

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup A G}

namespace RealReductiveGroup

variable {𝔱 : LieSubalgebra ℝ R.lieAlgebra} {lam : 𝔱 →ₗ[ℝ] ℂ}

/-- Every regular parameter on this compact Cartan has an algebraic Blattner model. -/
def HasBlattnerModels (S : RealReductiveGroup A G) (𝔟 : LieSubalgebra ℝ S.lieAlgebra) : Prop :=
  ∀ μ₀ : 𝔟 →ₗ[ℝ] ℂ, S.IsHarishChandraParameter 𝔟 μ₀ → S.IsRegularParameter 𝔟 μ₀ →
    ∃ X : GKModule.{u,v,w} S, S.IsBlattnerModel 𝔟 μ₀ X

variable [ConnectedSpace G]

/-- Construct the model on an integral cover and descend to the original group. -/
theorem hasBlattnerModels_of_integralCover (h𝔱 : R.IsCompactCartan 𝔱)
    (hbuild : IntegralBlattnerConstructionStatement.{u,v,w})
    (hcover : CompactCartanIntegralCoverStatement R)
    (hdesc : BlattnerModelDescentStatement.{u,v,w} R) : R.HasBlattnerModels.{u,v,w} 𝔱 := by
  exact exists_blattnerModel_of_integralCover hbuild hcover hdesc inferInstance 𝔱 h𝔱

variable [MeasurableSpace R.zeroGroup] [BorelSpace R.zeroGroup]

/-- Globalize one algebraic model. Strict coinvariants supply square integrability
and the Blattner spectrum supplies the compact Cartan formula for a regular trace. -/
theorem IsBlattnerModel.exists_discreteSeriesOfParameter_of_regularCharacter (h𝔱 : R.IsCompactCartan 𝔱)
    (hlam : R.IsHarishChandraParameter 𝔱 lam) (hr : R.IsRegularParameter 𝔱 lam)
    {X : GKModule.{u,v,w} R} (hX : R.IsBlattnerModel 𝔱 lam X)
    {μ : Measure R.zeroGroup} (hμ : μ.IsHaarMeasure)
    (hsq : StrictCoinvariantSquareIntegrabilityStatement.{u,v,w} R)
    (htrace : BlattnerCartanTraceStatement.{u,v,w} R)
    (hreg : DiscreteSeriesRegularCharacterStatement.{u,v,w} R) :
    ∃ π : HilbertRepresentation.{v,w} G, R.IsDiscreteSeriesOfParameter 𝔱 lam μ π := by
  obtain ⟨hi, ha, ⟨b, hb⟩, hstrict, hspec, _⟩ := hX
  obtain ⟨π, e, hg⟩ := UnitaryCompletion.exists_isUnitaryGlobalization b X.compatible ha
    (fun Y => hb ((1 : ℂ) ⊗ₜ[ℝ] Y) ⟨Y, rfl⟩)
  have hirr := hg.isIrreducible hi
  have hhc := isHarishChandraModuleOf_harishChandra R π.toFrechet
  have hI := R.isInnerType_of_connectedSpace
  have hfull := R.zeroGroup_eq_top_of_isCompactCartan h𝔱
  have hdisc : IsDiscreteSeries R π μ := by
    apply hsq hI hfull π hirr hg.1 _ _ hhc _ μ hμ
    exact hstrict.of_surjective e.toLinearMap e.surjective hg.map_lie
  have hadm := R.isAdmissible_of_isIrreducible_isUnitary π hirr hg.1
  obtain ⟨ω, _, hω⟩ := (irreducibleAdmissibleCharacters A G R π.toFrechet hirr hadm).1
  have hsplit (a : R.splitComponent) (x : π.Space) :
      π.action (a : G) x = (↑(((1 : R.splitComponent →* ℂˣ) a)⁻¹) : ℂ) • x := by
    have ha₁ : (a : G) = 1 := R.eq_one_of_mem_zeroGroup_of_mem_splitComponent hI
      (hfull.symm ▸ Subgroup.mem_top _) a.property
    simp [ha₁]
  obtain ⟨Θ, hΘ, _⟩ := hreg hI μ hμ π 1 ω hirr hdisc hsplit hω
  exact ⟨π, h𝔱, hlam, hr, hμ, hirr, hdisc, 1, Θ, hΘ, htrace inferInstance 𝔱 h𝔱 lam hlam hr μ hμ
    π hirr hg.1 _ _ hhc (hspec.of_equiv e hg.map_lie) Θ hΘ⟩

/-- Realization for all regular parameters on the fixed compact Cartan, at the given
Haar measure, from the corresponding family of algebraic models. -/
theorem HasBlattnerModels.realize (hmodels : R.HasBlattnerModels.{u,v,w} 𝔱)
    (h𝔱 : R.IsCompactCartan 𝔱) {μ : Measure R.zeroGroup} (hμ : μ.IsHaarMeasure)
    (hsq : StrictCoinvariantSquareIntegrabilityStatement.{u,v,w} R)
    (htrace : BlattnerCartanTraceStatement.{u,v,w} R)
    (hreg : DiscreteSeriesRegularCharacterStatement.{u,v,w} R) :
    R.HasDiscreteSeriesParameterRealization.{u,v,w} 𝔱 μ := by
  intro ν hν hr
  obtain ⟨X, hX⟩ := hmodels ν hν hr
  exact hX.exists_discreteSeriesOfParameter_of_regularCharacter h𝔱 hν hr hμ hsq htrace hreg

end RealReductiveGroup
end Langlands.RealReductive
