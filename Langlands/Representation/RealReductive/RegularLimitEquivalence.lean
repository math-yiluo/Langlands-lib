import Langlands.Representation.RealReductive.DiscreteSeriesZeroTranslation
import Langlands.Representation.RealReductive.FullSliceCharacterSum
import Langlands.Representation.RealReductive.ConnectedCartanMomentLocalization

/-! # Uniqueness of the Harish-Chandra module of a regular limit -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Langlands.Archimedean Langlands.LinearLieGroup
open scoped Classical Langlands.RealReductive
namespace Langlands.RealReductive.RealReductiveGroup
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
universe u v w
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G}
  {t : LieSubalgebra ℝ R.lieAlgebra} {Δ : Set (t →ₗ[ℝ] ℂ)} {lam : t →ₗ[ℝ] ℂ}
  {δ π : HilbertRepresentation.{v,w} G}
set_option maxHeartbeats 1400000

/-- All limits at these data have equivalent Harish-Chandra modules. -/
def HasUniqueLimitModule (R : RealReductiveGroup A G) (t : LieSubalgebra ℝ R.lieAlgebra)
    (lam : t →ₗ[ℝ] ℂ) (Δ : Set (t →ₗ[ℝ] ℂ)) : Prop :=
  ∀ δ π : HilbertRepresentation.{v,w} G, R.IsLimitOfDiscreteSeries t lam Δ δ →
    R.IsLimitOfDiscreteSeries t lam Δ π → (hilbertGKModule R δ).IsEquivalent (hilbertGKModule R π)

variable [ConnectedSpace G]
open private hasGlobalCharacter_of_unitary_irreducible from Langlands.Representation.RealReductive.FullSliceCharacterSum

/-- Equality on the regular set determines the unitary irreducible models. -/
theorem IsLimitOfDiscreteSeries.equivalent_of_regular_unitary
    (hd : R.IsLimitOfDiscreteSeries t lam Δ δ) (hp : R.IsLimitOfDiscreteSeries t lam Δ π)
    (hr : R.IsRegularParameter t lam) (hi : δ.IsIrreducible) (hu : δ.IsUnitary)
    (hi' : π.IsIrreducible) (hu' : π.IsUnitary) : δ.IsEquivalent π := by
  let := R.t2Space
  let := R.secondCountableTopology
  let := R.locallyCompactSpace_zeroGroup
  let : MeasurableSpace G := borel G
  let : BorelSpace G := ⟨rfl⟩
  let μ : Measure R.zeroGroup := Measure.haar
  have h₀ := R.zeroGroup_eq_top_of_isCompactCartan hd.1
  have hs := R.lieSplitComponent_eq_bot_of_isCompactCartan hd.1
  let e := R.fullSliceEquiv h₀
  let m := μ.map e
  let : m.IsHaarMeasure := e.isHaarMeasure_map μ
  obtain ⟨Θ,_,hΘ,_⟩ := connectedLimitCharacterBound A G R μ t lam Δ δ hd hi
  obtain ⟨Ψ,_,hΨ,_⟩ := connectedLimitCharacterBound A G R μ t lam Δ π hp hi'
  have hc := hasGlobalCharacter_of_unitary_irreducible R.isInnerType_of_connectedSpace m hi hu
  have hc' := hasGlobalCharacter_of_unitary_irreducible R.isInnerType_of_connectedSpace m hi' hu'
  have he (f : GlobalTestFunction R) : character δ m f = character π m f := by
    rw [hΘ.character_fullSlice h₀ hs hc, hΨ.character_fullSlice h₀ hs hc']
    apply integral_congr_ae
    filter_upwards [R.ae_isRegular_of_connected_fullSlice h₀ hd.1.1 μ] with g hg
    rw [hd.eq_regularCharacter_of_regular hp hr hu hu' hΘ hΨ hg]
  obtain ⟨_,h⟩ := exists_equiv_of_finiteCharacterSum_eq m (fun _ : Unit => δ) (fun _ : Unit => π)
    (fun _ => hu) (fun _ => hu') (fun _ => hi) (fun _ => hi') (fun _ => hc) (fun _ => hc')
    (fun f => by simpa only [finiteCharacterSum, Fintype.sum_unique] using he f)
  exact h ()

private theorem unitary_model_of_regular (hd : R.IsLimitOfDiscreteSeries t lam Δ δ)
    (hr : R.IsRegularParameter t lam) :
    ∃ σ : HilbertRepresentation.{v,w} G, σ.IsIrreducible ∧ σ.IsUnitary ∧
      R.IsLimitOfDiscreteSeries t lam Δ σ ∧ (hilbertGKModule R δ).IsEquivalent (hilbertGKModule R σ) := by
  let := R.locallyCompactSpace_zeroGroup
  let : MeasurableSpace R.zeroGroup := borel R.zeroGroup
  let : BorelSpace R.zeroGroup := ⟨rfl⟩
  have hn : R.IsNondegenerateParameter t lam Δ := fun α _ hα => hr α hα.1
  obtain ⟨σ,hi,hu,_,he⟩ := connectedLimitInductionReduction
    connectedNondegenerateLimitIrreducible connectedIrreducibleLimitCoefficients
    connectedBifiniteDiscreteSeriesInduction A G R Measure.haar t lam Δ δ hd hn
  exact ⟨σ,hi,hu,R.isLimitOfDiscreteSeries_of_hilbertGKModule_equivalent hd he,he⟩

theorem hasUniqueLimitModule_of_regular (R : RealReductiveGroup A G)
    {t : LieSubalgebra ℝ R.lieAlgebra} {lam : t →ₗ[ℝ] ℂ}
    (Δ : Set (t →ₗ[ℝ] ℂ)) (hr : R.IsRegularParameter t lam) :
    R.HasUniqueLimitModule.{u,v,w} t lam Δ := by
  intro δ π hd hp
  obtain ⟨σ,hi,hu,hσ,he⟩ := unitary_model_of_regular hd hr
  obtain ⟨σ',hi',hu',hσ',he'⟩ := unitary_model_of_regular hp hr
  obtain ⟨e,h⟩ := hσ.equivalent_of_regular_unitary hσ' hr hi hu hi' hu'
  exact he.trans ((isEquivalent_harishChandraModule (π := σ.toFrechet) (τ := σ'.toFrechet) e h
    (isHarishChandraModuleOf_harishChandra R σ.toFrechet)
    (isHarishChandraModuleOf_harishChandra R σ'.toFrechet)).trans he'.symm)

/-- At the same regular parameter the full limit module is the discrete series module. -/
theorem IsLimitOfDiscreteSeries.equivalent_discreteSeries
    [MeasurableSpace R.zeroGroup] [BorelSpace R.zeroGroup] {m : Measure R.zeroGroup}
    (hd : R.IsLimitOfDiscreteSeries t lam Δ δ) (hp : R.IsDiscreteSeriesOfParameter t lam m π) :
    (hilbertGKModule R δ).IsEquivalent (hilbertGKModule R π) :=
  R.hasUniqueLimitModule_of_regular Δ hp.2.2.1 δ π hd (hp.isLimitOfDiscreteSeries hd.2.2.1 hd.2.2.2.1)

end Langlands.RealReductive.RealReductiveGroup
