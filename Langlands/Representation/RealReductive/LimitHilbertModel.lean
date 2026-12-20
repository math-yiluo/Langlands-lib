import Langlands.Representation.RealReductive.LimitModuleUniqueness
import Langlands.Representation.RealReductive.TranslationAdjacentSum
import Langlands.Representation.RealReductive.DiscreteSeriesTemperedPairing

/-! # Changing the Hilbert model of a limit of discrete series -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Langlands.Archimedean Langlands.LinearLieGroup
open scoped Classical Langlands.RealReductive
namespace Langlands.RealReductive.RealReductiveGroup
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
universe u v w i j
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G}
  {t : LieSubalgebra ℝ R.lieAlgebra} {Δ : Set (t →ₗ[ℝ] ℂ)} {lam : t →ₗ[ℝ] ℂ}
  {δ : HilbertRepresentation.{v,w} G} {τ : HilbertRepresentation.{v,i} G}
set_option maxHeartbeats 1400000

/-- A module admitting a Hilbert model which is a limit with these data.
The model and module may have different carrier universes. -/
def HasLimitModel (R : RealReductiveGroup A G) (t : LieSubalgebra ℝ R.lieAlgebra)
    (lam : t →ₗ[ℝ] ℂ) (Δ : Set (t →ₗ[ℝ] ℂ)) (X : GKModule.{u,v,j} R) : Prop :=
  ∃ π : HilbertRepresentation.{v,w} G, R.IsLimitOfDiscreteSeries t lam Δ π ∧
    X.IsEquivalent (hilbertGKModule R π)

/-- Move a discrete series to an arbitrary Hilbert universe, preserving
its regular character and Harish-Chandra parameter. -/
theorem IsDiscreteSeriesOfParameter.exists_model
    [MeasurableSpace R.zeroGroup] [BorelSpace R.zeroGroup] {m : Measure R.zeroGroup}
    (hd : R.IsDiscreteSeriesOfParameter t lam m δ) :
    ∃ π : HilbertRepresentation.{v,i} G, R.IsDiscreteSeriesOfParameter t lam m π ∧
      (hilbertGKModule R δ).IsEquivalent (hilbertGKModule R π) := by
  let := R.secondCountableTopology
  obtain ⟨ht,hp,hr,hm,hi,hs,χ,Θ,hΘ,hf⟩ := hd
  let : TopologicalSpace.SeparableSpace δ.Space :=
    separableSpace_of_isTopologicallyIrreducible δ.continuous_action hi
  obtain ⟨π,e,he⟩ := HilbertRepresentation.exists_lift.{v,w,i} δ
  have hu : IsUnitaryOnZeroGroup R π := by
    intro g x y
    obtain ⟨x,rfl⟩ := e.surjective x
    obtain ⟨y,rfl⟩ := e.surjective y
    rw [← he,← he,e.inner_map_map,hs.1 g,e.inner_map_map]
  refine ⟨π,⟨ht,hp,hr,hm,IsTopologicallyIrreducible.of_linearIsometryEquiv e he hi,
    isDiscreteSeries_of_linearIsometryEquiv hs hu e (fun g => he g),χ,Θ,?_,hf⟩,?_⟩
  · exact ⟨hΘ.1,hΘ.2.1,fun f h => HasTraceOn.of_linearIsometryEquiv e he (hΘ.2.2 f h)⟩
  · exact isEquivalent_harishChandraModule (π := δ.toFrechet) (τ := π.toFrechet)
      e.toContinuousLinearEquiv he (isHarishChandraModuleOf_harishChandra R δ.toFrechet)
      (isHarishChandraModuleOf_harishChandra R π.toFrechet)

variable [ConnectedSpace G]

/-- A change of Hilbert model preserves the limit condition even when the
regular source and finite translation factor have to be replaced. -/
theorem HasLimitModel.realize {X : GKModule.{u,v,j} R}
    (h : R.HasLimitModel.{u,v,w,j} t lam Δ X) (he : X.IsEquivalent (hilbertGKModule R τ)) :
    R.IsLimitOfDiscreteSeries t lam Δ τ := by
  obtain ⟨δ,hδ,hX⟩ := h
  have ht := hδ.1
  have hΔ := hδ.2.2.1
  have hd := hδ.2.2.2.1
  rw [isLimitOfDiscreteSeries_iff_downwardTranslation ht hΔ hd] at hδ ⊢
  obtain ⟨μ,hi,hdμ,ms,bs,m,π,hπ,F,hF,heq⟩ := hδ
  let := ms
  let := bs
  obtain ⟨π',hπ',heπ⟩ := hπ.exists_model.{u,v,w,i}
  obtain ⟨hfd,hirr,f,hf⟩ := hF
  let Y := hilbertGKModule R F
  let : FiniteDimensional ℂ Y.Space := (R.finiteDimensionalHarishChandraEquiv F).symm.finiteDimensional
  have ha : Archimedean.IsAdmissible F.action R.maximalCompact := fun _ _ _ => by infer_instance
  have hiY : Y.IsIrreducible := isIrreducibleGKModule_of_isHarishChandraModuleOf ha hirr
    (isHarishChandraModuleOf_harishChandra R F.toFrechet)
  obtain ⟨F',hF',heF⟩ := exists_hilbertBottomFactor_of_irreducible.{u,v,w,i}
    R.isInnerType_of_connectedSpace ht hΔ hiY hf
  refine ⟨μ,hi,hdμ,ms,bs,m,π',hπ',F',hF',?_⟩
  exact ((he.symm.trans hX).trans heq).trans ((heπ.tensorCongr heF).generalizedCentralBlock
    (R.compactCartanCentralCharacter ht hΔ lam) R.isInnerType_of_connectedSpace)

/-- Realize an irreducible limit isometrically in any Hilbert universe. -/
theorem IsLimitOfDiscreteSeries.exists_model (h : R.IsLimitOfDiscreteSeries t lam Δ δ)
    (hi : δ.IsIrreducible) :
    ∃ π : HilbertRepresentation.{v,i} G, R.IsLimitOfDiscreteSeries t lam Δ π ∧
      ∃ e : δ.Space ≃ₗᵢ[ℂ] π.Space, ∀ g x, e (δ.action g x) = π.action g (e x) := by
  let := R.secondCountableTopology
  let : TopologicalSpace.SeparableSpace δ.Space :=
    separableSpace_of_isTopologicallyIrreducible δ.continuous_action hi
  obtain ⟨π,e,he⟩ := HilbertRepresentation.exists_lift.{v,w,i} δ
  have hm : R.HasLimitModel.{u,v,w,w} t lam Δ (hilbertGKModule R δ) :=
    ⟨δ,h,GKModule.isEquivalent_refl _⟩
  refine ⟨π,hm.realize ?_,e,he⟩
  exact isEquivalent_harishChandraModule (π := δ.toFrechet) (τ := π.toFrechet)
    e.toContinuousLinearEquiv he (isHarishChandraModuleOf_harishChandra R δ.toFrechet)
    (isHarishChandraModuleOf_harishChandra R π.toFrechet)

/-- Uniqueness of an irreducible unitary limit at fixed Cartan, parameter
and chamber, without matching the carrier universes. -/
theorem IsLimitOfDiscreteSeries.isometricEquiv (h : R.IsLimitOfDiscreteSeries t lam Δ δ)
    (hτ : R.IsLimitOfDiscreteSeries t lam Δ τ) (hi : δ.IsIrreducible)
    (hu : δ.IsUnitary) (hu' : τ.IsUnitary) :
    ∃ e : δ.Space ≃ₗᵢ[ℂ] τ.Space, ∀ g x, e (δ.action g x) = τ.action g (e x) := by
  obtain ⟨π,hπ,e,he⟩ := h.exists_model.{u,v,w,i} hi
  have heq := isEquivalent_harishChandraModule (π := δ.toFrechet) (τ := π.toFrechet)
    e.toContinuousLinearEquiv he (isHarishChandraModuleOf_harishChandra R δ.toFrechet)
    (isHarishChandraModuleOf_harishChandra R π.toFrechet)
  obtain ⟨f,hf⟩ := heq.trans (R.hasUniqueLimitModule t lam Δ π τ hπ hτ)
  exact exists_linearIsometryEquiv_of_harishChandraEquiv R hu hu'
    (R.isAdmissible_of_isIrreducible_isUnitary δ hi hu) hi f hf.1 hf.2

end Langlands.RealReductive.RealReductiveGroup
