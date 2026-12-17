import Langlands.Representation.RealReductive.CompactCartanTranslationProduct
import Langlands.Representation.RealReductive.AlgebraicSubquotientTheoremProof
import Langlands.Representation.RealReductive.LanglandsClassification.IrreducibleHilbertGlobalization
import Langlands.Representation.RealReductive.MinimalParabolicPairExistence
import Langlands.Representation.RealReductive.CasselmanNilradicalQuotientReductionProof
import Langlands.Representation.RealReductive.HarishChandraModuleEquivalence
import Langlands.Representation.RealReductive.HarishChandraTranslationHilbertModel
import Langlands.Representation.RealReductive.HarishChandraSpaceDense
import Langlands.Representation.RealReductive.Bridge.IsometricTransport
import Langlands.Representation.RealReductive.HilbertRepresentationIsometry
import Langlands.Representation.RealReductive.AdmissibleFiniteVectorsSmoothProof
import Langlands.Representation.RealReductive.FiniteDimensionalHarishChandraAction
import Langlands.Representation.RealReductive.TranslationEquivalence

/-! # Hilbert realization of the finite bottom factor of a translation -/

noncomputable section
set_option autoImplicit false
open scoped TensorProduct
open Langlands.Archimedean
namespace Langlands.RealReductive
attribute [local instance 100] LieRing.ofAssociativeRing
universe u v w s i
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G}
  {t : LieSubalgebra ℝ R.lieAlgebra} {Δ : Set (t →ₗ[ℝ] ℂ)}
  {lam μ ν η : t →ₗ[ℝ] ℂ}

/-- An irreducible joint module on a group of inner type has an irreducible
admissible Hilbert model in any prescribed carrier universe. -/
theorem GKModule.exists_irreducible_admissibleModel (X : GKModule.{u,v,w} R)
    (hI : R.IsInnerType) (hi : X.IsIrreducible) :
    ∃ π : HilbertRepresentation.{v,s} G, π.IsIrreducible ∧ π.IsAdmissibleModelFor X := by
  obtain ⟨P, hP⟩ := exists_minimalParabolicPair R
  obtain ⟨H, ρ, d, hHC, hadm, -, heq⟩ := exists_hilbertGlobalization_of_algebraicSubquotient
    algebraicSubquotientTheorem.{u,v,w,0} R hI P hP X hi
  have hH : H.IsIrreducible :=
    (isTopologicallyIrreducibleLC_iff_isIrreducibleGKModule (π := H.toFrechet) hadm hHC).mpr
      (NilradicalQuotientReduction.isIrreducible_of_isEquivalent heq hi)
  let : SecondCountableTopology G := R.secondCountableTopology
  let : TopologicalSpace.SeparableSpace H.Space :=
    separableSpace_of_isTopologicallyIrreducible H.continuous_action hH
  obtain ⟨π, e, he⟩ := HilbertRepresentation.exists_lift.{v,v,s} H
  have hiπ : π.IsIrreducible := IsTopologicallyIrreducible.of_linearIsometryEquiv e he hH
  have hπ : IsAdmissibleLC π.action R.maximalCompact :=
    isAdmissible_of_linearIsometry e.symm.toLinearIsometry
      (symm_intertwining_of_linearIsometryEquiv e he) hadm
  exact ⟨π, hiπ, hπ, heq.trans (isEquivalent_harishChandraModule (π := H.toFrechet)
    (τ := π.toFrechet) e.toContinuousLinearEquiv he hHC
      (isHarishChandraModuleOf_harishChandra R π.toFrechet))⟩

/-- Finite dimensionality of the algebraic model forces finite dimensionality
of the Hilbert representation by density of smooth compact-finite vectors. -/
theorem HilbertRepresentation.finiteDimensional_of_equivalent
    {X : GKModule.{u,v,w} R} [FiniteDimensional ℂ X.Space]
    {π : HilbertRepresentation.{v,s} G} (he : X.IsEquivalent (hilbertGKModule R π)) :
    FiniteDimensional ℂ π.Space := by
  obtain ⟨e, -⟩ := he
  let S := harishChandraSpace R π.toFrechet
  let : FiniteDimensional ℂ S := FiniteDimensional.of_injective e.symm.toLinearMap e.symm.injective
  have hs : IsClosed (S : Set π.toFrechet.Space) := S.closed_of_finiteDimensional
  have hsur : Function.Surjective S.subtype := by
    intro y
    have hy : y ∈ closure (S : Set π.toFrechet.Space) := dense_harishChandraSpace R π.toFrechet y
    rw [hs.closure_eq] at hy
    exact ⟨⟨y, hy⟩, rfl⟩
  exact FiniteDimensional.of_surjective S.subtype hsur

namespace RealReductiveGroup

/-- An irreducible finite-dimensional Hilbert factor with a prescribed
multiplicity-one bottom weight on its canonical Harish-Chandra module. -/
def IsHilbertBottomFactor (R : RealReductiveGroup A G) {t : LieSubalgebra ℝ R.lieAlgebra}
    (Δ : Set (t →ₗ[ℝ] ℂ)) (η : t →ₗ[ℝ] ℂ) (F : HilbertRepresentation.{v,s} G) : Prop :=
  FiniteDimensional ℂ F.Space ∧ F.IsIrreducible ∧
    ∃ f, R.IsCompactCartanBottomVector Δ η (hilbertGKModule R F).lieAction f

theorem exists_hilbertBottomFactor_of_irreducible [ConnectedSpace G] (hI : R.IsInnerType)
    (ht : R.IsCompactCartan t) (hΔ : R.IsPositiveSystem t Δ)
    {X : GKModule.{u,v,w} R} [FiniteDimensional ℂ X.Space] (hi : X.IsIrreducible)
    {x : X.Space} (hx : R.IsCompactCartanBottomVector Δ η X.lieAction x) :
    ∃ F : HilbertRepresentation.{v,s} G, R.IsHilbertBottomFactor Δ η F ∧
      X.IsEquivalent (hilbertGKModule R F) := by
  obtain ⟨F, hiF, -, heq⟩ := GKModule.exists_irreducible_admissibleModel.{u,v,w,s} X hI hi
  have hfd : FiniteDimensional ℂ F.Space := HilbertRepresentation.finiteDimensional_of_equivalent heq
  refine ⟨F, ⟨hfd, hiF, ?_⟩, heq⟩
  obtain ⟨e, he⟩ := heq
  have heLie (Y) (v : X.Space) : e (X.lieAction Y v) = (hilbertGKModule R F).lieAction Y (e v) := he.2 Y v
  have hne : e x ≠ 0 := fun h => hx.1 (e.injective (h.trans (map_zero _).symm))
  have hw : x ∈ R.compactCartanWeightSpace X.lieAction η :=
    hx.2.2.symm ▸ Submodule.mem_span_singleton_self x
  have hwt : e x ∈ R.compactCartanWeightSpace (hilbertGKModule R F).lieAction η := by
    apply R.mem_compactCartanWeightSpace.mpr
    intro Z
    rw [← heLie, R.mem_compactCartanWeightSpace.mp hw, map_smul]
  have hkill (α) (hα : α ∈ Δ) (Y) (hY : Y ∈ R.rootSpace t (-α)) :
      (hilbertGKModule R F).lieAction Y (e x) = 0 := by
    rw [← heLie, hx.negative_root_apply hΔ α hα Y hY, map_zero]
  exact ⟨e x, hne, R.compactCartanWeightSpaces_of_cyclic_lowestWeight ht hΔ hwt hkill
    (finiteDimensionalCyclicLieSubmodule_eq_top hiF
      (isHarishChandraModuleOf_harishChandra R F.toFrechet) hne)⟩

end RealReductiveGroup
end Langlands.RealReductive
