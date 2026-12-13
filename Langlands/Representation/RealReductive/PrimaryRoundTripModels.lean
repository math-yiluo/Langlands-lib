import Langlands.Representation.RealReductive.TranslationEquivalence
import Langlands.Representation.RealReductive.SingularTranslationAdmissibleLimit
import Langlands.Representation.RealReductive.IrreducibleUnitaryMultiplicityProof
import Langlands.Representation.RealReductive.TensoringCenterImage

/-! # Hilbert models for primary round trips -/

noncomputable section

open Langlands.Archimedean

set_option autoImplicit false

namespace Langlands.RealReductive

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A] [TopologicalSpace A]
  [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup A G}

private theorem comp_intertwines {X Y Z : GKModule.{u, v, w} R}
    {f : X.Space →ₗ[ℂ] Y.Space} {g : Y.Space →ₗ[ℂ] Z.Space}
    (hf : X.IsIntertwiner Y f) (hg : Y.IsIntertwiner Z g) : X.IsIntertwiner Z (g.comp f) :=
  ⟨fun k x => (congrArg g (hf.1 k x)).trans (hg.1 k _),
    fun z x => (congrArg g (hf.2 z x)).trans (hg.2 z _)⟩

namespace RealReductiveGroup

local notation "HC" => hilbertGKModule R

/-- The round trip on an admissible Hilbert model with simple Harish-Chandra
module has only that module as a composition factor. -/
def HasPrimaryHilbertRoundTrips (R : RealReductiveGroup A G)
    (D F : HilbertRepresentation.{v, w} G) (χ ψ : R.envelopingCenter →ₐ[ℂ] ℂ) : Prop :=
  ∀ (π δ σ : HilbertRepresentation.{v, w} G),
    R.IsAdmissibleHilbertTensoringImage π D δ ψ →
    R.IsAdmissibleHilbertTensoringImage δ F σ χ →
    IsAdmissibleLC π.action R.maximalCompact →
    (hilbertGKModule R π).IsFinitelyGenerated →
    ∀ b : ℝ, HasKTypeMultiplicityBound R π b →
    HasSpecifiedInfinitesimalCharacter R (harishChandraLieAction R π.toFrechet) χ →
    (hilbertGKModule R π).IsIrreducible →
    (hilbertGKModule R σ).HasPrimaryCompositionFactors (hilbertGKModule R π)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1300000 in
private theorem exists_simple_translation_model (hR : R.IsInnerType)
    {π₀ F : HilbertRepresentation.{v, w} G} [FiniteDimensional ℂ F.Space]
    (hu : π₀.IsUnitary) (hirr : π₀.IsIrreducible) (χ : R.envelopingCenter →ₐ[ℂ] ℂ)
    {S : GKModule.{u, v, w} R} (hS : S.IsIrreducible)
    {q : (((HC) π₀).translation ((HC) F) χ hR).Space →ₗ[ℂ] S.Space}
    (hq : (((HC) π₀).translation ((HC) F) χ hR).IsIntertwiner S q)
    (hs : Function.Surjective q) :
    ∃ π : HilbertRepresentation.{v, w} G, π.IsAdmissibleModelFor S ∧
      ((HC) π).IsIrreducible ∧ HasSpecifiedInfinitesimalCharacter R ((HC) π).lieAction χ ∧
      ∃ b : ℝ, HasKTypeMultiplicityBound R π b := by
  obtain ⟨hadm₀, b, hb⟩ := irreducibleUnitaryMultiplicity A G R π₀ hu hirr
  obtain ⟨V, hV⟩ := R.exists_admissibleHilbertTensoringImage π₀ F hadm₀ hR χ
  obtain ⟨e, he⟩ := GKModule.isEquivalent_translation_of_tensoringImage
    ((HC) π₀) ((HC) F) ((HC) V) χ hR hV.2
  have hqV := comp_intertwines he hq
  obtain ⟨π, hadm, hEq⟩ := GKModule.exists_admissibleHilbertModel_of_surjectiveIntertwiner
    (π := V) hV.1 hqV (hs.comp e.surjective)
  have hi := NilradicalQuotientReduction.isIrreducible_of_isEquivalent hEq hS
  refine ⟨π, ⟨hadm, hEq⟩, hi, ?_, ?_⟩
  · obtain ⟨ξ, hξ⟩ := exists_hasSpecifiedInfinitesimalCharacter_of_isIrreducible R hR
      (isHarishChandraModuleOf_harishChandra R π.toFrechet) hi hadm
    obtain ⟨f, hf⟩ := hEq
    have hx : ξ = χ := GKModule.character_eq_of_block_quotient
      (X := ((HC) π₀).tensor ((HC) F)) (Y := (HC) π) (χ := χ) (hR := hR)
      (comp_intertwines hq hf) (f.surjective.comp hs) hi.1 hξ
    exact hx ▸ hξ
  · obtain ⟨f, hf⟩ := hEq
    obtain ⟨i, hi, hiK⟩ := GKModule.exists_compactSection (comp_intertwines hqV hf)
      (f.surjective.comp (hs.comp e.surjective))
    exact ⟨_, HasKTypeMultiplicityBound.of_injectiveHarishChandraIntertwiner
      (hV.hasKTypeMultiplicityBound hadm₀ hb) hadm (i := i) hiK hi.injective⟩

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1300000 in
/-- The primary round trip property on Hilbert models implies the algebraic
condition on every simple quotient of the translation of a unitary simple seed. -/
theorem HasPrimaryHilbertRoundTrips.hasPrimaryRoundTrips (hR : R.IsInnerType)
    {π₀ D F : HilbertRepresentation.{v, w} G} [FiniteDimensional ℂ D.Space]
    [FiniteDimensional ℂ F.Space] [FiniteDimensional ℂ F.toFrechet.Space]
    {χ ψ : R.envelopingCenter →ₐ[ℂ] ℂ}
    (h : R.HasPrimaryHilbertRoundTrips D F χ ψ)
    (hu : π₀.IsUnitary) (hirr : π₀.IsIrreducible)
    (hD : ((HC) D).IsEquivalent ((HC) F).finiteDual) :
    (((HC) π₀).translation ((HC) F) χ hR).HasPrimaryRoundTrips ((HC) F) χ ψ hR := by
  intro S q hS hq hs
  obtain ⟨π, ⟨hadm, hEq⟩, hi, hχ, b, hb⟩ :=
    exists_simple_translation_model (π₀ := π₀) (F := F) hR hu hirr χ hS hq hs
  have hgen : ((HC) π).IsFinitelyGenerated :=
    moduleFinite_of_isIrreducibleGKModule ((HC) π).compatible hi
  obtain ⟨δ, hup⟩ := R.exists_admissibleHilbertTensoringImage π D hadm hR ψ
  obtain ⟨σ, hdown⟩ := R.exists_admissibleHilbertTensoringImage δ F hup.1 hR χ
  have hp := h π δ σ hup hdown hadm hgen b hb hχ hi
  have hδ := GKModule.isEquivalent_translation_of_tensoringImage
    ((HC) π) ((HC) D) ((HC) δ) ψ hR hup.2
  have hσ := GKModule.isEquivalent_translation_of_tensoringImage
    ((HC) δ) ((HC) F) ((HC) σ) χ hR hdown.2
  have he := (hEq.translation hD.symm ψ hR).trans hδ.symm
  obtain ⟨e, he'⟩ := (he.translation (GKModule.isEquivalent_refl ((HC) F)) χ hR).trans hσ.symm
  exact GKModule.HasPrimaryCompositionFactors.of_injective he' e.injective
    (fun a b hab => (hp a b hab).trans hEq.symm)

end RealReductiveGroup
end Langlands.RealReductive
