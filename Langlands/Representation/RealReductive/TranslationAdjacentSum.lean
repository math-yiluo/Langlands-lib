import Langlands.Representation.RealReductive.UnitaryExactPair
import Langlands.Representation.RealReductive.OrthogonalSumRestriction
import Langlands.Representation.RealReductive.HarishChandraModuleEquivalence
import Langlands.Representation.RealReductive.CentralSplittingBlock

/-! # Unitary models for the translation of a two-term orthogonal sum -/
noncomputable section
set_option autoImplicit false
open Langlands.Archimedean
open scoped TensorProduct
namespace Langlands.RealReductive
attribute [local instance 100] LieRing.ofAssociativeRing
universe u v w i j k l
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G}

/-- Tensor congruence for joint intertwiners, with independent universes for all factors. -/
theorem GKModule.IsEquivalent.tensorCongr {X : GKModule.{u,v,i} R} {Y : GKModule.{u,v,j} R}
    {E : GKModule.{u,v,k} R} {F : GKModule.{u,v,l} R}
    (h : X.IsEquivalent Y) (h' : E.IsEquivalent F) : (X.tensor E).IsEquivalent (Y.tensor F) := by
  obtain ⟨f, hf⟩ := h
  obtain ⟨g, hg⟩ := h'
  refine ⟨TensorProduct.congr f g, ?_, ?_⟩
  · intro k z
    change TensorProduct.congr f g (tensorKRepresentation X.compactAction E.compactAction k z) =
      tensorKRepresentation Y.compactAction F.compactAction k (TensorProduct.congr f g z)
    induction z using TensorProduct.inductionOn with
    | tmul x y =>
      simp only [tensorKRepresentation_tmul, TensorProduct.congr_tmul]
      exact congrArg₂ (TensorProduct.tmul ℂ) (hf.1 k x) (hg.1 k y)
    | add z₁ z₂ h₁ h₂ => simp only [map_add, h₁, h₂]
  · intro Z z
    change TensorProduct.congr f g (tensorLieAction X.lieAction E.lieAction Z z) =
      tensorLieAction Y.lieAction F.lieAction Z (TensorProduct.congr f g z)
    induction z using TensorProduct.inductionOn with
    | tmul x y =>
      simp only [tensorLieAction_tmul, map_add, TensorProduct.congr_tmul]
      erw [show f (X.lieAction Z x) = _ from hf.2 Z x, show g (E.lieAction Z y) = _ from hg.2 Z y]
      rfl
    | add z₁ z₂ h₁ h₂ => simp only [map_add, h₁, h₂]

/-- A unitary admissible Hilbert model for the full generalized central block
of the tensor product. -/
def HilbertRepresentation.IsUnitaryTranslation (δ : HilbertRepresentation.{v,i} G)
    (π : HilbertRepresentation.{v,j} G) (F : GKModule.{u,v,k} R)
    (χ : R.envelopingCenter → ℂ) (hI : R.IsInnerType) : Prop :=
  δ.IsUnitary ∧ δ.IsAdmissibleModelFor ((hilbertGKModule R π).translation F χ hI)

namespace RealReductiveGroup
variable {π : HilbertRepresentation.{v,i} G} {σ τ : HilbertRepresentation.{v,w} G}

open private HilbertRepresentation.exists_small_model from
  Langlands.Representation.RealReductive.OrthogonalSumRestriction

set_option backward.isDefEq.respectTransparency false in
private theorem IsAdjacentLimitSum.exists_model (R : RealReductiveGroup A G)
    (h : IsAdjacentLimitSum π σ τ) : ∃ ρ : HilbertRepresentation.{v,w} G,
      IsAdjacentLimitSum ρ σ τ ∧ (hilbertGKModule R ρ).IsEquivalent (hilbertGKModule R π) := by
  let V : Bool → HilbertRepresentation.{v,w} G := fun a => if a then σ else τ
  change π.IsOrthogonalSumOf V at h
  let : Small.{w} π.Space := h.small
  obtain ⟨ρ, e, he⟩ := HilbertRepresentation.exists_small_model.{v,w,i} π
  refine ⟨ρ, ?_, isEquivalent_harishChandraModule e.toContinuousLinearEquiv he
    (isHarishChandraModuleOf_harishChandra R ρ.toFrechet)
    (isHarishChandraModuleOf_harishChandra R π.toFrechet)⟩
  obtain ⟨j, hj, ho, hs⟩ := h
  let b (a : Bool) := e.symm.toLinearIsometry.comp (j a)
  have hb (a) (x) : e (b a x) = j a x := e.apply_symm_apply _
  refine ⟨b, fun a => ⟨(hj a).1, fun g x => e.injective ?_⟩, ?_, ?_⟩
  · rw [hb, he, hb, (hj a).2]
  · intro a c hac x y
    rw [← e.inner_map_map, hb, hb]
    exact ho a c hac x y
  · intro y
    obtain ⟨x, hx⟩ := hs (e y)
    refine ⟨x, e.injective ?_⟩
    change e (∑ a, b a (x a)) = e y
    simp only [map_sum, hb]
    exact hx

private theorem admissible_hc {π : HilbertRepresentation.{v,i} G}
    (ha : IsAdmissibleLC π.action R.maximalCompact) : (hilbertGKModule R π).IsAdmissible :=
  isAdmissibleGKModule_of_isHarishChandraModuleOf ha (isHarishChandraModuleOf_harishChandra R π.toFrechet)

/-- Given a unitary model for each translation and irreducibility at both
ends, translation of the entire sum is the sum of the translated pieces. -/
theorem IsAdjacentLimitSum.translation (h : IsAdjacentLimitSum π σ τ)
    {F : GKModule.{u,v,k} R} [FiniteDimensional ℂ F.Space]
    {χ : R.envelopingCenter → ℂ} {hI : R.IsInnerType}
    {δ : HilbertRepresentation.{v,j} G} {σ' τ' : HilbertRepresentation.{v,l} G}
    (haπ : IsAdmissibleLC π.action R.maximalCompact)
    (haσ : IsAdmissibleLC σ.action R.maximalCompact)
    (haτ : IsAdmissibleLC τ.action R.maximalCompact)
    (hδ : δ.IsUnitaryTranslation π F χ hI)
    (hσ : σ'.IsUnitaryTranslation σ F χ hI) (hiσ : σ'.IsIrreducible)
    (hτ : τ'.IsUnitaryTranslation τ F χ hI) (hiτ : τ'.IsIrreducible) :
    IsAdjacentLimitSum δ σ' τ' := by
  obtain ⟨ρ, hρ, he⟩ := h.exists_model R
  have haρ : (hilbertGKModule R ρ).IsAdmissible := by
    obtain ⟨e, hk, _⟩ := he
    exact IsAdmissibleGKModule.of_injective (admissible_hc haπ)
      ⟨e.toLinearMap, fun k => LinearMap.ext (hk k)⟩ e.injective
  have hex := (hρ.hasShortExactSequence R).translation F χ hI
    (admissible_hc haσ) haρ (admissible_hc haτ)
  have hm := ((he.tensorCongr (GKModule.isEquivalent_refl F)).generalizedCentralBlock χ hI).trans
    hδ.2.2
  exact isAdjacentLimitSum_of_shortExactSequence (hex.of_equivalent hσ.2.2 hm hτ.2.2)
    hδ.2.1 hδ.1 hσ.2.1 hσ.1 hiσ hτ.2.1 hτ.1 hiτ

end RealReductiveGroup
end Langlands.RealReductive
