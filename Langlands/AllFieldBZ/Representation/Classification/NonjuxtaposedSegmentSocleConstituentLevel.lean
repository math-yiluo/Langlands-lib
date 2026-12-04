import Langlands.AllFieldBZ.Representation.Classification.SegmentProductDerivativeConstituentSupport
import Langlands.AllFieldBZ.Representation.Classification.HighestDerivativeSupportShift
import Langlands.AllFieldBZ.Representation.Derivative.GeneralLinearDerivativeExactnessProof
import Langlands.Representation.Category.RenardFinitenessProof
import Langlands.Representation.Smooth.RenardIrreducibleExistenceProof
import Langlands.Representation.Filtration.ExactSmoothSubquotients
import Langlands.Representation.Classification.NonjuxtaposedSegmentSocleDerivativeStrictMonoProof

/-! Constituent levels for segment products with no juxtaposed endpoints. -/

noncomputable section

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1300000

open CategoryTheory

namespace Langlands.AllFieldBZ.Classification

open Langlands.GeneralLinear LocalFieldPackage.TopologicalData Langlands.AllFieldBZ.Derivative
open SegmentProductDerivativeConstituentSupport SegmentSocleDerivativeConstituentSupport
open NonjuxtaposedSegmentSupport
open MirabolicDerivativeContragredient (mirabolicDerivativeOfOrder_restriction)

universe uF uV

variable {F : LocalFieldPackage.{uF}} (T : F.TopologicalData)
variable (hSegment : SegmentSocleDerivativeStatement.{uF,uV})
include hSegment

/-- A constituent of a product with no juxtaposed endpoints has level equal
 to the sum of the cuspidal ranks. -/
theorem nonjuxtaposedSegmentSocleConstituentLevel
    (ψ : @HarmonicAnalysis.UnitaryAdditiveCharacter F.Carrier _ T.topology)
    (N : ℕ) (d : SegmentProductDatum.{uV,uF} T (N + 1))
    (hd : d.HasSegmentSocles)
    (hsep : ∀ i j, (d.segments j).base ≠ (d.segments i).last.twist 1) :
    letI := T.topology
    ∀ (ω : SmoothRep.{0,uF,max uF uV} ℂ (GeneralLinear (N + 1) F.Carrier)),
      ω.IsIrreducible → SmoothRep.IsSubquotient ω d.induced →
      level T ψ ((generalLinearRestriction T N).obj ω) = ∑ i, (d.segments i).rank := by
  let _ := T.topology
  intro ω hω hOcc
  let : ω.representation.IsIrreducible := hω
  let : Nontrivial ω := IsSimpleModule.nontrivial (MonoidAlgebra ℂ (GeneralLinear (N + 1) F.Carrier))
    ω.representation.asModule
  let R := (generalLinearRestriction T N).obj ω
  let : Nontrivial R := ‹Nontrivial ω›
  let k := level T ψ R
  have hk : 0 < k ∧ k ≤ N + 1 := ⟨LevelCalculus.level_pos T ψ R, level_le T ψ R⟩
  let J := generalLinearDerivative T ψ (N + 1) k hk.2
  have hnonzero : Nontrivial (J.obj ω) := by
    rw [← mirabolicDerivativeOfOrder_restriction ψ N k hk ω]
    exact (hasNonzeroDerivative_iff T ψ hk R).mp
      (LevelCalculus.hasNonzeroDerivative_level T ψ R hk.1.ne')
  let : Nontrivial (J.obj ω) := hnonzero
  have hJ := generalLinearDerivativeExactness.{uF,max uF uV} F T ψ (N + 1) k hk.2
  have hJω := ExactSmoothTransport.map_isSubquotient J hJ hOcc
  have hcalc := product_support_and_finiteLength T hSegment ψ d.length d rfl hd k hk.2
  have hlen := SmoothRep.hasFiniteLength_of_isSubquotient hcalc.1 hJω
  obtain ⟨σ, hσ, i, hi⟩ := SmoothRep.RenardIrreducibleExistence.exists_irreducible_subrepresentation_of_finiteLength
    (J.obj ω) ((SmoothRep.renardFiniteLength_iff _).mpr hlen)
  have hσJ : SmoothRep.IsSubquotient σ (J.obj ω) :=
    SmoothRep.IsSubrepresentation.isSubquotient ⟨i, hi⟩
  obtain ⟨bs, horder, hS⟩ := hcalc.2 σ hσ (smoothSubquotientTransitivity ℂ _ _ _ _ hσJ hJω)
  have hFull := support_of_product T d hd ω hω hOcc
  have hShift := highestDerivativeSupportShift T ψ hk ω σ hω rfl
    ⟨hσ, SmoothRep.hom i, hi⟩ _ _ hFull hS
  have hcontent : d.multisegment.cuspidalContent = ∑ i, (d.segments i).cuspidalContent := by
    simp [SegmentProductDatum.multisegment, Multisegment.cuspidalContent,
      List.map_ofFn, List.sum_ofFn, Function.comp_def]
  rw [hcontent] at hShift
  exact horder.trans (sum_orders_eq_sum_ranks d.segments bs hsep hShift)

/-- At the highest order of a product with no juxtaposed endpoints, strict
containment of subobjects gives strict containment of their derivative images. -/
theorem nonjuxtaposedSegmentSocleDerivativeStrictMono
    (ψ : @HarmonicAnalysis.UnitaryAdditiveCharacter F.Carrier _ T.topology)
    (N : ℕ) (d : SegmentProductDatum.{uV,uF} T (N + 1))
    (hd : d.HasSegmentSocles) (hsep : ∀ i j, (d.segments j).base ≠ (d.segments i).last.twist 1)
    (k : ℕ) (hk : 0 < k ∧ k ≤ N + 1) (hkl : k = ∑ i, (d.segments i).rank) :
    letI := T.topology
    ∀ {U V : Subrepresentation d.induced.representation}, U < V →
      (SmoothRep.hom ((generalLinearDerivative T ψ (N + 1) k hk.2).map
        (SmoothRep.subtype d.induced U))).range <
      (SmoothRep.hom ((generalLinearDerivative T ψ (N + 1) k hk.2).map
        (SmoothRep.subtype d.induced V))).range := by
  let _ := T.topology
  intro U V hUV
  have hFinite : d.induced.HasFiniteLength :=
    (product_support_and_finiteLength T hSegment ψ d.length d rfl hd 0 (Nat.zero_le _)).1
  apply Langlands.Classification.NonjuxtaposedStrictMono.range_map_subtype_lt
    (generalLinearDerivativeExactness.{uF,max uF uV} F T ψ (N + 1) k hk.2) hFinite _ hUV
  intro ω hω hOcc
  have hLevel := (nonjuxtaposedSegmentSocleConstituentLevel T hSegment ψ N d hd hsep ω hω hOcc).trans hkl.symm
  rw [← mirabolicDerivativeOfOrder_restriction ψ N k hk ω]
  have h := LevelCalculus.hasNonzeroDerivative_level T ψ ((generalLinearRestriction T N).obj ω)
    (hLevel ▸ hk.1.ne')
  rw [hLevel] at h
  exact (hasNonzeroDerivative_iff T ψ hk _).mp h

end Langlands.AllFieldBZ.Classification
