import Langlands.Global.GeneralLinearResidualDatumCoefficientSpace
import Langlands.Global.GeneralLinearResidualDatumRegularGaps

/-! # Permuted cuspidal sections and reduction to ordered pairs -/
noncomputable section
open CategoryTheory AlgebraicGeometry NumberField
open scoped CategoryTheory.MonObj
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 4096
set_option maxHeartbeats 3500000
namespace Langlands.Global.GeneralLinearResidual.DatumGramContour
open GroupScheme GroupScheme.GeneralLinear AdelicGroupPoints GeneralLinearGroupPoints
open GeneralLinearStandardFamily AdelicBlockEisensteinGeometry
open Langlands.Automorphic Langlands.Automorphic.DiscreteHeckeIsolation
open Langlands.Automorphic.GroupSchemeFunctions
open CuspidalPairPoles (IsTrivialOnSplitCentre)
open CuspidalPairEisenstein (dualRealization IsSection)
open Langlands.Analysis
attribute [local instance] discreteHeckeGeneralLinearIsAffine discreteHeckeGeneralLinearLocallyOfFiniteType
variable {F : Type} [Field F] [NumberField F] [CompactSpace (AdeleQuotient F)] {a b : ℕ}
    {d : Fin b → ℕ} {hd : ∑ i, (d i + 1) = a + 1} {φ : AdelicGL F (a + 1) → ℂ}
    (C : DatumGramContour F a d hd) (hb : 0 < b) {S : ∀ j, CuspidalOperatorRealization F (d j)}
local notation "N" => (a + 1)
local notation "B" => cuspidalDatumShape d hd
local notation "fam" => family F N
local notation "J" => blockIndex F N B
private local instance : Fintype (relativeWeylGroup (fam).i) :=
  have := ArthurRelative.finite_relativeWeylGroup (fam).connectedReductive (fam).maximalSplit
  Fintype.ofFinite _
private local instance : ∀ I, Mono (CommGroupScheme.groupHom ((fam).f I)).hom.hom.left :=
  fun I => ((fam).rootPresentation I).mono_groupHom_f

include C in
/-- Deep enough in the chamber, the whole span of the permutation outputs
lies in the algebraic coefficient space for the permuted datum. -/
theorem exists_permutationSpan_le_datumCoefficientSpace
    (hS : ∀ j, IsTrivialOnSplitCentre (S j)) (hφ : IsCuspidalDatumSection d hd S φ)
    (w : Equiv.Perm (Fin b)) :
    ∃ A : ℝ, permutationSpan d hd hb φ w A ≤
      datumCoefficientSpace (fun i => d (w.symm i)) (permutedSum d hd w) (fun i => S (w.symm i)) := by
  have hv := mem_datumAutomorphicSpace hS hφ
  obtain ⟨A, hA⟩ := exists_permutationSpan_le hb w hv
  obtain ⟨R, hR⟩ := exists_datumPermutationDominated F B w hv
  obtain ⟨T, hT⟩ := C.exists_gap_regularAt R
  refine ⟨max A T, Submodule.span_le.mpr ?_⟩
  rintro _ ⟨⟨u, v⟩, hu, rfl⟩
  apply datumPermutationOperator_mem_datumCoefficientSpace hS hφ w
  · apply hR
    obtain ⟨x, rfl⟩ := (datumSingletonEquiv d).surjective v
    unfold singletonParameter
    dsimp only
    erw [datumSingletonChart_parameter d hb u x, ← C.point_centrePoint u x]
    have h₀ := ((fam).isCompatible J).splitComponent.isCentralSplitTorus.1.1
    have h₁ := (fam).maximalSplit.isSplitSubtorus.1
    exact (EisensteinLine.isRegularParameter_add_imaginaryParameter
      ((fam).rootPresentation J) h₀ h₁ _ _).mpr
        (hT u (fun i j hij => (le_max_right A T).trans_lt (hu i j hij)))
  · exact hA (permutationSpan_anti (le_max_left A T)
      (permutationOutput_mem_span (x := (u, v)) hu))

include C in
theorem hasPermutedSections (hS : ∀ j, IsTrivialOnSplitCentre (S j))
    (hφ : IsCuspidalDatumSection d hd S φ) : HasPermutedSections d hd hb S φ := by
  intro w
  obtain ⟨A, hA⟩ := C.exists_permutationSpan_le_datumCoefficientSpace hb hS hφ w
  exact ⟨A, fun _ hv => isCuspidalDatumSection_of_mem_datumCoefficientSpace (hA hv)⟩

/-- Rank-one clearing for every ordered pair in the initial datum, tested
on the sections of the corresponding two-block induction. -/
def HasOrderedPairClearing (S : ∀ j, CuspidalOperatorRealization F (d j)) : Prop :=
  ∀ i j : Fin b, i < j → ∀ ψ, IsSection (S i) (dualRealization (S j)) ψ →
    HasBlockSwapPointClearing (S i) (dualRealization (S j)) ψ

/-- Permuted-section recognition reduces the initial inversion product
condition to the ordered two-block inputs alone. -/
theorem HasOrderedPairClearing.initial (H : HasOrderedPairClearing S)
    (hc : C.HasCorootChart) (hS : ∀ j, IsTrivialOnSplitCentre (S j))
    (hφ : IsCuspidalDatumSection d hd S φ) :
    C.HasInitialInversionProducts hc hb φ (sourceLabels S) :=
  (HasAdjacentClearing.of_permutedSections (C.hasPermutedSections hb hS hφ) hS H).initial C hc hS hφ

end Langlands.Global.GeneralLinearResidual.DatumGramContour
