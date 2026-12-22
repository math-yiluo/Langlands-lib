import Langlands.Global.GeneralLinearResidualLeviOrthogonality
import Langlands.Global.GeneralLinearResidualDatumOrderedPairs

/-! # Cuspidal labels in the initial Weyl integrals -/
noncomputable section
open CategoryTheory AlgebraicGeometry NumberField MeasureTheory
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
open Langlands.Analysis
attribute [local instance] discreteHeckeGeneralLinearIsAffine discreteHeckeGeneralLinearLocallyOfFiniteType
variable {F : Type} [Field F] [NumberField F] [CompactSpace (AdeleQuotient F)] {a b : ℕ}
    {d : Fin b → ℕ} {hd : ∑ i, (d i + 1) = a + 1} {φ : AdelicGL F (a + 1) → ℂ}
    (C : DatumGramContour F a d hd) (hc : C.HasCorootChart) {S : ∀ j, CuspidalOperatorRealization F (d j)}
local notation "N" => (a + 1)
local notation "B" => cuspidalDatumShape d hd
local notation "fam" => family F N
local notation "J" => blockIndex F N B
local notation "G" => groupScheme (Fin N) (CommRingCat.of F)
local notation "K" => standardCompactPoints F N

private theorem permuted_pairing_zero {d' : Fin b → ℕ} {hd' : ∑ i, (d' i + 1) = a + 1}
    {T : ∀ i, CuspidalOperatorRealization F (d' i)} {v : AdelicGroupPoints F G → ℂ}
    (he : d' = d) (hS : ∀ j, IsTrivialOnSplitCentre (S j)) (hφ : IsCuspidalDatumSection d hd S φ)
    (hT : ∀ j, IsTrivialOnSplitCentre (T j))
    (hv : IsCuspidalDatumSection d' hd' T (v ∘ (adelicHomeomorph F N).symm)) (j : Fin b)
    (hne : sourceLabels T j ≠ sourceLabels S j) (k : K) :
    (fam).inducingLeviPairingAt J v (φ ∘ adelicHomeomorph F N) k.val = 0 := by
  subst d'
  have h : (S j).isoClass ≠ (T j).isoClass := fun h =>
    hne (congrArg PositiveRankCuspidalClass.ofFixedRank h.symm)
  have H := inducingLeviPairingAt_zero hv hφ j (hS j) (hT j) h k
  have e : (v ∘ (adelicHomeomorph F N).symm) ∘ adelicHomeomorph F N = v :=
    funext fun x => congrArg v ((adelicHomeomorph F N).symm_apply_apply x)
  rwa [e] at H

/-- Every term whose ordering changes a label has identically zero compact average. -/
def HasLabelSupport (L : Fin b → PositiveRankCuspidalClass F) (φ : AdelicGL F N → ℂ)
    (u : DatumCentreSpace d) : Prop :=
  ∀ i : Fin C.l, (∃ j, L (C.weylOrder hc i j) ≠ L j) →
    ∀ (f : (Fin b → ℝ) → ℂ) x, C.averagedKernel φ f u i x = 0

private theorem leviFactor_eq_zero_of_permuted (hb : 0 < b) (hS : ∀ j, IsTrivialOnSplitCentre (S j))
    (hφ : IsCuspidalDatumSection d hd S φ) (u x : DatumCentreSpace d) (i : Fin C.l)
    (hv : IsCuspidalDatumSection (fun j => d (C.weylOrder hc i j))
      (permutedSum d hd (C.weylSlot hc i)) (fun j => S (C.weylOrder hc i j))
      (permutationOutput d hd hb φ (C.weylSlot hc i) (u, datumSingletonEquiv d x) ∘
        (adelicHomeomorph F N).symm)) (j : Fin b)
    (hne : sourceLabels S (C.weylOrder hc i j) ≠ sourceLabels S j) (k : K) :
    C.leviFactor φ (C.centreEquiv.symm u) i k (C.imaginaryEquiv.symm x) = 0 := by
  have ho := permuted_pairing_zero (funext (C.weylOrder_size hc i)) hS hφ
    (fun j => hS (C.weylOrder hc i j)) hv j hne k
  have hp : permutationOutput d hd hb φ (C.weylSlot hc i) (u, datumSingletonEquiv d x) =
      fun p => C.pointIntertwiner φ i p (datumCentrePoint d u x) := by
    funext p
    unfold permutationOutput singletonParameter
    dsimp only
    erw [datumSingletonChart_parameter d hb u x]
    exact C.datumPermutationOperator_eq_pointIntertwiner hc (mem_datumAutomorphicSpace hS hφ).1 i _ p
  rw [hp] at ho
  unfold leviFactor
  rw [C.point_centrePoint]
  exact ho

/-- A single separation threshold works for all imaginary parts and all profiles. -/
theorem exists_labelSupport (hb : 0 < b) (hS : ∀ j, IsTrivialOnSplitCentre (S j))
    (hφ : IsCuspidalDatumSection d hd S φ) :
    ∃ A : ℝ, ∀ u : DatumCentreSpace d, (∀ j k, j < k → A < u.val j - u.val k) →
      C.HasLabelSupport hc (sourceLabels S) φ u := by
  choose R hR using C.hasPermutedSections hb hS hφ
  obtain ⟨A, hA⟩ := (Set.finite_range R).bddAbove
  refine ⟨A, fun u hu i ⟨j, hj⟩ f x => ?_⟩
  have hv := hR (C.weylSlot hc i) _ (permutationOutput_mem_span (x := (u, datumSingletonEquiv d x))
    (fun l m hlm => (hA (Set.mem_range_self _)).trans_lt (hu l m hlm)))
  have h := C.leviFactor_eq_zero_of_permuted hc hb hS hφ u x i hv j hj
  simp only [C.averagedKernel_eq, initialLeviAverage, h, integral_zero, mul_zero]

end Langlands.Global.GeneralLinearResidual.DatumGramContour
