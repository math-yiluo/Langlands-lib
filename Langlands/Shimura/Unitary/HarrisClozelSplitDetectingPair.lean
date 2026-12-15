import Langlands.Shimura.Unitary.HarrisClozelDetectingPair
import Langlands.Shimura.Unitary.HarrisClozelDivisionSelectionTests
import Langlands.Representation.Character.ProportionalSeparation

/-! # Split detecting pairs and their first CM component -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 4000000

open NumberField MeasureTheory Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.GroupScheme Langlands.ClassFieldTheory.Global Langlands.Global.RestrictionSplitCentre
open Langlands.TraceFormula Langlands.TraceFormula.L2Factorization
open scoped CategoryTheory.MonObj NumberField

namespace Langlands.Shimura.HarrisClozel

open Langlands.BaseChange Langlands.HarmonicAnalysis
variable {E F A : Type} [Field E] [NumberField E] [Field F] [NumberField F]
  [Algebra E F] [Algebra E (Adeles F)] [IsScalarTower E F (Adeles F)]
  [DivisionRing A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [FiniteDimensional F A] [FiniteDimensional E A]
  [IsTotallyReal E] [IsTotallyComplex F] [Algebra.IsQuadraticExtension E F]
  {r : ℕ} {D : CentralSimpleUnitaryData E F A (r + 1)}
open Langlands.Global.AdelicFunctoriality FiniteUnitary KottwitzLocal
open scoped Classical PlaceFactor
attribute [local instance] placeGroupPoints_totallyDisconnectedSpace

local notation "Gd" => divisionGroup (E := F) (A := A)
local notation "Ge" => divisionGroup (E := E) (A := A)
open Langlands.JacquetLanglands ClozelPadicPlace Langlands.QuotientIntegration AlgebraInvolution
open scoped TensorProduct Langlands.Global.AdelicFunctoriality.FiniteExtension
attribute [local instance] subgroupBorelSpace'

variable [Algebra.IsCentral F A] [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A]
  [Algebra ℚ (Adeles E)] [IsCMField F]
  {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  (R : RealBaseAction D H) (v : Global.FinitePlace E)

open Langlands.Hecke
namespace RealBaseAction

variable [CompleteSpace H] (w : Global.FinitePlace F) [hw : w.asIdeal.LiesOver v.asIdeal]
  (hv : IsSplitPlace E F v)
  {V : Type} [AddCommGroup V] [Module ℂ V]

local notation "Gw" => PlaceGroupPoints F Gd (Sum.inr w)

section Chart
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [T2Space G] [LocallyCompactSpace G]
  [TotallyDisconnectedSpace G] [SecondCountableTopology G]
  (e : PlaceGroupPoints F (divisionGroup (E := F) (A := A)) (.inr w) ≃ₜ* G)
  {ρ : Representation ℂ G V} (ha : IsAdmissible ρ) (hi : ρ.IsIrreducible)
  (ho : R.OccursAt w (ρ.comp e.toMulEquiv.toMonoidHom))
  (m : Measure G) [m.IsHaarMeasure] (b : Fin 2 → SchwartzBruhat G)
  (hb : Character.distribution m ρ ha (convolutionProduct m b) ≠ 0)

/-- Convolution supplies the unitary test. The exchange of the two copies of the occurring
representation gives the detecting factor. -/
def splitDetectingPair : DetectingPair R v := by
  let h := exists_split_matching_measures D v w hv e m
  exact ⟨R.splitFactor v w hv e ha hi ho, h.choose, h.choose_spec.choose,
    h.choose_spec.choose_spec.1, h.choose_spec.choose_spec.2.1, _, _,
    h.choose_spec.choose_spec.2.2 b, R.splitFactor_detectsProduct v w hv e ha hi ho m b
      (by rw [cyclicExternalTensorTrace G m V ρ ha 1 b]; exact hb)⟩

include hv hi ho hb in
theorem splitDetectingPair_division :
    (R.splitDetectingPair v w hv e ha hi ho m b hb).φ = splitDivisionFunctions D w e b := rfl

include hv hi ho hb in
theorem splitDetectingPair_unitary :
    (R.splitDetectingPair v w hv e ha hi ho m b hb).f = splitUnitaryFunction D v w hv e m b := rfl

end Chart

/-- Use the identity chart when the tests are already on the CM place group, preserving the
first component exactly. -/
theorem exists_detectingPair_first {τ : Representation ℂ Gw V} (ha : IsAdmissible τ)
    (hi : τ.IsIrreducible) (ho : R.OccursAt w τ) (m : Measure Gw) [m.IsHaarMeasure]
    (b : Fin 2 → SchwartzBruhat Gw) (hb : Character.distribution m τ ha (convolutionProduct m b) ≠ 0)
    (hv : IsSplitPlace E F v) : ∃ a : DetectingPair R v, a.φ w = b 0 := by
  let e := ContinuousMulEquiv.refl Gw
  have ho' : R.OccursAt w (τ.comp e.toMulEquiv.toMonoidHom) := ho
  exact ⟨R.splitDetectingPair v w hv e ha hi ho' m b hb, (splitDivisionFunctions_apply D v w hv e b).1⟩

/-- A split place admits a detecting pair for any irreducible admissible occurrence at
one of the two CM places. -/
theorem nonempty_detectingPair_split {τ : Representation ℂ Gw V} (ha : IsAdmissible τ)
    (hi : τ.IsIrreducible) (ho : R.OccursAt w τ) (hv : IsSplitPlace E F v) :
    Nonempty (DetectingPair R v) := by
  let m := (Measure.haar : Measure Gw)
  obtain ⟨f, hf⟩ := CharacterSeparation.exists_distribution_ne_zero m ha hi
  obtain ⟨K, _, hKc, hK⟩ := TestFunction.commonCompactOpenBiInvariance Gw {f} ⊤
  let a := HeckeAlgebra.normalizedIndicator m K hKc
  let b : Fin 2 → SchwartzBruhat Gw := Fin.cases f (fun _ => HeckeAlgebra.toTestFunction m a)
  have hconv : convolutionProduct m b = f := by
    rw [convolutionProduct_succ, convolutionProduct_zero]
    exact HeckeAlgebra.mul_normalizedIndicator_of_rightInvariant m K hKc
      ((HeckeAlgebra.toTestFunction m).symm f) (hK f (Finset.mem_singleton_self f)).2
  obtain ⟨a, _⟩ := R.exists_detectingPair_first v w ha hi ho m b (hconv.symm ▸ hf) hv
  exact ⟨a⟩

include hv in
/-- At the split division place the first component can be taken to be the
supercuspidal selector. -/
theorem exists_detectingPair_selection {X Y : ModuleCat.{0} ℂ}
    {τ : Representation ℂ Gw Y} (ha : IsAdmissible τ) (hi : τ.IsIrreducible) (ho : R.OccursAt w τ)
    (π : Representation ℂ (FiniteLocalGL F (r + 1) w) X) (hπ : GeneralLinear.IsSupercuspidal π)
    (hj : IsDivisionLocalTransfer (A := A) w X π Y τ) :
    ∃ (a : DetectingPair R v) (b : DivisionSelectionTests w r Measure.haar τ ha), a.φ w = b.factors 0 := by
  obtain ⟨b⟩ := divisionSelectionTests_nonempty w Measure.haar τ ha π hπ hj
  obtain ⟨a, he⟩ := R.exists_detectingPair_first v w ha hi ho Measure.haar b.factors b.character_ne_zero hv
  exact ⟨a, b, he⟩

/-- The nonvanishing hypothesis is used only in the nonsplit branch. -/
theorem nonempty_detectingPair (hnv : HarrisClozelTwistedTraceNonvanishing)
    (hqs : ¬ IsSplitPlace E F v → IsQuasiSplitAt D.toSecondKindInvolution (r + 1) v)
    {τ : Representation ℂ (PlaceGroupPoints F Gd (.inr (placeAbove F v).1)) V}
    (ha : IsAdmissible τ) (hi : τ.IsIrreducible) (ho : R.OccursAt (placeAbove F v).1 τ) :
    Nonempty (DetectingPair R v) := by
  by_cases h : IsSplitPlace E F v
  · have := (placeAbove F v).property
    exact R.nonempty_detectingPair_split v (placeAbove F v).1 ha hi ho h
  · exact R.nonempty_detectingPair_nonsplit v h (hqs h) hnv ha hi ho

end RealBaseAction
end Langlands.Shimura.HarrisClozel
