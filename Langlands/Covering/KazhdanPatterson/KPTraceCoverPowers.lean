import Langlands.Covering.KazhdanPatterson.KPTraceIrreduciblePowers
import Langlands.Covering.KazhdanPatterson.KPTraceBlockScale
import Langlands.Covering.KazhdanPatterson.KPGenuineArchimedeanFactorProof
import Langlands.Covering.KazhdanPatterson.KPTraceTensorTopology

/-! # A common bound for archimedean block traces on covering summands -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5500000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
namespace Langlands.KazhdanPatterson.KPTraceCoverData
open _root_.MeasureTheory _root_.MeasureTheory.Measure Langlands.Global NumberField KTheory
open Langlands.TraceFormula.IsotypicTrace Langlands.UnitaryOccurrence KPArchRadial
open scoped Classical
attribute [local instance] trivialCoefficientAction

variable {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n]
  {hζ : (primitiveRoots n K).Nonempty} {r : ℕ} {c : ℤ} (C : KPTraceCoverData hζ (r+1) c)
local notation "D" => C.datum
local notation "B" => fun i => NormalizedTwoCocycle.Extension ((D).localCocycle i)
local notation "S" => kpArchimedeanPlaces K
local notation "P" => ∀ i : ↥(kpArchimedeanPlaces K), (B) i.val
local notation "Q" => KPAutomorphicQuotient D C.rationalLift
local notation "hσ" => WeilHilbertSymbol.kpNumberFieldAdelicProjection_rationalLift hζ c C.hc C.ρ C.hJ
  C.s C.hs C.hcoeff C.hTor
variable [Fintype ↥(kpArchimedeanPlaces K)]
  [MeasurableSpace (∀ i : ↥(kpArchimedeanPlaces K), (C.datum.localCocycle i.val).Extension)]
  (α : Measure (∀ i : ↥(kpArchimedeanPlaces K), (C.datum.localCocycle i.val).Extension))
  (U : ℕ → ∀ i, (C.datum.localCocycle i).Extension → ℂ) (a : ℝ)

/-- Powers on the product of the local covers at infinity. Only the first
odd-indexed product is required to smooth irreducible representations. -/
def CoverPowers : Prop :=
  letI := C.topology
  letI := C.group
  let b := fun (j : ℕ) (y : P) => ∏ i : ↥S, U j i.val (y i)
  IsInvInvariant α ∧ IsScaledPowerFamily α b a ∧ KPTraceSmoothing α (b 1)

namespace CoverPowers
variable {α U a}

theorem pos (h : C.CoverPowers α U a) : 0 < a := h.2.1.1

/-- Choose the power sequence once per genuine summand, with one spectral
bound for all of them. The finite factors may vary at every index. -/
theorem values (h : C.CoverPowers α U a) :
    letI := C.topology
    ∀ [BorelSpace (P)] [IsHaarMeasure α], ∃ R : ℝ,
      ∀ {ν : Measure Q} (hν : IsKPQuotientRightInvariant D C.rationalLift ν) [IsFiniteMeasure ν]
        {X : Submodule ℂ (Lp ℂ 2 ν)} (hX : IsKPDiscreteAutomorphicRepresentation ν hν C.ε.val X),
      ∃ (u : ℕ → ℂ) (m : ℂ → ℕ), KPTracePowerValues R u m ∧
        ∀ (k : ℕ) (F : ∀ i, (B) i → ℂ),
        (∀ w : NumberField.InfinitePlace K, F (.inr w) = U (2*k+1) (.inr w)) →
          C.ArchBlockValue α hν hX F ((a : ℂ) * u k) := by
  let := C.topology
  have := C.group
  let := (D).adelicTopology
  intro _ _
  obtain ⟨_,_,_,ht,hs,hl,_⟩ := C.tensorTopology (Nat.succ_ne_zero r)
  obtain ⟨hinv,hf,hsm⟩ := h
  refine ⟨hf.powerBound,?_⟩
  intro ν hν hfin X hX
  have : CompleteSpace X := hX.2.1.completeSpace_coe
  let R := restrictAction (kpL2RightOperator ν hν) X hX.2.2.2.1
  obtain ⟨W,hi,_,hlevel⟩ := kpGenuineArchimedeanFactor K n hζ r c C.hc C.ρ C.J C.hJ C.s C.hs
    C.hcoeff C.hTor C.levels C.proj ν hν hfin C.ε.val C.ε.property X hX
  have : CompleteSpace W := hi.2.1.completeSpace_coe
  have hi' := kpSecondBlock_irreducible D (Nat.succ_ne_zero r) R W hi
  let π := R.comp ((D).kpSecondBlock S)
  have hn : ∀ y x, ‖π y x‖ = ‖x‖ := fun y x => (kpL2RightTranslate ν hν ((D).kpSecondBlock S y)).norm_map x.val
  have hc : ∀ x, Continuous fun y => π y x := fun x =>
    ((continuous_kpL2RightAction_orbit hν hσ C.levels C.proj (Nat.succ_ne_zero r)
      (fun b => Subtype.ext b.property) x.val).comp ((D).continuous_kpSecondBlock S)).subtype_mk _
  obtain ⟨u,m,hu,htr⟩ := hsm.values hf π hn hc W hi'
  refine ⟨u,m,hu,fun k F he => ⟨W,hi,hlevel,?_⟩⟩
  have eq : (fun y : P => ∏ i : ↥S, F i.val (y i)) =
      (fun y : P => ∏ i : ↥S, U (2*k+1) i.val (y i)) := by
    funext y
    refine Finset.prod_congr rfl fun i _ => ?_
    have hiF : F i.val = U (2*k+1) i.val := by
      obtain ⟨i,hi⟩ := i
      obtain ⟨w,rfl⟩ := hi
      exact he w
    rw [hiF]
  unfold HasKPArchBlockTrace
  rw [eq]
  exact ⟨hf.integrable (2*k+1),htr k⟩

end CoverPowers
end Langlands.KazhdanPatterson.KPTraceCoverData
