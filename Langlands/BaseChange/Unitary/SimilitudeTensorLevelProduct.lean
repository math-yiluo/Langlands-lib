import Langlands.BaseChange.Unitary.SimilitudeProductHaar
import Langlands.BaseChange.Unitary.SimilitudeGlobalTests
import Langlands.Global.AdelicGroupPolish
import Langlands.Global.LocalModularCharacterAdjointDeterminantStatement

/-! # Tensor levels from compact open products and local Haar measures -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1800000
set_option maxRecDepth 2200
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory MeasureTheory Topology
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.TraceFormula
open Langlands.GroupScheme
open scoped CategoryTheory.MonObj NumberField ENNReal

namespace Langlands.BaseChange.Unitary

variable {k : Type} [Field k] [NumberField k]
  {G : GroupScheme (Spec (CommRingCat.of k))}
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]

local notation "V" => Langlands.Global.FinitePlace k
local notation "Gv" => fun v : V => PlaceGroupPoints k G (Sum.inr v)
local notation "Af" => FiniteAdelicGroupPoints k G
local notation "Ai" => InfiniteAdelicGroupPoints k G
local notation "π" => finiteTensorProjection k G

private local instance : MeasurableSpace Af := borel _
private local instance : MeasurableSpace Ai := borel _
private local instance : BorelSpace Af := ⟨rfl⟩
private local instance : BorelSpace Ai := ⟨rfl⟩

/-- Use the given local Haar measures unchanged. Normalize the finite adelic
measure at the product level and absorb the global scalar in the infinite factor. -/
def SimilitudeTensorLevel.ofProduct (S : Finset V) (K : ∀ v, OpenSubgroup (Gv v))
    (hc : ∀ v, IsCompact (K v : Set (Gv v)))
    (hC : IsCompact {x : Af | ∀ v, π v x ∈ K v})
    (hO : IsOpen {x : Af | ∀ v, π v x ∈ K v})
    (ν : ∀ v, Measure (Gv v)) (hν : ∀ v, (ν v).IsHaarMeasure)
    (hu : ∀ v ∉ S, ν v (K v) = 1) : SimilitudeTensorLevel k G S := by
  classical
  let P := {x : Af | ∀ v, π v x ∈ K v}
  have hp : P.Nonempty := ⟨1, fun v => by rw [map_one]; exact (K v).one_mem⟩
  let c := ∏ v ∈ S, ν v (K v)
  have h : c ≠ 0 := Finset.prod_ne_zero_iff.mpr fun v _ =>
    ((K v).isOpen.measure_pos (ν v) ⟨1, (K v).one_mem⟩).ne'
  have h' : c ≠ ∞ := ENNReal.prod_ne_top fun v _ => (hc v).measure_lt_top.ne
  let finH := similitudeLevelHaar P hC hO hp c
  have hfinH : finH.IsHaarMeasure := similitudeLevelHaar_isHaar _ _ _ _ h h'
  let ρ := (Measure.haar : Measure Ai)
  have hρ : ρ.IsHaarMeasure := by unfold ρ; infer_instance
  let splitH := Measure.map (split k G) (Measure.haar : Measure (AdelicGroupPoints k G))
  have hsplitH : splitH.IsHaarMeasure := (split k G).isHaarMeasure_map _
  let a := Measure.haarScalarFactor splitH (ρ.prod finH)
  have ha : a ≠ 0 := (Measure.haarScalarFactor_pos_of_isHaarMeasure splitH (ρ.prod finH)).ne'
  refine { level := K, compactLevel := hc, compactProduct := hC, openProduct := hO
           finiteMeasure := finH, infiniteMeasure := a • ρ, finiteHaar := hfinH
           infiniteHaar := Measure.IsHaarMeasure.nnreal_smul ρ ha
           localMeasure := ν, unitVolume := hu, productMeasure := ?_, finiteProductMeasure := ?_ }
  · rw [Measure.prod_smul_left]
    exact Measure.isMulLeftInvariant_eq_smul splitH (ρ.prod finH)
  · intro T hT
    apply similitudeLevelHaar_cylinder π _ K hc finH ν T
    · exact (similitudeLevelHaar_apply P hC hO hp c).trans
        (Finset.prod_subset hT (fun v _ hv => hu v hv))
    · intro v z
      refine ⟨finite k G (ofPlace k G (.inr v) z), ?_, fun w hw => ?_⟩
      · rw [finiteTensorProjection_finite, atPlace_ofPlace_same]
      · rw [finiteTensorProjection_finite, atPlace_ofPlace_of_ne k G _ _ (fun h => hw (Sum.inr.inj h))]

end Langlands.BaseChange.Unitary
