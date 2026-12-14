import Langlands.Global.HermitianFrameProduct
import Langlands.Global.HermitianPhaseTranslates
import Langlands.Global.CompactOpenFiber
import Langlands.Global.SeparatedRowNeighborhood
import Langlands.Global.FiniteAdelicGroupCompactOpenBasisProof
import Langlands.Global.HermitianSmoothTest

/-! # Finite disintegration from absolute convergence of frame phases -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 4096

open MeasureTheory MeasureTheory.Measure Module Langlands.Shimura NumberField Filter Topology Set
open scoped TensorProduct Classical

namespace Langlands.Global.WeilSiegel

open RankinSelbergGlobal RankinSelbergGlobal.EqualAnalytic
open Langlands.Automorphic.CuspidalWhittaker

variable {r d : ℕ}
variable {B : Type} [Ring B] [Algebra ℚ B] [Module.Finite ℚ B] (σ : AlgebraInvolution ℚ B)
    (a : rationalLevels σ) (c : Basis (Fin r) ℚ (rationalLevels σ))
    (b : Basis (Fin d) ℚ (B × B × B))
local notation "A" => ℝ ⊗[ℚ] B
local notation "Af" => FiniteAdeles ℚ
local notation "Bf" => Af ⊗[ℚ] B
private local instance : TopologicalSpace A := moduleTopology ℝ A
private local instance : IsModuleTopology ℝ A := ⟨rfl⟩
private local instance : NormedRing A := BaseChange.finiteAlgebraNormedRing ℝ A
private local instance : NormedAlgebra ℝ A := BaseChange.finiteAlgebraNormedAlgebra ℝ A
private local instance : MeasurableSpace A := borel A
private local instance : BorelSpace A := ⟨rfl⟩
private local instance : TopologicalSpace Bf := moduleTopology Af Bf
private local instance : IsModuleTopology Af Bf := ⟨rfl⟩
private local instance : IsTopologicalRing Bf := IsModuleTopology.isTopologicalRing Af Bf
private local instance : MeasurableSpace Bf := borel _
private local instance : BorelSpace Bf := ⟨rfl⟩
private local instance : T2Space Af := Shimura.t2Space_finiteAdeles ℚ
private local instance : LocallyCompactSpace Af := finiteAdeles_locallyCompactSpace ℚ
private local instance : SecondCountableTopology Af := finiteAdeles_secondCountableTopology ℚ

private def disintegrationCoordinates : Bf ≃ₜ (Fin (finrank ℚ B) → Af) :=
  let e := ((Module.finBasis ℚ B).baseChange Af).equivFun
  ⟨e.toEquiv, IsModuleTopology.continuous_of_linearMap e.toLinearMap,
    IsModuleTopology.continuous_of_linearMap e.symm.toLinearMap⟩

private local instance : T2Space Bf := (disintegrationCoordinates (B := B)).symm.t2Space
private local instance : LocallyCompactSpace Bf :=
  (disintegrationCoordinates (B := B)).isClosedEmbedding.locallyCompactSpace
private local instance : SecondCountableTopology Bf :=
  (disintegrationCoordinates (B := B)).secondCountableTopology

private local instance : MeasurableSpace Aˣ := borel _
local notation "Xf" => (Bf × Bf × Bf)
private local instance : MeasurableSpace (RowVector ℚ r) := borel _
private local instance : BorelSpace (RowVector ℚ r) := ⟨rfl⟩
private local instance : MeasurableSpace Af := borel _
private local instance : BorelSpace Af := ⟨rfl⟩

local notation "V" => (Fin r → ℝ)
local notation "Y" => (Fin r → Af)
local notation "X" => (A × A × A)
private local instance : TotallyDisconnectedSpace Af := finiteAdeles_totallyDisconnectedSpace ℚ
private local instance : TotallyDisconnectedSpace Bf :=
  (disintegrationCoordinates (B := B)).symm.totallyDisconnectedSpace
private local instance : CompactSpace (AdeleQuotient ℚ) := compactSpace_adeleQuotient ℚ
private local instance : MeasurableSpace (RowQuotient ℚ r) := borel _
private local instance : BorelSpace (RowQuotient ℚ r) := ⟨rfl⟩

/-- Absolute phase convergence for products with a compact open finite factor. -/
def HasCompactOpenPhaseSums : Prop :=
  ∀ S : Set Xf, IsCompact S → IsOpen S → ∀ φ : SchwartzMap X ℂ, HasCompactSupport φ →
    HasSummableFramePhases b σ a (compactOpenFrameTest S φ)

variable [IsSimpleRing B]

set_option maxHeartbeats 1300000 in
/-- Construct the finite fiber measures without assuming a finite level chart. -/
theorem IsFrameProductNormalization.exists_finite_disintegration
    {dx : Measure A} {dw : Measure σ.realSkew} {dy : Measure Aˣ} {dv : Measure V}
    {μ : Measure Xf} {ρ : Measure Y} [dx.IsAddHaarMeasure] [dv.IsAddHaarMeasure]
    [μ.IsAddHaarMeasure] [ρ.IsAddHaarMeasure]
    (hn : IsFrameProductNormalization σ a c b dx dw dy dv μ ρ)
    (hu : ∀ t : rationalLevels σ, t ≠ 0 → IsUnit (t : B)) (h : HasCompactOpenPhaseSums σ a b) :
    ∃ ν : Y → Measure Xf, (∀ y, IsFiniteMeasureOnCompacts (ν y)) ∧
      HasContinuousFiberDensity (finiteLevelTuple σ a c) μ ρ ν := by
  let p : X → V := fun x => traceLevelTuple σ c ℝ (realFrameValue σ a x)
  have hp : Continuous p := (traceLevelLinear σ c ℝ).continuous_of_finiteDimensional.comp
    (realFrameValue_smooth σ a).continuous
  have hq : Continuous (finiteLevelTuple σ a c) :=
    (IsModuleTopology.continuous_of_linearMap (traceLevelLinear σ c Af)).comp
      (continuous_finiteFrameValue σ a)
  apply exists_fiber_density_of_compact_open hq
  intro S hs ho
  obtain ⟨W,U,hW,hU,h₀,hWU⟩ := exists_separatedRowCutoff (p 0) (hs.image hq)
  let : (dx.prod dx).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  let : (dx.prod (dx.prod dx)).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  obtain ⟨f,hf,hfs,hsub,hfi⟩ := exists_normalized_bump_along (dx.prod (dx.prod dx)) id
    continuous_id (0 : X) (U := p ⁻¹' U) ((hU.preimage hp).mem_nhds h₀) (fun _ hK _ => hK)
  let φ : SchwartzMap X ℂ := hfs.toSchwartzMap hf
  let F := compactOpenFrameTest S φ
  have hF : HasSummableFramePhases b σ a F := h S hs ho φ hfs
  let D := frameLevelDensity σ a c b F hF.1
  have hD : IsFrameLevelDensity σ a c b F D := isFrameLevelDensity_of_summable σ a c b hu F hF.1 hF.2
  refine hW.finite_density hn.2.2 p _ f _ hfi ?_ D ?_
  · intro t x ht hx
    apply hWU _ (hsub (subset_tsupport _ ht))
    refine mem_image_of_mem _ ?_
    by_contra hx'
    exact hx (by rw [openFiberTest_apply,indicator_of_notMem hx'])
  · intro g
    rw [hn.2.1, hD g]
    apply integral_congr_ae
    refine ae_of_all _ fun z => ?_
    have he : F z = f z.1 * (openFiberTest S hs ho z.2 : ℂ) := by
      by_cases hz : z.2 ∈ S <;> simp [F,compactOpenFrameTest,openFiberTest_apply,hz,φ]
    exact congrArg (· * g (frameLevelClass σ a c z)) he

end Langlands.Global.WeilSiegel
