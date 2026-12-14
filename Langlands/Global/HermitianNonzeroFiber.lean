import Langlands.Global.HermitianFiberInvariance
import Langlands.Global.HermitianPlaneSection
import Langlands.Global.PositiveFiberBound

/-! # Nonvanishing of the normalized finite frame measures -/
noncomputable section
set_option autoImplicit false
open MeasureTheory MeasureTheory.Measure Module Langlands.Shimura NumberField Filter Topology Set
open scoped TensorProduct Classical
namespace Langlands.Global.WeilSiegel
variable {r d : ℕ}
variable {B : Type} [Ring B] [Algebra ℚ B] (σ : AlgebraInvolution ℚ B)
    (a : rationalLevels σ) (c : Basis (Fin r) ℚ (rationalLevels σ))
    (b : Basis (Fin d) ℚ (B × B × B))
local notation "Af" => FiniteAdeles ℚ
local notation "Bf" => Af ⊗[ℚ] B
local notation "Y" => (Fin r → Af)
variable [Module.Finite ℚ B]
local notation "A" => ℝ ⊗[ℚ] B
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

private def finiteCoordinates : Bf ≃ₜ (Fin (finrank ℚ B) → Af) :=
  let e := ((Module.finBasis ℚ B).baseChange Af).equivFun
  ⟨e.toEquiv, IsModuleTopology.continuous_of_linearMap e.toLinearMap,
    IsModuleTopology.continuous_of_linearMap e.symm.toLinearMap⟩

private local instance : T2Space Bf := (finiteCoordinates (B := B)).symm.t2Space
private local instance : LocallyCompactSpace Bf :=
  (finiteCoordinates (B := B)).isClosedEmbedding.locallyCompactSpace
private local instance : SecondCountableTopology Bf :=
  (finiteCoordinates (B := B)).secondCountableTopology

local notation "Xf" => (Bf × Bf × Bf)
private local instance : MeasurableSpace Aˣ := borel _
private local instance : BorelSpace Aˣ := ⟨rfl⟩
private local instance : SecondCountableTopology Aˣ := Units.isEmbedding_embedProduct.secondCountableTopology
private local instance : TotallyDisconnectedSpace Af := finiteAdeles_totallyDisconnectedSpace ℚ
private local instance : TotallyDisconnectedSpace Bf :=
  (finiteCoordinates (B := B)).symm.totallyDisconnectedSpace

private local instance : MeasurableSpace Af := borel _
private local instance : BorelSpace Af := ⟨rfl⟩

private theorem continuous_tuple : Continuous (finiteLevelTuple σ a c) :=
  (IsModuleTopology.continuous_of_linearMap (traceLevelLinear σ c Af)).comp
    (continuous_finiteFrameValue σ a)

omit [Module.Finite ℚ B] in
private theorem tuple_shift (x y z t : Bf) :
    finiteLevelTuple σ a c (x,y,t+z) = finiteLevelTuple σ a c (x,y,z) +
      finitePlaneLinear σ c y t := by
  change traceLevelLinear σ c Af (finiteFrameValue σ a _) =
    traceLevelLinear σ c Af (finiteFrameValue σ a _) + _
  simp only [finiteFrameValue, finitePlaneLinear_apply, map_add, mul_add, add_mul]
  abel

/-- The finite tuple map with the last input separated from its two parameters. -/
def lastVariableTuple : (Bf × Bf) × Bf → Y :=
  finiteLevelTuple σ a c ∘ Homeomorph.prodAssoc _ _ _

variable [IsSimpleRing B]

set_option maxHeartbeats 800000 in
/-- The finite tuple map has a local positive lower bound at every tuple. -/
theorem hasPositiveBoxBound_finiteLevelTuple (hσ : σ.IsSecondKind)
    (hdiv : ∀ u : B, u ≠ 0 → IsUnit u) (η : Measure Xf) [η.IsAddHaarMeasure]
    (ρ : Measure Y) [ρ.IsAddHaarMeasure] : HasPositiveBoxBound (finiteLevelTuple σ a c) η ρ := by
  let μ : Measure Bf := addHaar
  let : μ.IsAddHaarMeasure := inferInstanceAs (addHaar (G := Bf)).IsAddHaarMeasure
  let : (μ.prod μ).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  let : (μ.prod (μ.prod μ)).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  let e : (Bf × Bf) × Bf ≃ₜ Xf := Homeomorph.prodAssoc _ _ _
  have he : ((μ.prod μ).prod μ).map e = μ.prod (μ.prod μ) :=
    (measurePreserving_prodAssoc μ μ μ).map_eq
  rw [isAddLeftInvariant_eq_smul η (μ.prod (μ.prod μ))]
  apply HasPositiveBoxBound.smul _ (addHaarScalarFactor_pos_of_isAddHaarMeasure _ _)
  rw [← he]
  apply HasPositiveBoxBound.map e (continuous_tuple σ a c)
  change HasPositiveBoxBound (lastVariableTuple σ a c) _ _
  apply hasPositiveBoxBound_of_translations _ _ _ _ ((continuous_tuple σ a c).comp e.continuous)
  have H := ae_finitePlaneLinear_section σ c hσ hdiv μ
  filter_upwards [(quasiMeasurePreserving_snd (μ := μ) (ν := μ)).ae H] with p hp
  obtain ⟨S,hs⟩ := hp
  refine ⟨S,IsModuleTopology.continuous_of_linearMap S,fun w z => ?_⟩
  exact (tuple_shift σ a c p.1 p.2 z (S w)).trans (congrArg (_ + ·) (hs w))

variable {dx : Measure (ℝ ⊗[ℚ] B)} {dw : Measure σ.realSkew} {dy : Measure (ℝ ⊗[ℚ] B)ˣ}
    {ν : rationalLevels σ → Measure ((Af ⊗[ℚ] B) × (Af ⊗[ℚ] B) × (Af ⊗[ℚ] B))}

theorem IsNormalizedFrameFamily.ne_zero (h : IsNormalizedFrameFamily σ a c b dx dw dy ν)
    (hσ : σ.IsSecondKind) (hdiv : ∀ u : B, u ≠ 0 → IsUnit u) (i : rationalLevels σ) : ν i ≠ 0 := by
  obtain ⟨_,η,ρ,ξ,_,hη,hρ,_,_,hd,rfl⟩ := h
  exact (hasPositiveBoxBound_finiteLevelTuple σ a c hσ hdiv η ρ).ne_zero
    (continuous_tuple σ a c) hd (finiteRationalTuple σ c i)

private theorem prod_nonzero {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]
    {μ : Measure X} {ρ : Measure Z} [SFinite ρ] (hμ : μ ≠ 0) (hρ : ρ ≠ 0) : μ.prod ρ ≠ 0 := by
  rw [ne_eq, ← measure_univ_eq_zero, ← univ_prod_univ, prod_prod]
  exact mul_ne_zero (measure_univ_eq_zero.not.mpr hμ) (measure_univ_eq_zero.not.mpr hρ)

/-- The real chart and the finite fiber both contribute nonzero measures. -/
theorem IsNormalizedFrameFamily.adelic_ne_zero [dx.IsAddHaarMeasure] [dw.IsAddHaarMeasure]
    [dy.IsHaarMeasure] (h : IsNormalizedFrameFamily σ a c b dx dw dy ν)
    (hσ : σ.IsSecondKind) (hdiv : ∀ u : B, u ≠ 0 → IsUnit u) (i : rationalLevels σ) :
    adelicFrameFiber σ a dx dw dy ν i ≠ 0 := by
  have := h.finite_on_compacts σ a c b i
  apply prod_nonzero _ (h.ne_zero σ a c b hσ hdiv i)
  apply (Measure.map_ne_zero_iff (continuous_frameChart σ a i).measurable.aemeasurable).mpr
  exact prod_nonzero (NeZero.ne dx) (prod_nonzero (NeZero.ne dw) (NeZero.ne dy))

end Langlands.Global.WeilSiegel
