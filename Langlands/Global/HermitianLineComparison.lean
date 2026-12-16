import Langlands.Global.HermitianNullVolume
import Langlands.Global.HermitianPlaneInclusion
import Langlands.Global.OrbitRectangleScale

/-! # Comparing Hermitian line masses by two orbit rectangles -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 4096
set_option maxHeartbeats 350000
open Langlands.Shimura Module Set

namespace Langlands.Global.WeilSiegel


open MeasureTheory MeasureTheory.Measure
open scoped TensorProduct ENNReal
open LeftCosetSpace
variable {B : Type} [Ring B] [Algebra ℚ B]
    (σ : AlgebraInvolution ℚ B) (a : rationalLevels σ)
variable [Module.Finite ℚ B]
local notation "A" => ℝ ⊗[ℚ] B
local notation "Af" => FiniteAdeles ℚ
local notation "Bf" => Af ⊗[ℚ] B
local notation "Xf" => (Bf × Bf × Bf)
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
private local instance : MeasurableSpace Aˣ := borel _
private local instance : BorelSpace Aˣ := ⟨rfl⟩
private local instance : T2Space Af := t2Space_finiteAdeles ℚ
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
private local instance : MeasurableSpace Bfˣ := borel _
private local instance : BorelSpace Bfˣ := ⟨rfl⟩
local notation "L" => adelicFrameLineGroup σ a
local notation "P" => (A × Bf)
local notation "J" => adelicFrameSkew σ
local notation "H" => adelicFrameUnitary σ a
local notation "T" => adelicUnitaryAction σ a
local notation "k" => frameNullInclusion σ a
local notation "Λ" => AddMonoidHom.range (frameShiftDiagonal (B := B))
local notation "Ω" => AddMonoidHom.range (frameSkewDiagonal σ)
local notation "U" => frameLineDomain σ a

attribute [local instance] secondCountable_adelicFrameLineGroup borel_adelicFrameLineGroup
  locallyCompact_adelicFrameLineGroup secondCountable_adelicFrameNullGroup
  borel_adelicFrameNullGroup secondCountable_adelicFrameSkew borel_adelicFrameSkew

variable [IsSimpleRing B] (t : rationalLevels σ) (ha : IsUnit (a:B)) (ht : IsUnit (t:B))
local notation "K" => adelicFrameStabilizer σ t t
local notation "Γ" => Subgroup.comap (Subgroup.subtype K) (MonoidHom.range (frameUnitaryDiagonal σ t))

/-- The relative factor between the null orbit and the coefficient orbit,
using the same ambient measure and the same normalized family on both. -/
def HasFrameLineScale (ρ : Measure L) (dp : Measure P) (ds : Measure J)
    (κ : Measure K) (r : ℝ≥0∞) : Prop :=
  ∃ (n d : ℕ) (c : Basis (Fin n) ℚ (rationalLevels σ)) (b : Basis (Fin d) ℚ (B × B × B))
    (dx : Measure A) (dw : Measure σ.realSkew) (dy : Measure Aˣ)
    (ν : rationalLevels σ → Measure Xf) (μ : Measure H) (s : ℝ≥0∞),
    dx.IsAddHaarMeasure ∧ dw.IsAddHaarMeasure ∧ dy.IsHaarMeasure ∧ μ.IsHaarMeasure ∧
    IsNormalizedFrameFamily σ a c b dx dw dy ν ∧
    HasOrbitRectangleScale k (frameOrbitProjection σ a T 0) μ
      (adelicFrameNullMeasure σ a ha ρ dp ds) (adelicFrameFiber σ a dx dw dy ν 0) (s * r) ∧
    HasOrbitRectangleScale (framePlaneInclusion σ a t ht) (frameOrbitProjection σ a T a) μ
      κ (adelicFrameFiber σ a dx dw dy ν a) s

variable {σ a t ha ht} {ρ : Measure (adelicFrameLineGroup σ a)}
    {dp : Measure ((ℝ ⊗[ℚ] B) × (Af ⊗[ℚ] B))} {ds : Measure (adelicFrameSkew σ)}
    {κ : Measure (adelicFrameStabilizer σ t t)} {r v : ℝ≥0∞}
    [ρ.IsHaarMeasure] [dp.IsAddHaarMeasure] [ds.IsAddHaarMeasure] [SFinite ds] [κ.IsHaarMeasure]

/-- Eliminate the ambient domain mass from the two orbit formulas. -/
theorem HasFrameLineScale.mass_eq (h : HasFrameLineScale σ a t ha ht ρ dp ds κ r)
    (hσ : σ.IsSecondKind) (hdiv : ∀ u : B, u ≠ 0 → IsUnit u)
    (hv : HasFiniteDomainMass Γ κ v)
    {V : Set P} {Y : Set J} (hV : IsFiniteAddTransversal Λ dp V) (hY : IsFiniteAddTransversal Ω ds Y) :
    ρ U * (dp V * ds Y) = v * r := by
  obtain ⟨n,d,c,b,dx,dw,dy,ν,μ,s,hx,hw,hy,hμ,hf,h₀,h₁⟩ := h
  have ez := h₀.mass_eq (hf.null_rectangle_ratio σ a ha ρ dp ds c b hσ hdiv μ hV hY)
  have ea := h₁.mass_eq (hf.plane_rectangle_ratio σ a t ht c b ha hσ hdiv μ hv)
  rw [ez,ea,mul_assoc]

/-- For two coefficients with the same relative factor, the masses of the
rational line domains agree. Both translation measures can be arbitrary. -/
theorem HasFrameLineScale.line_mass_eq (h : HasFrameLineScale σ a t ha ht ρ dp ds κ r)
    {a' : rationalLevels σ} {ha' : IsUnit (a':B)} {ρ' : Measure (adelicFrameLineGroup σ a')}
    [ρ'.IsHaarMeasure] (h' : HasFrameLineScale σ a' t ha' ht ρ' dp ds κ r)
    (hσ : σ.IsSecondKind) (hdiv : ∀ u : B, u ≠ 0 → IsUnit u)
    (hv : HasFiniteDomainMass Γ κ v) : ρ U = ρ' (frameLineDomain σ a') := by
  obtain ⟨V,hV⟩ := exists_frameShiftTransversal dp
  obtain ⟨Y,hY⟩ := exists_frameSkewTransversal σ ds
  apply (ENNReal.mul_left_inj (mul_ne_zero hV.positive hY.positive)
    (ENNReal.mul_ne_top hV.finite hY.finite)).mp
  exact (h.mass_eq hσ hdiv hv hV hY).trans (h'.mass_eq hσ hdiv hv hV hY).symm

end Langlands.Global.WeilSiegel
