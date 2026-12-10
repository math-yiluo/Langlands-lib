import Langlands.Geometry.Manifold.LinearLieGroup.ExponentialDensityChart
import Langlands.Shimura.Unitary.UnitaryLastRowProductChart

/-!
# Last-row product boxes in basis coordinates

The last-row chart sends a coordinate box to the product of a vertical
exponential box and a horizontal exponential box. Its trace density
contains the horizontal Gram factor \(2^m\).
-/

open Filter Matrix MeasureTheory Metric Set
open Langlands.LinearLieGroup
open scoped ContDiff Matrix.Norms.L2Operator Topology

namespace Langlands.Shimura

noncomputable section

set_option autoImplicit false

local notation "M" k:max => Matrix (Fin k) (Fin k) ℂ
local notation "U" k:max => signatureUnitary k k
local notation "V" k:max => skewCommutant (signatureAdjoint k k) (1 : M k)
local notation "W" k:max => skewAdjoint.submodule ℝ (M k)
local notation "Q" k:max => (Matrix (Fin 1) (Fin k) ℂ × ℝ)
local notation "dₕ" k:max => Fintype.card (UnitaryLastRowIndex k)
local notation "eK" k:max => definiteSignatureUnitaryEquiv k
local notation "eV" k:max => (LinearEquiv.ofEq _ _ (signatureSkewCommutant_definite k))
local notation "expModel" k:max => isExpLieAlgebra_signatureUnitary k k
local notation "B" k:max => LinearMap.BilinForm.restrict (matrixRealTraceForm k) (V k)

variable {m d : ℕ}

private def lastRowIndexEquiv (m d : ℕ) :
    Fin d ⊕ UnitaryLastRowIndex m ≃ Fin (d + dₕ m) :=
  (Equiv.sumCongr (Equiv.refl _) (Fintype.equivFin _)).trans finSumFinEquiv

private def lastRowProductBasis (b : Module.Basis (Fin d) ℝ (V m)) :
    Module.Basis (Fin (d + dₕ m)) ℝ (↥(W m) × Q m) :=
  ((b.map (eV m)).prod (unitaryLastRowBasis m)).reindex (lastRowIndexEquiv m d)

/-- Use the vertical and horizontal basis coordinates in the last-row chart. -/
def unitaryLastRowBasisChart (b : Module.Basis (Fin d) ℝ (V m)) :
    (Fin (d + dₕ m) → ℝ) → U (m + 1) :=
  unitaryLastRowProductChart m ∘ (lastRowProductBasis b).equivFunL.symm

theorem continuous_unitaryLastRowBasisChart (b : Module.Basis (Fin d) ℝ (V m)) :
    Continuous (unitaryLastRowBasisChart b) :=
  (continuous_unitaryLastRowProductChart m).comp (lastRowProductBasis b).equivFunL.symm.continuous

private theorem mem_basisBox_iff {I E : Type*} [Fintype I] [AddCommGroup E] [Module ℝ E]
    (b : Module.Basis I ℝ E) {x : E} {ε : ℝ} (hε : 0 < ε) :
    x ∈ b.equivFun.symm '' ball 0 ε ↔ ∀ i, |b.repr x i| < ε := by
  rw [b.equivFun.image_symm_eq_preimage, Set.mem_preimage, Metric.mem_ball, dist_zero_right,
    pi_norm_lt_iff hε]
  rfl

private theorem lastRowProductBasis_box (b : Module.Basis (Fin d) ℝ (V m)) {ε : ℝ} (hε : 0 < ε) :
    (lastRowProductBasis b).equivFun.symm '' ball 0 ε =
      ((b.map (eV m)).equivFun.symm '' ball 0 ε) ×ˢ
        (((unitaryLastRowBasis m).reindex (Fintype.equivFin _)).equivFun.symm '' ball 0 ε) := by
  ext x
  simp only [Set.mem_prod, mem_basisBox_iff _ hε, lastRowProductBasis,
    Module.Basis.repr_reindex_apply]
  rw [(lastRowIndexEquiv m d).symm.forall_congr_left]
  simp only [Equiv.symm_symm, Equiv.symm_apply_apply]
  rw [Sum.forall]
  simp only [Module.Basis.prod_repr_inl, Module.Basis.prod_repr_inr]
  exact and_congr_right (fun _ => (Fintype.equivFin (UnitaryLastRowIndex m)).forall_congr_left)

private theorem lastRowHorizontal_eq (y : Fin (dₕ m) → ℝ) :
    unitaryLastRowHorizontal m y = unitaryLastRowLieCoordinates
      (0, ((unitaryLastRowBasis m).reindex (Fintype.equivFin _)).equivFun.symm y) := by
  let e := Fintype.equivFin (UnitaryLastRowIndex m)
  let c := unitaryLastRowBasis m
  let E := c.equivFun.trans (LinearEquiv.piCongrLeft ℝ (fun _ : Fin (dₕ m) => ℝ) e)
  change unitaryLastRowLieCoordinates (0, E.symm y) =
    unitaryLastRowLieCoordinates (0, (c.reindex e).equivFun.symm y)
  have hE : E = (c.reindex e).equivFun := by
    ext x i
    simp [E, LinearEquiv.piCongrLeft, LinearEquiv.piCongrLeft', Equiv.piCongrLeft']
  rw [hE]

private theorem unitarySkewExp_map_basis (b : Module.Basis (Fin d) ℝ (V m)) :
    unitarySkewExp m ∘ (b.map (eV m)).equivFun.symm =
      eK m ∘ (expModel m).expG ∘ b.equivFun.symm := by
  funext x
  rw [Module.Basis.map_equivFun]
  apply Subtype.ext
  rw [Function.comp_apply, unitarySkewExp_val, Function.comp_apply,
    definiteSignatureUnitaryEquiv_val]
  rfl

/-- A last-row product box decomposes into the two exponential box images. -/
theorem image_unitaryLastRowBasisChart (b : Module.Basis (Fin d) ℝ (V m)) {ε : ℝ} (hε : 0 < ε) :
    eK (m + 1) '' (unitaryLastRowBasisChart b '' ball 0 ε) =
      Set.image2 (fun a x => unitaryLastRowBlock m a * unitaryLastRowHorizontalExp m x)
        (eK m '' (expModel m).exponentialBox b ε) (ball 0 ε) := by
  let c := (unitaryLastRowBasis m).reindex (Fintype.equivFin _)
  change eK (m + 1) '' ((unitaryLastRowProductChart m ∘ (lastRowProductBasis b).equivFun.symm) ''
      ball 0 ε) = _
  rw [Set.image_comp, lastRowProductBasis_box b hε, ← Set.image_comp]
  have hv : eK m '' (expModel m).exponentialBox b ε =
      unitarySkewExp m '' ((b.map (eV m)).equivFun.symm '' ball 0 ε) := by
    rw [IsExpLieAlgebra.exponentialBox, ← Set.image_comp, ← Set.image_comp, unitarySkewExp_map_basis]
  have h (x : W m) (y : Fin (dₕ m) → ℝ) :
      (eK (m + 1) ∘ unitaryLastRowProductChart m) (x, c.equivFun.symm y) =
        unitaryLastRowBlock m (unitarySkewExp m x) * unitaryLastRowHorizontalExp m y := by
    rw [Function.comp_apply, unitaryLastRowProductChart, map_mul, ContinuousMulEquiv.apply_symm_apply,
      unitaryLastRowHorizontalExp, lastRowHorizontal_eq]
  rw [hv, Set.image2_image_left,
    Set.image_prod (f := fun x z => (eK (m + 1) ∘ unitaryLastRowProductChart m) (x, z)),
    Set.image2_image_right]
  exact Set.image2_congr' h

/-- The horizontal Gram factor contributes \(2^m\) to the normalized
mass of the last-row product boxes. -/
theorem tendsto_unitaryLastRowBasisChartMass
    [MeasurableSpace (U (m + 1))] [BorelSpace (U (m + 1))]
    (μ : Measure (U (m + 1))) [μ.IsHaarMeasure] {c : ℝ}
    (hμ : (expModel (m + 1)).HasExponentialDensity μ (B (m + 1)) c)
    (b : Module.Basis (Fin d) ℝ (V m)) :
    Tendsto (normalizedChartBoxMass μ (unitaryLastRowBasisChart b)) (𝓝[>] 0)
      (𝓝 (c * ((2 : ℝ) ^ m * Real.sqrt |(LinearMap.BilinForm.toMatrix b (B m)).det|))) := by
  let e := lastRowIndexEquiv m d
  let a := b.map (eV m)
  let b₀ := lastRowProductBasis b
  let L := unitaryLastRowLieCoordinates (m := m)
  let b₁ := b₀.map L
  have h₀ : unitaryLastRowBasisChart b 0 = 1 := by
    simp [unitaryLastRowBasisChart, Function.comp_apply]
  have hs : ContDiff ℝ 1 ((fun g : U (m + 1) => g.val.val) ∘ unitaryLastRowBasisChart b) :=
    (contDiff_unitaryLastRowProductChart m).comp b₀.equivFunL.symm.contDiff
  have hd : HasFDerivAt ((fun g : U (m + 1) => g.val.val) ∘ unitaryLastRowBasisChart b)
      ((V (m + 1)).subtypeL.comp b₁.equivFunL.symm.toContinuousLinearMap) 0 := by
    have h := (b₀.equivFunL.symm.map_zero.symm ▸
      hasFDerivAt_unitaryLastRowProductChart_zero m).comp
        0 b₀.equivFunL.symm.toContinuousLinearMap.hasFDerivAt
    refine h.congr_fderiv (ContinuousLinearMap.ext fun x => ?_)
    change (L (b₀.equivFun.symm x)).val = (b₁.equivFun.symm x).val
    rw [show b₁ = b₀.map L from rfl, Module.Basis.map_equivFun]
    rfl
  have hlim := (expModel (m + 1)).tendsto_normalizedChartBoxMass_of_hasExponentialDensity
    hμ b₁ h₀ hs hd
  have hGram : LinearMap.BilinForm.toMatrix b₁ (B (m + 1)) =
      Matrix.reindex e e
        (LinearMap.BilinForm.toMatrix (unitaryLastRowLieBasis a) (B (m + 1))) := by
    ext i j
    simp [LinearMap.BilinForm.toMatrix_apply, b₁, b₀, lastRowProductBasis,
      unitaryLastRowLieBasis, a, L, e, Module.Basis.reindex_apply, Matrix.reindex_apply]
  have hVert : LinearMap.BilinForm.toMatrix a
      (LinearMap.BilinForm.restrict (matrixRealTraceForm m) (W m)) =
      LinearMap.BilinForm.toMatrix b (B m) := by
    ext i j
    rw [LinearMap.BilinForm.toMatrix_apply, LinearMap.BilinForm.toMatrix_apply]
    rfl
  rwa [hGram, Matrix.det_reindex_self, sqrt_abs_det_unitaryLastRowTraceGram, hVert] at hlim

end

end Langlands.Shimura
