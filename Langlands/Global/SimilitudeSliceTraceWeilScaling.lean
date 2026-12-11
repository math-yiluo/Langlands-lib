import Langlands.Analysis.Local.OpenImageWeilProductMass
import Langlands.Global.SimilitudeSliceKernelTraceProduct

/-! # Comparison of Weil kernel scales from real trace boxes -/

noncomputable section

open Filter Langlands.Global Langlands.LinearLieGroup Langlands.QuotientIntegration
  Langlands.Shimura MeasureTheory Set Topology
open scoped ENNReal NNReal TensorProduct

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 4096

namespace Langlands.Shimura.AlgebraInvolution

attribute [local instance high] BaseChange.leftQuotientMeasurableSpace
attribute [local instance] BaseChange.leftQuotient_borelSpace finiteAdelicBorel

private theorem div_of_rectangle_mass {a b k e r x : ℝ≥0∞} {c : ℝ≥0}
    (hm : a * b = (c : ℝ≥0∞) * (r * e) * x) (hb : b = k * e)
    (he : e ≠ 0) (he' : e ≠ ∞) (hr : r.toReal ≠ 0) (hk : k.toReal ≠ 0) :
    a.toReal / r.toReal = (c : ℝ) * x.toReal / k.toReal := by
  have h : a * k = (c : ℝ≥0∞) * x * r := by
    apply (ENNReal.mul_left_inj he he').mp
    rw [hb] at hm
    simpa only [mul_assoc, mul_comm, mul_left_comm] using hm
  apply (div_eq_div_iff hr hk).mpr
  simpa only [ENNReal.toReal_mul, ENNReal.coe_toReal] using congrArg ENNReal.toReal h

variable {B : Type} [Ring B] [Algebra ℚ B] [Module.Finite ℚ B] [IsSimpleRing B]

local notation "A" => ℝ ⊗[ℚ] B
local notation "Z" ρ:max => AlgebraInvolution.realCentralSkew ρ
local notation "S" ρ:max =>
  Submodule.baseChange ℝ (AlgebraInvolution.rationalSpecialUnitaryLie ρ)

private local instance : TopologicalSpace A := moduleTopology ℝ A
private local instance : IsModuleTopology ℝ A := ⟨rfl⟩
private local instance : NormedRing A := BaseChange.finiteAlgebraNormedRing ℝ A
private local instance : NormedAlgebra ℝ A := BaseChange.finiteAlgebraNormedAlgebra ℝ A
private local instance : CompleteSpace A := FiniteDimensional.complete ℝ A

private local instance (ρ : AlgebraInvolution ℚ B) : T2Space ρ.SlicePoints :=
  ρ.slicePoints_t2Space
private local instance (ρ : AlgebraInvolution ℚ B) : LocallyCompactSpace ρ.SlicePoints :=
  ρ.slicePoints_locallyCompactSpace
private local instance (ρ : AlgebraInvolution ℚ B) : SecondCountableTopology ρ.SlicePoints := by
  let : SecondCountableTopology (FiniteAdeles ℚ) := finiteAdeles_secondCountableTopology ℚ
  let : SecondCountableTopology (ρ.Points ℝ) :=
    KottwitzLocal.points_secondCountableTopology ρ ℝ
  let : SecondCountableTopology ρ.realSlice :=
    TopologicalSpace.Subtype.secondCountableTopology (ρ.realSlice : Set (ρ.Points ℝ))
  let : SecondCountableTopology ρ.FiniteAdelicPoints :=
    KottwitzLocal.points_secondCountableTopology ρ (FiniteAdeles ℚ)
  exact inferInstanceAs (SecondCountableTopology (ρ.realSlice × ρ.FiniteAdelicPoints))

private local instance (ρ : AlgebraInvolution ℚ B) : BorelSpace ρ.FiniteAdelicPoints := ⟨rfl⟩
private local instance (σ ρ : AlgebraInvolution ℚ B) :
    MeasurableSpace (σ.realSpecialUnitaryUnits ρ) := borel _

variable (σ ρ : AlgebraInvolution ℚ B)

/-- Real ambient box mass divided by special unitary box mass and central coordinate volume. -/
def realSliceTraceBoxRatio (μ : Measure ρ.realSlice)
    {d e : ℕ} (bZ : Module.Basis (Fin d) ℝ (Z ρ)) (bS : Module.Basis (Fin e) ℝ (S ρ))
    (ε : ℝ) : ℝ :=
  μ.real (ρ.realSliceExponentialBox
    (((bZ.prod bS).map ρ.realSkewSumEquiv).reindex finSumFinEquiv) ε) /
  (σ.realSpecialUnitaryTraceHaar ρ).real
    ((σ.isExpLieAlgebra_realSpecialUnitaryUnits ρ).exponentialBox bS ε) /
  (2 * ε) ^ d

variable {κ : Type} [Fintype κ] (b : Module.Basis κ ℚ B)
  (hσ : σ.IsSecondKind) (a : Bˣ) (ha : σ (a : B) = a)

local notation "τ" => AlgebraInvolution.hermitianTwist σ a ha
local notation "T" => AlgebraInvolution.rationalNormMultiplierNormOne σ hσ
local notation "p" => AlgebraInvolution.rationalNormMultiplierSliceMap b σ hσ
local notation "q" => AlgebraInvolution.rationalTwistNormMultiplierSliceMap b σ hσ a ha
local notation "E" => σ.rationalNormMultiplierSliceKernelProductEquiv b hσ
local notation "E'" => σ.rationalTwistNormMultiplierSliceKernelProductEquiv b hσ a ha
local notation "pI" => MonoidHom.comp (rationalNormMultiplierMap σ hσ ℝ)
  (Subgroup.subtype (realSlice σ))
local notation "qI" => MonoidHom.comp (rationalTwistNormMultiplierMap σ hσ ℝ a ha)
  (Subgroup.subtype (realSlice (τ)))
local notation "pF" => rationalFiniteNormMultiplierMap σ hσ
local notation "qF" => rationalTwistFiniteNormMultiplierMap σ hσ a ha

private local instance : MeasurableSpace (pI).ker := borel _
private local instance : MeasurableSpace (qI).ker := borel _
private local instance : MeasurableSpace (pF).ker := borel _
private local instance : MeasurableSpace (qF).ker := borel _

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 60000 in
/-- Matched open finite sets with a common ambient-to-kernel factor determine
the same Weil kernel scale on both slices when the real trace densities are one. -/
theorem eq_weilKernelTraceScalars_of_finiteFiberMass
    {m : Measure σ.SlicePoints} {m' : Measure (τ).SlicePoints} {μD : Measure T}
    (w : OpenImageKernelWeilData (p).toMonoidHom σ.rationalSliceSubgroup m μD)
    (w' : OpenImageKernelWeilData (q).toMonoidHom (τ).rationalSliceSubgroup m' μD)
    (hp : IsOpenMap p) (hq : IsOpenMap q)
    {μI : Measure σ.realSlice} {μI' : Measure (τ).realSlice}
    {μF : Measure σ.FiniteAdelicPoints} {μF' : Measure (τ).FiniteAdelicPoints}
    (hm : σ.IsSliceProductHaar μI μF m) (hm' : (τ).IsSliceProductHaar μI' μF' m')
    (hI : σ.HasSliceTraceDensity μI 1) (hI' : (τ).HasSliceTraceDensity μI' 1)
    {νF : Measure (pF).ker} [SFinite νF] {νF' : Measure (qF).ker} [SFinite νF']
    {c c' : ℝ≥0}
    (hc : w.kernelMeasure.map (E) = c • σ.rationalNormMultiplierSliceKernelTraceProduct hσ νF)
    (hc' : w'.kernelMeasure.map (E') =
      c' • σ.rationalTwistNormMultiplierSliceKernelTraceProduct hσ a ha νF')
    {D : Set σ.FiniteAdelicPoints} {D' : Set (τ).FiniteAdelicPoints}
    (hD : IsOpen D) (hD' : IsOpen D') (himg : pF '' D = qF '' D')
    {K eF eF' : ℝ≥0∞} (hK : K ≠ 0) (hK' : K ≠ ∞)
    (heF : eF ≠ 0) (heFtop : eF ≠ ∞) (heF' : eF' ≠ 0) (heF'top : eF' ≠ ∞)
    (hF : μF D = K * eF) (hF' : μF' D' = K * eF')
    (hνF : ∀ g ∈ D, νF (rightCosetFiber (pF).ker D g) = eF)
    (hνF' : ∀ g ∈ D', νF' (rightCosetFiber (qF).ker D' g) = eF')
    {d e e' : ℕ} (bZ : Module.Basis (Fin d) ℝ (Z σ))
    (bS : Module.Basis (Fin e) ℝ (S σ)) (bS' : Module.Basis (Fin e') ℝ (S (τ))) :
    c = c' := by
  let bZ' := σ.realTwistCentralTraceBasis a ha bZ
  let bI := ((bZ.prod bS).map σ.realSkewSumEquiv).reindex finSumFinEquiv
  let bI' := ((bZ'.prod bS').map (τ).realSkewSumEquiv).reindex finSumFinEquiv
  let η := σ.realSpecialUnitaryTraceHaar σ
  let η' := σ.realSpecialUnitaryTraceHaar (τ)
  let R := Real.sqrt |(σ.realCentralSkewTraceForm.toMatrix bZ).det|
  have hR : 0 < R := Real.sqrt_pos.2 (abs_pos.2
    ((LinearMap.BilinForm.nondegenerate_iff_det_ne_zero bZ).mp
      σ.realSplitTraceForms_nondegenerate.1))
  have hR' : Real.sqrt |((τ).realCentralSkewTraceForm.toMatrix bZ').det| = R := by
    dsimp only [bZ', R]
    rw [σ.realCentralSkewTraceForm_toMatrix_twist a ha bZ]
  let r := σ.realSliceTraceBoxRatio σ μI bZ bS
  let r' := σ.realSliceTraceBoxRatio (τ) μI' bZ' bS'
  have hr : Tendsto r (𝓝[>] 0) (𝓝 R) :=
    σ.tendsto_realSlice_specialUnitary_box_ratio σ hI
      (σ.realSpecialUnitaryTraceHaar_spec σ).2 bZ bS
  have hr' : Tendsto r' (𝓝[>] 0) (𝓝 R) :=
    hR' ▸ σ.tendsto_realSlice_specialUnitary_box_ratio (τ) hI'
      (σ.realSpecialUnitaryTraceHaar_spec (τ)).2 bZ' bS'
  have heq : (fun ε => (c' : ℝ) * r ε) =ᶠ[𝓝[>] 0] (fun ε => (c : ℝ) * r' ε) := by
    let := hm.haar
    let := hm'.haar
    let := w.kernelRightInvariant
    let := w'.kernelRightInvariant
    filter_upwards [self_mem_nhdsWithin, σ.eventually_injOn_realCentralTraceBox a ha hσ bZ,
      σ.eventually_isOpen_realSliceExponentialBox bI,
      (τ).eventually_isOpen_realSliceExponentialBox bI',
      hr.eventually (Ioi_mem_nhds hR), hr'.eventually (Ioi_mem_nhds hR)] with
      ε hε hZ ho ho' hpos hpos'
    have hε' : 0 < ε := hε
    let V := σ.realSliceExponentialBox bI ε
    let V' := (τ).realSliceExponentialBox bI' ε
    let W := (σ.isExpLieAlgebra_realSpecialUnitaryUnits σ).exponentialBox bS ε
    let W' := (σ.isExpLieAlgebra_realSpecialUnitaryUnits (τ)).exponentialBox bS' ε
    have hW : (η W).toReal ≠ 0 := by
      intro hz
      change 0 < μI.real V / (η W).toReal / (2 * ε) ^ d at hpos
      rw [hz, div_zero, zero_div] at hpos
      exact (lt_irrefl _ hpos)
    have hW' : (η' W').toReal ≠ 0 := by
      intro hz
      change 0 < μI'.real V' / (η' W').toReal / (2 * ε) ^ d at hpos'
      rw [hz, div_zero, zero_div] at hpos'
      exact (lt_irrefl _ hpos')
    have hrect : p '' (V ×ˢ D) = q '' (V' ×ˢ D') :=
      σ.image_rationalNormMultiplierSliceMap_prod_eq b hσ a ha V D V' D'
        (σ.image_realSliceExponentialBox_twist a ha hσ bZ bS bS' hε') himg
    have hmass := w.measure_eq_mul_of_constant_fiber_mass (p).continuous hp (ho.prod hD)
      ((c : ℝ≥0∞) * (η W * eF)) (by
        intro g hg
        have he := σ.measure_rightCosetFiber_rationalNormMultiplierSlice b hσ
          w.kernelMeasure νF c hc bZ bS hε' hZ.1 (g := g) hg.1 D
        rw [hνF g.2 hg.2] at he
        exact he)
    have hmass' := w'.measure_eq_mul_of_constant_fiber_mass (q).continuous hq (ho'.prod hD')
      ((c' : ℝ≥0∞) * (η' W' * eF')) (by
        intro g hg
        have he := σ.measure_rightCosetFiber_rationalTwistNormMultiplierSlice b hσ a ha
          w'.kernelMeasure νF' c' hc' bZ' bS' hε' hZ.2 (g := g) hg.1 D'
        rw [hνF' g.2 hg.2] at he
        exact he)
    rw [hm.rectangle V D ho.measurableSet hD.measurableSet] at hmass
    rw [hm'.rectangle V' D' ho'.measurableSet hD'.measurableSet] at hmass'
    have hratio := div_of_rectangle_mass hmass hF heF heFtop hW
      (ENNReal.toReal_ne_zero.mpr ⟨hK, hK'⟩)
    have hratio' := div_of_rectangle_mass hmass' hF' heF' heF'top hW'
      (ENNReal.toReal_ne_zero.mpr ⟨hK, hK'⟩)
    change (c' : ℝ) * ((μI V).toReal / (η W).toReal / (2 * ε) ^ d) =
      (c : ℝ) * ((μI' V').toReal / (η' W').toReal / (2 * ε) ^ d)
    rw [hratio, hratio']
    have him := congrArg μD hrect
    change μD ((p).toMonoidHom '' (V ×ˢ D)) = μD ((q).toMonoidHom '' (V' ×ˢ D')) at him
    rw [him]
    ring
  have hs : Tendsto (fun ε => (c' : ℝ) * r ε) (𝓝[>] 0) (𝓝 ((c : ℝ) * R)) :=
    (tendsto_const_nhds.mul hr').congr' (Filter.EventuallyEq.symm heq)
  exact NNReal.coe_injective (mul_right_cancel₀ hR.ne'
    (tendsto_nhds_unique hs (tendsto_const_nhds.mul hr)))

end Langlands.Shimura.AlgebraInvolution
