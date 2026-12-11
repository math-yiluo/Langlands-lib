import Langlands.Global.SimilitudeRealSliceTraceFibers
import Langlands.Global.SimilitudeSliceNormMultiplierProduct

/-! # Product measures and slice fibers for the norm-multiplier kernels -/

noncomputable section

open Function Langlands.Global Langlands.LinearLieGroup Langlands.QuotientIntegration
  Langlands.Shimura MeasureTheory Set
open scoped ENNReal NNReal TensorProduct

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 4096

namespace Langlands.Shimura.AlgebraInvolution

private theorem measure_rightCosetFiber_prod
    {G₁ G₂ U : Type*} [Group G₁] [Group G₂] [Group U]
    [TopologicalSpace G₁] [TopologicalSpace G₂] [TopologicalSpace U]
    {H : Subgroup (G₁ × G₂)} {H₁ : Subgroup G₁} {H₂ : Subgroup G₂}
    [mH : MeasurableSpace H] [bH : BorelSpace H] [mulH : MeasurableMul H]
    [MeasurableSpace H₁] [BorelSpace H₁] [MeasurableSpace H₂] [BorelSpace (H₁ × H₂)]
    [MeasurableSpace U] [BorelSpace U]
    (E : H ≃ₜ* H₁ × H₂) (e : H₁ ≃ₜ* U)
    (h₁ : ∀ k : H, (E k).1.val = k.val.1) (h₂ : ∀ k : H, (E k).2.val = k.val.2)
    (μ : Measure H) [μ.IsMulRightInvariant] (η : Measure U)
    (ν : Measure H₂) [SFinite ν] (c : ℝ≥0)
    (hμ : μ.map E = c • (η.map e.symm).prod ν)
    {A : Set G₁} {D : Set G₂} {W : Set U} {g : G₁ × G₂} {j : H₁}
    (hA : rightCosetFiber H₁ A g.1 = (fun k : H₁ => e (k * j)) ⁻¹' W) :
    μ (rightCosetFiber H (A ×ˢ D) g) =
      (c : ℝ≥0∞) * (η W * ν (rightCosetFiber H₂ D g.2)) := by
  let t := E.symm (j, 1)
  let F := rightCosetFiber H₂ D g.2
  have ht : E t = (j, 1) := E.apply_symm_apply _
  have hset : rightCosetFiber H (A ×ˢ D) g =
      (fun k : H => k * t) ⁻¹' (E ⁻¹' ((e ⁻¹' W) ×ˢ F)) := by
    ext k
    change (k.val.1 * g.1 ∈ A ∧ k.val.2 * g.2 ∈ D) ↔
      (e (E (k * t)).1 ∈ W ∧ ((E (k * t)).2).val * g.2 ∈ D)
    have hmul : E (k * t) = E k * (j, 1) := by rw [_root_.map_mul, ht]
    rw [hmul]
    have hk : (E k).1 ∈ rightCosetFiber H₁ A g.1 ↔ e ((E k).1 * j) ∈ W :=
      Set.ext_iff.mp hA _
    change (k.val.1 * g.1 ∈ A ∧ k.val.2 * g.2 ∈ D) ↔
      (e ((E k).1 * j) ∈ W ∧ ((E k).2 * 1).val * g.2 ∈ D)
    rw [mul_one, ← h₁ k, ← h₂ k]
    exact and_congr hk Iff.rfl
  have he : η.map e.symm (e ⁻¹' W) = η W := by
    have hm := e.toHomeomorph.toMeasurableEquiv.symm.map_apply (μ := η) (e ⁻¹' W)
    change η.map e.symm (e ⁻¹' W) = η (e.symm ⁻¹' (e ⁻¹' W)) at hm
    rw [hm]
    congr 1
    ext u
    change e (e.symm u) ∈ W ↔ u ∈ W
    rw [e.apply_symm_apply]
  have hE := E.toHomeomorph.toMeasurableEquiv.map_apply (μ := μ) ((e ⁻¹' W) ×ˢ F)
  change μ.map E ((e ⁻¹' W) ×ˢ F) = μ (E ⁻¹' ((e ⁻¹' W) ×ˢ F)) at hE
  rw [hset, measure_preimage_mul_right, ← hE, hμ, Measure.coe_nnreal_smul_apply,
    Measure.prod_prod, he]

variable {B : Type} [Ring B] [Algebra ℚ B] [Module.Finite ℚ B] [IsSimpleRing B]

local notation "A" => ℝ ⊗[ℚ] B

private local instance : TopologicalSpace A := moduleTopology ℝ A
private local instance : IsModuleTopology ℝ A := ⟨rfl⟩
private local instance : NormedRing A := BaseChange.finiteAlgebraNormedRing ℝ A
private local instance : NormedAlgebra ℝ A := BaseChange.finiteAlgebraNormedAlgebra ℝ A
private local instance : CompleteSpace A := FiniteDimensional.complete ℝ A

private local instance {G T : Type*} [Group G] [Group T] [TopologicalSpace G]
    (p : G →* T) : MeasurableSpace p.ker := borel _
private local instance {G T : Type*} [Group G] [Group T] [TopologicalSpace G]
    (p : G →* T) : BorelSpace p.ker := ⟨rfl⟩
private local instance (priority := high) {G₁ G₂ T₁ T₂ : Type*}
    [Group G₁] [Group G₂] [Group T₁] [Group T₂]
    [TopologicalSpace G₁] [TopologicalSpace G₂] [SecondCountableTopology G₁]
    (p₁ : G₁ →* T₁) (p₂ : G₂ →* T₂) : BorelSpace (p₁.ker × p₂.ker) := by
  let : SecondCountableTopology p₁.ker := TopologicalSpace.Subtype.secondCountableTopology _
  exact Prod.borelSpace (α := p₁.ker) (β := p₂.ker)
private local instance (σ ρ : AlgebraInvolution ℚ B) :
    MeasurableSpace (σ.realSpecialUnitaryUnits ρ) := borel _
private local instance (σ ρ : AlgebraInvolution ℚ B) :
    BorelSpace (σ.realSpecialUnitaryUnits ρ) := ⟨rfl⟩

private local instance (ρ : AlgebraInvolution ℚ B) : SecondCountableTopology ρ.realSlice := by
  let : SecondCountableTopology (ρ.Points ℝ) :=
    KottwitzLocal.points_secondCountableTopology ρ ℝ
  exact TopologicalSpace.Subtype.secondCountableTopology _

variable {κ : Type} [Fintype κ] (b : Module.Basis κ ℚ B)
  (σ : AlgebraInvolution ℚ B) (hσ : σ.IsSecondKind)

local notation "Z" ρ:max => AlgebraInvolution.realCentralSkew ρ
local notation "S" ρ:max =>
  Submodule.baseChange ℝ (AlgebraInvolution.rationalSpecialUnitaryLie ρ)
local notation "pI" => MonoidHom.comp (rationalNormMultiplierMap σ hσ ℝ)
  (Subgroup.subtype (realSlice σ))
local notation "pF" => rationalFiniteNormMultiplierMap σ hσ
local notation "f" => ContinuousMonoidHom.toMonoidHom
  (AlgebraInvolution.rationalNormMultiplierSliceMap b σ hσ)
local notation "eI" => σ.rationalNormMultiplierRealKernelEquiv hσ
local notation "E" => σ.rationalNormMultiplierSliceKernelProductEquiv b hσ

/-- The product of real trace Haar, expressed in coefficient kernel coordinates,
and a given measure on the finite coefficient kernel. -/
def rationalNormMultiplierSliceKernelTraceProduct (ν : Measure (pF).ker) :
    Measure ((pI).ker × (pF).ker) :=
  ((σ.realSpecialUnitaryTraceHaar σ).map (eI).symm).prod ν

set_option maxHeartbeats 850000 in
/-- On a product of a split real exponential box and a finite set, a right
coset fiber has the product of its special unitary box and finite fiber masses. -/
theorem measure_rightCosetFiber_rationalNormMultiplierSlice
    [mK : MeasurableSpace (f).rangeRestrict.ker] [bK : BorelSpace (f).rangeRestrict.ker]
    (μ : Measure (f).rangeRestrict.ker) [μ.IsMulRightInvariant]
    (ν : Measure (pF).ker) [SFinite ν] (c : ℝ≥0)
    (hμ : μ.map (E) = c • σ.rationalNormMultiplierSliceKernelTraceProduct hσ ν)
    {d e : ℕ} (bZ : Module.Basis (Fin d) ℝ (Z σ)) (bS : Module.Basis (Fin e) ℝ (S σ))
    {ε : ℝ} (hε : 0 < ε) (hZ : InjOn (pI) (σ.realCentralTraceBox bZ ε))
    {g : σ.SlicePoints}
    (hg : g.1 ∈ σ.realSliceExponentialBox
      (((bZ.prod bS).map σ.realSkewSumEquiv).reindex finSumFinEquiv) ε)
    (D : Set σ.FiniteAdelicPoints) :
    μ (rightCosetFiber (f).rangeRestrict.ker (σ.realSliceExponentialBox
      (((bZ.prod bS).map σ.realSkewSumEquiv).reindex finSumFinEquiv) ε ×ˢ D) g) =
      (c : ℝ≥0∞) * ((σ.realSpecialUnitaryTraceHaar σ)
        ((σ.isExpLieAlgebra_realSpecialUnitaryUnits σ).exponentialBox bS ε) *
        ν (rightCosetFiber (pF).ker D g.2)) := by
  obtain ⟨j, hj⟩ := σ.rightCosetFiber_realSliceExponentialBox hσ bZ bS hε hZ hg
  exact measure_rightCosetFiber_prod (mH := mK) (bH := bK)
    (mulH := @ContinuousMul.measurableMul _ _ mK bK _ _) (E) (eI)
    (fun _ => rfl) (fun _ => rfl) μ (σ.realSpecialUnitaryTraceHaar σ) ν c hμ (j := j) hj

variable (a : Bˣ) (ha : σ (a : B) = a)

local notation "τ" => AlgebraInvolution.hermitianTwist σ a ha
local notation "qI" => MonoidHom.comp (rationalTwistNormMultiplierMap σ hσ ℝ a ha)
  (Subgroup.subtype (realSlice (τ)))
local notation "qF" => rationalTwistFiniteNormMultiplierMap σ hσ a ha
local notation "f'" => ContinuousMonoidHom.toMonoidHom
  (AlgebraInvolution.rationalTwistNormMultiplierSliceMap b σ hσ a ha)
local notation "eI'" => σ.rationalTwistNormMultiplierRealKernelEquiv hσ a ha
local notation "E'" => σ.rationalTwistNormMultiplierSliceKernelProductEquiv b hσ a ha

/-- The corresponding product in the coefficient kernels for a hermitian twist. -/
def rationalTwistNormMultiplierSliceKernelTraceProduct (ν : Measure (qF).ker) :
    Measure ((qI).ker × (qF).ker) :=
  ((σ.realSpecialUnitaryTraceHaar (τ)).map (eI').symm).prod ν

set_option maxHeartbeats 850000 in
/-- The right coset fiber mass formula in the hermitian twist. -/
theorem measure_rightCosetFiber_rationalTwistNormMultiplierSlice
    [mK : MeasurableSpace (f').rangeRestrict.ker] [bK : BorelSpace (f').rangeRestrict.ker]
    (μ : Measure (f').rangeRestrict.ker) [μ.IsMulRightInvariant]
    (ν : Measure (qF).ker) [SFinite ν] (c : ℝ≥0)
    (hμ : μ.map (E') = c • σ.rationalTwistNormMultiplierSliceKernelTraceProduct hσ a ha ν)
    {d e : ℕ} (bZ : Module.Basis (Fin d) ℝ (Z (τ)))
    (bS : Module.Basis (Fin e) ℝ (S (τ)))
    {ε : ℝ} (hε : 0 < ε) (hZ : InjOn (qI) ((τ).realCentralTraceBox bZ ε))
    {g : (τ).SlicePoints}
    (hg : g.1 ∈ (τ).realSliceExponentialBox
      (((bZ.prod bS).map (τ).realSkewSumEquiv).reindex finSumFinEquiv) ε)
    (D : Set (τ).FiniteAdelicPoints) :
    μ (rightCosetFiber (f').rangeRestrict.ker ((τ).realSliceExponentialBox
      (((bZ.prod bS).map (τ).realSkewSumEquiv).reindex finSumFinEquiv) ε ×ˢ D) g) =
      (c : ℝ≥0∞) * ((σ.realSpecialUnitaryTraceHaar (τ))
        ((σ.isExpLieAlgebra_realSpecialUnitaryUnits (τ)).exponentialBox bS ε) *
        ν (rightCosetFiber (qF).ker D g.2)) := by
  obtain ⟨j, hj⟩ := σ.rightCosetFiber_realSliceExponentialBox_twist hσ a ha bZ bS hε hZ hg
  exact measure_rightCosetFiber_prod (mH := mK) (bH := bK)
    (mulH := @ContinuousMul.measurableMul _ _ mK bK _ _) (E') (eI')
    (fun _ => rfl) (fun _ => rfl) μ (σ.realSpecialUnitaryTraceHaar (τ)) ν c hμ (j := j) hj

end Langlands.Shimura.AlgebraInvolution
