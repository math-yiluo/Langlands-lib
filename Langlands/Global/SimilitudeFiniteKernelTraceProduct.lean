import Langlands.Global.SimilitudeFiniteKernelCylinders

/-! # Normalizing finite adelic kernel Haar on order cylinders -/

noncomputable section

open MeasureTheory TopologicalSpace
open Langlands.Global Langlands.Global.FiniteAlgebraAdelicCoordinates
open scoped BigOperators ENNReal TensorProduct

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.Shimura.AlgebraInvolution

variable {B : Type} [Ring B] [Nontrivial B] [Algebra ℚ B] [Module.Finite ℚ B]
  (σ : AlgebraInvolution ℚ B)

local notation "V" => FinitePlace ℚ
local notation "K" v:max => FiniteCompletion ℚ v

private local instance (priority := high) (v : V) : Algebra ℚ (K v) :=
  IsDedekindDomain.HeightOneSpectrum.instAlgebraAdicCompletion (NumberField.RingOfIntegers ℚ) ℚ v

variable {T : Type*} [Group T] {Tᵥ : V → Type*} [∀ v, Group (Tᵥ v)]
  (p : σ.FiniteAdelicPoints →* T) (pᵥ : ∀ v : V, σ.Points (K v) →* Tᵥ v)
  (hker : ∀ (v : V) (x : p.ker), pᵥ v (σ.finiteLocalMap v x.val) = 1)
  (Λ : Subring B) (hfg : Λ.toAddSubgroup.FG) (hspan : Submodule.span ℚ (Λ : Set B) = ⊤)
  (hc : IsClosed (p.ker : Set σ.FiniteAdelicPoints))

local notation "J" v:max => Subgroup.subgroupOf
  (AlgebraInvolution.orderCongruenceSubgroup (AlgebraInvolution.baseChange σ (K v))
    (localCompletedOrder Λ v) 1) (MonoidHom.ker (pᵥ v))

local notation "C" U:max => AlgebraInvolution.finiteLocalCylinderKernelLevel σ p pᵥ hker U
local notation "J₀" => C (fun v => J v)

private local instance : MeasurableSpace p.ker := borel p.ker
private local instance : BorelSpace p.ker := ⟨rfl⟩
private local instance (v : V) : MeasurableSpace (pᵥ v).ker := borel (pᵥ v).ker
private local instance (v : V) : BorelSpace (pᵥ v).ker := ⟨rfl⟩

include hfg hspan hc in
private def finiteKernelOrderPositiveCompacts : PositiveCompacts p.ker := by
  have h :=
    σ.isCompact_isOpen_finiteKernelOrderCylinder p pᵥ hker Λ hfg hspan hc
  have hset : (J₀ : Set p.ker) =
      {x | ∀ v : V, σ.finiteLocalKernelContinuousMap p pᵥ hker v x ∈ J v} := by
    ext x
    simp only [finiteLocalCylinderKernelLevel, SetLike.mem_coe, Subgroup.mem_iInf,
      Subgroup.mem_comap, Set.mem_ofPred_eq]
    rfl
  rw [← hset] at h
  exact ⟨⟨J₀, h.1⟩, h.2.interior_eq.symm ▸ ⟨1, (J₀).one_mem⟩⟩

local notation "P" =>
  AlgebraInvolution.finiteKernelOrderPositiveCompacts σ p pᵥ hker Λ hfg hspan hc

/-- The finite adelic measure with the prescribed mass on the kernel order cylinder. -/
def finiteKernelOrderHaar (baseMass : ℝ≥0∞) : Measure p.ker :=
  baseMass • Measure.haarMeasure P

local notation "H" c:max => AlgebraInvolution.finiteKernelOrderHaar σ p pᵥ hker Λ hfg hspan hc c

/-- The normalized measure is Haar for every positive finite choice of base mass. -/
theorem isHaarMeasure_finiteKernelOrderHaar (baseMass : ℝ≥0∞)
    (hpos : baseMass ≠ 0) (hfin : baseMass ≠ ∞) : (H baseMass).IsHaarMeasure :=
  Measure.IsHaarMeasure.smul (Measure.haarMeasure P) hpos hfin

theorem measure_finiteKernelOrderHaar_base (baseMass : ℝ≥0∞) :
    (H baseMass) J₀ = baseMass := by
  change (baseMass • Measure.haarMeasure P) P = _
  rw [Measure.smul_apply, smul_eq_mul, Measure.haarMeasure_self, mul_one]

variable (hcᵥ : ∀ v : V, IsClosed ((pᵥ v).ker : Set (σ.Points (K v))))

include hfg hspan hcᵥ in
/-- The finitely many local kernel order masses have a positive finite product. -/
theorem finiteKernelOrderMass_prod_ne_zero_ne_top
    (s : Finset V) (ν : ∀ v : V, Measure (pᵥ v).ker) [∀ v : V, (ν v).IsHaarMeasure] :
    (∏ v : s, ν v (SetLike.coe (J v))) ≠ 0 ∧ (∏ v : s, ν v (SetLike.coe (J v))) ≠ ∞ := by
  have hK (v : V) := σ.isCompact_isOpen_localKernelOrder pᵥ Λ hfg hspan v (hcᵥ v)
  have hfin (v : V) : ν v (SetLike.coe (J v)) ≠ ∞ :=
    ((hK v).1.measure_lt_top (μ := ν v)).ne
  exact ⟨Finset.prod_ne_zero_iff.mpr fun v _ =>
    ((hK v).2.measure_pos (ν v) ⟨1, (J v).one_mem⟩).ne',
    ENNReal.prod_ne_top fun v _ => hfin v⟩

include hcᵥ in
set_option maxHeartbeats 850000 in
/-- With the product of the local order masses over the exceptional places as
base mass, the mass on a modified kernel cylinder is the product over those
places of the corresponding local masses. -/
theorem measure_finiteKernelOrderHaar_cylinder
    (hdetect : ∀ g : σ.FiniteAdelicPoints,
      (∀ v : V, pᵥ v (σ.finiteLocalMap v g) = 1) → g ∈ p.ker)
    (s : Finset V) (ν : ∀ v : V, Measure (pᵥ v).ker) [∀ v : V, (ν v).IsHaarMeasure]
    (U : ∀ v : V, Subgroup (pᵥ v).ker) (hU : ∀ v, IsOpen (U v : Set (pᵥ v).ker))
    (hUbase : ∀ v, v ∉ s → U v = J v) :
    (H (∏ v : s, ν v (SetLike.coe (J v)))) (C U) = ∏ v : s, ν v (U v) := by
  let baseMass := ∏ v : s, ν v (SetLike.coe (J v))
  obtain ⟨hpos, hfin⟩ :=
    σ.finiteKernelOrderMass_prod_ne_zero_ne_top pᵥ Λ hfg hspan hcᵥ s ν
  let : (H baseMass).IsHaarMeasure :=
    σ.isHaarMeasure_finiteKernelOrderHaar p pᵥ hker Λ hfg hspan hc baseMass hpos hfin
  have hcross := σ.measure_finiteLocalCylinderKernelLevel_mul_prod p pᵥ hker Λ hfg hspan
    hc hcᵥ hdetect s (H baseMass) ν U hU hUbase
  rw [σ.measure_finiteKernelOrderHaar_base p pᵥ hker Λ hfg hspan hc, mul_comm baseMass] at hcross
  exact (ENNReal.mul_left_inj hpos hfin).mp hcross

end Langlands.Shimura.AlgebraInvolution
