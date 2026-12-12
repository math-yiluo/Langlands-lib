import Langlands.Global.SimilitudeFiniteKernelTraceProduct
import Langlands.Shimura.PEL.HarrisKottwitzTamagawa
import Mathlib.Topology.Algebra.InfiniteSum.Group

/-! # Existence of finite adelic kernel Haar products -/

noncomputable section

open Filter MeasureTheory
open Langlands.Global Langlands.Global.FiniteAlgebraAdelicCoordinates
open scoped BigOperators ENNReal NNReal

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
local notation "JSet" v:max => SetLike.coe (J v)
local notation "f" => AlgebraInvolution.finiteLocalKernelContinuousMap σ p pᵥ hker
local notation "H" c:max => AlgebraInvolution.finiteKernelOrderHaar σ p pᵥ hker Λ hfg hspan hc c

private local instance : MeasurableSpace p.ker := borel p.ker
private local instance (v : V) : MeasurableSpace (pᵥ v).ker := borel (pᵥ v).ker
private local instance (v : V) : BorelSpace (pᵥ v).ker := ⟨rfl⟩

set_option maxHeartbeats 850000 in
/-- A positive product of the local kernel order masses determines the finite Haar
product with all convergence factors and the residue equal to one. -/
theorem isTamagawaFiniteProduct_finiteKernelOrderHaar
    (hcᵥ : ∀ v : V, IsClosed ((pᵥ v).ker : Set (σ.Points (K v))))
    (hdetect : ∀ g : σ.FiniteAdelicPoints,
      (∀ v : V, pᵥ v (σ.finiteLocalMap v g) = 1) → g ∈ p.ker)
    (ν : ∀ v : V, Measure (pᵥ v).ker) [∀ v : V, (ν v).IsHaarMeasure]
    {M : ℝ≥0} (hM : 0 < M) (hprod : HasProd (fun v => (ν v (JSet v)).toNNReal) M) :
    KottwitzGlobal.IsTamagawaFiniteProduct (fun v => f v) (fun v => JSet v)
      ν (fun _ => 1) 1 (H (M : ℝ≥0∞)) := by
  classical
  let μ := H (M : ℝ≥0∞)
  have hMne : (M : ℝ≥0∞) ≠ 0 := by exact_mod_cast hM.ne'
  let : μ.IsHaarMeasure :=
    σ.isHaarMeasure_finiteKernelOrderHaar p pᵥ hker Λ hfg hspan hc M hMne ENNReal.coe_ne_top
  have hJ (v : V) := σ.isCompact_isOpen_localKernelOrder pᵥ Λ hfg hspan v (hcᵥ v)
  obtain ⟨hbaseC, hbaseO⟩ :=
    σ.isCompact_isOpen_finiteKernelOrderCylinder p pᵥ hker Λ hfg hspan hc
  have hμ : μ {x | ∀ v : V, f v x ∈ J v} = M := by
    rw [← σ.coe_finiteLocalCylinderKernelLevel p pᵥ hker fun v => J v]
    exact σ.measure_finiteKernelOrderHaar_base p pᵥ hker Λ hfg hspan hc M
  refine ⟨hJ, zero_lt_one, hbaseC, hbaseO, hμ.trans_ne hMne, ?_⟩
  intro U hU hcof C _ _
  let s := (Filter.eventually_cofinite.mp hcof).toFinset
  have hs (v : V) (hv : v ∉ s) : U v = JSet v := by
    by_contra hv'
    exact hv ((Filter.eventually_cofinite.mp hcof).mem_toFinset.mpr hv')
  have hJpos (v : V) : ν v (JSet v) ≠ 0 :=
    ((hJ v).2.measure_pos (ν v) ⟨1, (J v).one_mem⟩).ne'
  have hJfin (v : V) : ν v (JSet v) ≠ ∞ := ((hJ v).1.measure_lt_top (μ := ν v)).ne
  have hUfin (v : V) : ν v (U v) ≠ ∞ := ((hU v).1.measure_lt_top (μ := ν v)).ne
  have hprodU := hprod.congr_cofinite₀ (s := s)
    (fun v _ => ENNReal.toNNReal_ne_zero.mpr ⟨hJpos v, hJfin v⟩)
    (g := fun v => (ν v (U v)).toNNReal) (fun v hv => by rw [hs v hv])
  refine ⟨_, by simpa only [one_mul] using hprodU, ?_⟩
  obtain ⟨hpos, hfin⟩ := σ.finiteKernelOrderMass_prod_ne_zero_ne_top pᵥ Λ hfg hspan hcᵥ s ν
  have hcastJ : (↑(∏ v ∈ s, (ν v (JSet v)).toNNReal) : ℝ≥0∞) =
      ∏ v : s, ν v (JSet v) := by
    rw [← Finset.prod_coe_sort, ENNReal.ofNNReal_finsetProd]
    exact Finset.prod_congr rfl fun v _ => ENNReal.coe_toNNReal (hJfin v)
  have hcastU : (↑(∏ v ∈ s, (ν v (U v)).toNNReal) : ℝ≥0∞) =
      ∏ v : s, ν v (U v) := by
    rw [← Finset.prod_coe_sort, ENNReal.ofNNReal_finsetProd]
    exact Finset.prod_congr rfl fun v _ => ENNReal.coe_toNNReal (hUfin v)
  have hden : (∏ v ∈ s, (ν v (JSet v)).toNNReal) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun v _ => ENNReal.toNNReal_ne_zero.mpr ⟨hJpos v, hJfin v⟩
  simp only [div_one, ENNReal.coe_mul, ENNReal.coe_div hden, hcastJ, hcastU]
  apply (ENNReal.mul_left_inj hpos hfin).mp
  rw [σ.measure_finiteLocalKernelCylinder_mul_prod p pᵥ hker Λ hfg hspan
    hc hcᵥ hdetect s μ ν U (fun v => (hU v).2) hs, hμ, mul_assoc,
    ENNReal.div_mul_cancel hpos hfin]

/-- The finite adelic kernel measure normalized by the product of its local
order masses. -/
def finiteKernelTraceProductHaar (ν : ∀ v : V, Measure (pᵥ v).ker) : Measure p.ker :=
  H (↑(∏' v, (ν v (JSet v)).toNNReal) : ℝ≥0∞)

theorem isTamagawaFiniteProduct_finiteKernelTraceProductHaar
    (hcᵥ : ∀ v : V, IsClosed ((pᵥ v).ker : Set (σ.Points (K v))))
    (hdetect : ∀ g : σ.FiniteAdelicPoints,
      (∀ v : V, pᵥ v (σ.finiteLocalMap v g) = 1) → g ∈ p.ker)
    (ν : ∀ v : V, Measure (pᵥ v).ker) [∀ v : V, (ν v).IsHaarMeasure]
    {M : ℝ≥0} (hM : 0 < M) (hprod : HasProd (fun v => (ν v (JSet v)).toNNReal) M) :
    KottwitzGlobal.IsTamagawaFiniteProduct (fun v => f v) (fun v => JSet v) ν (fun _ => 1) 1
      (σ.finiteKernelTraceProductHaar p pᵥ hker Λ hfg hspan hc ν) := by
  rw [finiteKernelTraceProductHaar, hprod.tprod_eq]
  exact σ.isTamagawaFiniteProduct_finiteKernelOrderHaar p pᵥ hker Λ hfg hspan hc hcᵥ
    hdetect ν hM hprod

end Langlands.Shimura.AlgebraInvolution
