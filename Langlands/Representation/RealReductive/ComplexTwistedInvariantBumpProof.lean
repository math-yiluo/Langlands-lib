import Langlands.Representation.RealReductive.ComplexTwistedInvariantBumpStatement
import Langlands.Representation.RealReductive.ComplexTwistedInvariantExtensionProof
import Langlands.Analysis.CompactLinearIntegralJet
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-! # Compact conjugation averages as twisted class tests -/

noncomputable section

namespace Langlands.RealReductive

open Filter Set MeasureTheory MeasureTheory.Measure Metric
open Langlands.Analysis Langlands.Shimura Langlands.Shimura.ClozelRealPlace
open TwistedWeyl
open scoped ContDiff Matrix.Norms.L2Operator _root_.Topology

set_option autoImplicit false

variable {n : ℕ}

local notation "A" => MatrixAlgebra n
local notation "G" => ComplexGroup n
local notation "κ" => compactInvolution n
local notation "K" => AlgebraInvolution.unitary (compactInvolution n)

set_option maxHeartbeats 650000 in
variable (n) in
theorem complexTwistedInvariantBump : ComplexTwistedInvariantBumpStatement n := by
  intro U hU hReg hConj a ha
  let : CompactSpace K := isCompact_iff_compactSpace.mp compactUnitary_isCompact
  let : MeasurableSpace K := borel K
  let : BorelSpace K := ⟨rfl⟩
  let ν : Measure K := haar
  let m (k : K) : A := k.val.val
  have hm : _root_.Topology.IsEmbedding m :=
    Units.isOpenEmbedding_val.isEmbedding.comp _root_.Topology.IsEmbedding.subtypeVal
  let : SecondCountableTopology K := hm.secondCountableTopology
  obtain ⟨O, hO, he⟩ := hm.isInducing.isOpen_iff.mp hU
  have haO : m a ∈ O := by rw [← he] at ha; exact ha
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hO (m a) haO
  let β : ContDiffBump (m a) := ⟨ε / 2 / 2, ε / 2, half_pos (half_pos hε),
    half_lt_self (half_pos hε)⟩
  let V := m ⁻¹' tsupport β.toFun
  have hV : IsCompact V :=
    ((isClosed_tsupport β.toFun).preimage hm.continuous).isCompact
  have hVU : V ⊆ U := by
    rw [← he]
    apply preimage_mono
    rw [β.tsupport_eq]
    exact (closedBall_subset_ball (half_lt_self hε)).trans hball
  let j (z : K × K) : G := (z.1⁻¹ * z.2 * z.1).val
  have hj : Continuous j :=
    continuous_subtype_val.comp ((continuous_fst.inv.mul continuous_snd).mul continuous_fst)
  let C := j '' (univ ×ˢ V)
  have hC : IsCompact C := (isCompact_univ.prod hV).image hj
  have hCU : C ⊆ Subtype.val '' U := by
    rintro _ ⟨⟨x, k⟩, ⟨-, hk⟩, rfl⟩
    exact ⟨x⁻¹ * k * x, hConj x k (hVU hk), rfl⟩
  have hCK : C ⊆ (K : Set G) := fun g hg => by
    obtain ⟨k, -, rfl⟩ := hCU hg
    exact k.2
  have hCReg (g : G) (hg : g ∈ C) : ClozelRealPlace.IsRegular (g * g) := by
    obtain ⟨k, hk, rfl⟩ := hCU hg
    exact hReg k hk
  let L (x : K) : A →L[ℝ] A :=
    ContinuousLinearMap.mulLeftRight ℝ A (x⁻¹).val.val x.val.val
  have hL : Continuous L := by
    apply continuous_clm_apply.mpr
    intro X
    change Continuous (fun x : K => m x⁻¹ * X * m x)
    exact ((hm.continuous.comp continuous_inv).mul continuous_const).mul hm.continuous
  let f (X : A) : ℂ := ∫ x : K, (β.toFun (L x X) : ℂ) ∂ν
  have hf : ContDiff ℝ ∞ f :=
    contDiff_compactLinearIntegral ν hL (Complex.ofRealCLM.contDiff.comp β.contDiff)
  have hfInv (x : G) (hx : x ∈ K) (k : G) (_hk : k ∈ K) :
      f (x⁻¹ * k * x : G).val = f k.val := by
    let y : K := ⟨x, hx⟩
    change (∫ z : K, (β.toFun (L z (x⁻¹ * k * x : G).val) : ℂ) ∂ν) =
      ∫ z : K, (β.toFun (L z k.val) : ℂ) ∂ν
    rw [← integral_mul_left_eq_self (μ := ν) (fun z : K => (β.toFun (L z k.val) : ℂ)) y]
    apply integral_congr_ae
    filter_upwards with z
    congr 2
    change (z.val⁻¹ : G).val * (x⁻¹ * k * x : G).val * z.val.val =
      ((y * z).val⁻¹ : G).val * k.val * (y * z).val.val
    simp only [Subgroup.coe_mul, mul_inv_rev, Units.val_mul, y, mul_assoc]
  have hfZero (k : G) (hk : k ∈ K) (hkC : k ∉ C) : f k.val = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards with y
    let z : K := y⁻¹ * (⟨k, hk⟩ : K) * y
    have hLz : L y k.val = m z := rfl
    have hz : z ∉ V := by
      intro hz
      apply hkC
      refine ⟨(y⁻¹, z), ⟨mem_univ _, hz⟩, ?_⟩
      change (y⁻¹⁻¹ * (y⁻¹ * (⟨k, hk⟩ : K) * y) * y⁻¹).val = k
      simp [mul_assoc]
    change (β.toFun (L y k.val) : ℂ) = 0
    rw [hLz, image_eq_zero_of_notMem_tsupport hz, Complex.ofReal_zero]
  obtain ⟨b, hbK, hbInv, hbSupport, hbSmooth⟩ :=
    complexTwistedInvariantExtension n C hC hCK hCReg f hf hfInv hfZero
  refine ⟨C, hC, hCU, b, hbInv, hbSupport, hbSmooth, ?_, ?_⟩
  · intro k
    rw [hbK k k.2, show f k.val.val = _ from integral_ofReal]
    exact ⟨Complex.ofReal_im _, integral_nonneg fun x => β.nonneg⟩
  · rw [hbK a a.2, show f a.val.val = _ from integral_ofReal]
    change 0 < ∫ x : K, β.toFun (L x a.val.val) ∂ν
    have hc : Continuous (fun x : K => β.toFun (L x a.val.val)) :=
      β.continuous.comp (hL.clm_apply continuous_const)
    refine integral_pos_of_integrable_nonneg_nonzero hc
      (hc.integrable_of_hasCompactSupport (isCompact_univ.of_isClosed_subset
        isClosed_closure (subset_univ _))) (fun _ => β.nonneg) (x := (1 : K)) ?_
    change β.toFun ((1 : G)⁻¹.val * m a * (1 : G).val) ≠ 0
    simp only [inv_one, Units.val_one, one_mul, mul_one]
    rw [β.one_of_mem_closedBall (mem_closedBall_self β.rIn_pos.le)]
    exact one_ne_zero

end Langlands.RealReductive
