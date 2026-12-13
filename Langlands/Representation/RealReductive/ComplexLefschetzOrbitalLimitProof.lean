import Langlands.Representation.RealReductive.ComplexLefschetzOrbitalLimitStatement
import Langlands.Representation.RealReductive.ComplexHermitianTwistedBumpProof
import Langlands.Representation.RealReductive.ComplexLefschetzWeylWeightsProof
import Langlands.Representation.RealReductive.ComplexTwistedOrbitalContinuityProof
import Langlands.Representation.RealReductive.TwistedWeylIntegrationProof

/-! # Comparing the two twisted Weyl formulas against a localized test -/

noncomputable section

namespace Langlands.RealReductive

open Filter Set MeasureTheory MeasureTheory.Measure Langlands.Shimura
open Langlands.Shimura.ClozelRealPlace Langlands.TraceFormula
open TwistedWeyl UnitaryEulerPoincare
open scoped ComplexConjugate ContDiff Matrix.Norms.L2Operator _root_.Topology

attribute [local instance] ClozelRealPlace.complexGroup_borelSpace

set_option autoImplicit false

variable {n : ℕ}

local notation "A" => MatrixAlgebra n
local notation "G" => ComplexGroup n
local notation "κ" => compactInvolution n
local notation "K" => AlgebraInvolution.unitary (compactInvolution n)
local notation "Reg" => ClozelRealPlace.IsRegular

private theorem top_twistedConjugate_of_subgroup {P : Subgroup G}
    {σ : AlgebraInvolution ℝ A} {g h : G}
    (hc : IsTwistedConjugate P σ.inverseUnits g h) :
    IsTwistedConjugate ⊤ σ.inverseUnits g h := by
  obtain ⟨x, _, he⟩ := hc
  exact ⟨x, Subgroup.mem_top x, he⟩

set_option maxHeartbeats 2400000 in
variable (n) in
theorem complexLefschetzOrbitalLimit : ComplexLefschetzOrbitalLimitStatement n := by
  classical
  intro σ J hJ hσ μG hμG μK hμK hprob D hD χ hχ hχInv φ hφ hφc f hf hfc horb hlim a ha
  let : μG.IsHaarMeasure := hμG
  let : μK.IsHaarMeasure := hμK
  let : IsProbabilityMeasure μK := hprob
  let : CompactSpace K := isCompact_iff_compactSpace.mp compactUnitary_isCompact
  obtain ⟨B, E, hB, hE, hweights⟩ := complexLefschetzWeylWeights n σ J hJ hσ
  have hED : E = D := by
    funext k
    apply LinearMap.ext
    intro X
    exact Subtype.ext ((hE k X).trans (hD k X).symm)
  subst E
  let I (g : G) : ℂ := ∫ x, φ (twistedConj σ.inverseUnits x g) ∂μG
  have hIInv (g h : G) (hc : IsTwistedConjugate ⊤ σ.inverseUnits g h) : I g = I h := by
    obtain ⟨y, _, rfl⟩ := hc
    change (∫ x, φ (twistedConj σ.inverseUnits x g) ∂μG) =
      ∫ x, φ (twistedConj σ.inverseUnits x (twistedConj σ.inverseUnits y g)) ∂μG
    simp only [twistedConj_mul]
    exact (integral_mul_left_eq_self (fun x => φ (twistedConj σ.inverseUnits x g)) y).symm
  let P : Set K := {k | Reg (σ.twistedNorm k.val)}
  have hP : IsOpen P := (isOpen_regular n).preimage
    (continuous_subtype_val.mul ((continuous_inverseUnits σ).comp continuous_subtype_val))
  have hI (k : K) (hk : k ∈ P) : ContinuousAt (fun l : K => I l.val) k := by
    obtain ⟨V, hV, hkV, hVP⟩ := exists_compact_subset hP hk
    have hVC : IsCompact (Subtype.val '' V) := hV.image continuous_subtype_val
    have hVK : Subtype.val '' V ⊆ (K : Set G) := by
      rintro _ ⟨l, _, rfl⟩
      exact l.2
    have hVR : ∀ l ∈ Subtype.val '' V, Reg (σ.twistedNorm l) := by
      rintro _ ⟨l, hl, rfl⟩
      exact hVP hl
    have hc := (complexTwistedOrbitalContinuity n σ J hJ hσ μG hμG φ hφ hφc
      (Subtype.val '' V) hVC hVK hVR).1
    exact (hc.comp continuous_subtype_val.continuousOn (mapsTo_image _ _)
      k (interior_subset hkV)).continuousAt (mem_interior_iff_mem_nhds.mp hkV)
  by_contra hne
  let q := conj (I a.val - χ a.val)
  let d (k : K) : ℝ := (q * (I k.val - χ k.val)).re
  have hda : 0 < d a := by
    change 0 < (conj (I a.val - χ a.val) * (I a.val - χ a.val)).re
    rw [← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re, Complex.normSq_pos]
    exact sub_ne_zero.mpr hne
  let T := twistedCentralizer σ.inverseUnits a.val
  obtain ⟨hTK, hTC, hLie, U₀, hU₀, haU₀, hparam, hU₀Inv⟩ :=
    complexTwistedWeylDomain n σ J hJ hσ a ha
  have hU₀P : U₀ ⊆ P := by
    intro k hk
    obtain ⟨t, hrt, hct⟩ := hparam k hk
    exact (isRegular_twistedNorm_of_isTwistedConjugate hct).mpr hrt
  have hd : ContinuousOn d U₀ := by
    intro k hk
    exact (Complex.continuous_re.continuousAt.comp
      (continuousAt_const.mul ((hI k (hU₀P hk)).sub
        (hχ.comp continuous_subtype_val).continuousAt))).continuousWithinAt
  let U := U₀ ∩ d ⁻¹' Ioi 0
  have hU : IsOpen U := hd.isOpen_inter_preimage hU₀ isOpen_Ioi
  have haU : a ∈ U := ⟨haU₀, hda⟩
  have hUP : U ⊆ P := fun _ hk => hU₀P hk.1
  have hUInv (k l : K) (hc : IsTwistedConjugate K σ.inverseUnits k.val l.val)
      (hk : k ∈ U) : l ∈ U := by
    refine ⟨hU₀Inv k l hc hk.1, ?_⟩
    have he : d k = d l := by
      dsimp only [d]
      rw [hIInv _ _ (top_twistedConjugate_of_subgroup hc), hχInv _ _ hc]
    change 0 < d l
    rw [← he]
    exact hk.2
  obtain ⟨C, _, hCU, b, hbInv, hbS, hbSmooth, hbNonneg, hbPos⟩ :=
    complexHermitianTwistedBump n σ J hJ hσ U hU hUP hUInv a haU
  have hb : Continuous b := continuous_iff_continuousAt.mpr fun g => by
    obtain ⟨F, hF, he⟩ := hbSmooth g
    exact (hF.continuousAt.comp Units.continuous_val.continuousAt).congr_of_eventuallyEq he
  have hbK : tsupport (fun k : K => b k.val) ⊆ U := by
    intro k hk
    have hkG : k.val ∈ tsupport b := tsupport_comp_subset_preimage b continuous_subtype_val hk
    obtain ⟨l, hl, hc⟩ := mem_iUnion₂.mp (hbS hkG)
    obtain ⟨l', hlU, rfl⟩ := hCU hl
    exact hUInv l' k (twistedConjugacyInK n σ J hJ hσ _ _ l'.2 k.2 hc) hlU
  have hbG : tsupport b ⊆ {g | ∃ t : T, Reg (σ.twistedNorm (t.val * a.val)) ∧
      IsTwistedConjugate ⊤ σ.inverseUnits (t.val * a.val) g} := by
    intro g hg
    obtain ⟨l, hl, hc⟩ := mem_iUnion₂.mp (hbS hg)
    obtain ⟨l', hlU, rfl⟩ := hCU hl
    obtain ⟨t, ht, hct⟩ := hparam l' hlU.1
    exact ⟨t, ht, isTwistedConjugate_top_trans (top_twistedConjugate_of_subgroup hct) hc⟩
  let Δ (k : K) : ℂ := Complex.ofReal (D k).det
  have hΔ : Continuous Δ :=
    Complex.continuous_ofReal.comp (continuous_complexLefschetzSplitDet σ D hD)
  let test (g : G) : ℂ := if hk : g ∈ K then Δ ⟨g, hk⟩ * I g * b g else 0
  have htest (k : K) : test k.val = Δ k * I k.val * b k.val := dite_eq_left k.2
  have htestS : tsupport (fun k : K => test k.val) ⊆ tsupport (fun k : K => b k.val) := by
    rw [funext htest]
    exact tsupport_mul_subset_right
  have htestC : Continuous (fun k : K => test k.val) := by
    rw [funext htest]
    refine continuous_iff_continuousAt.mpr fun k => ?_
    by_cases hk : k ∈ P
    · exact (hΔ.continuousAt.mul (hI k hk)).mul (hb.comp continuous_subtype_val).continuousAt
    · have hnot : k ∉ tsupport (fun l : K => b l.val) := fun hs => hk (hUP (hbK hs))
      apply continuousAt_const (y := (0 : ℂ)) |>.congr_of_eventuallyEq
      filter_upwards [isClosed_tsupport (fun l : K => b l.val) |>.isOpen_compl.mem_nhds hnot]
        with l hl
      simp only [Set.mem_compl_iff] at hl
      rw [image_eq_zero_of_notMem_tsupport hl, mul_zero]
  have htestInv (k l : K) (hc : IsTwistedConjugate K σ.inverseUnits k.val l.val) :
      test k.val = test l.val := by
    rw [htest k, htest l, hIInv _ _ (top_twistedConjugate_of_subgroup hc),
      hbInv _ _ (top_twistedConjugate_of_subgroup hc)]
    dsimp only [Δ]
    rw [complexLefschetzSplitDet_eq_of_twistedConjugate σ J hJ hσ D hD k l hc]
  let : CompactSpace T := isCompact_iff_compactSpace.mp hTC
  let dt : Measure T := haarMeasure ⊤
  have hdt : dt.IsHaarMeasure := isHaarMeasure_haarMeasure _
  have hdt1 : dt univ = 1 := by
    have he := haarMeasure_self (K₀ := (⊤ : TopologicalSpace.PositiveCompacts T))
    rwa [TopologicalSpace.PositiveCompacts.coe_top] at he
  let p (t : T) : K := ⟨t.val * a.val, (K).mul_mem (hTK t.2) a.2⟩
  let B' (t : T) := B (p t)
  have hB' (t : T) (X : compactLie n) : (B' t X : A) =
      (X : A) + σ.twistLinear (t.val * a.val) X := hB (p t) X
  have hcard (t : T) :
      Nat.card {s : T // IsTwistedConjugate ⊤ σ.inverseUnits
        (s.val * a.val) (t.val * a.val)} =
      Nat.card {s : T // IsTwistedConjugate K σ.inverseUnits
        (s.val * a.val) (t.val * a.val)} := by
    exact Nat.card_congr (Equiv.subtypeEquiv (Equiv.refl T) fun s => ⟨
      twistedConjugacyInK n σ J hJ hσ _ _ (p s).2 (p t).2,
      top_twistedConjugate_of_subgroup⟩)
  have hOrbK (t : T) :
      (∫ y : K, test (twistedConj σ.inverseUnits y.val (p t).val) ∂μK) = test (p t).val := by
    have hy (y : K) : twistedConj σ.inverseUnits y.val (p t).val ∈ K := by
      obtain ⟨j, hj, hjStar, hjj⟩ := exists_hermitian_twist_unit σ J hJ hσ
      have hjK : j ∈ K := (mem_compactUnitary_iff_star j).mpr
        (hjStar.trans (eq_inv_of_mul_eq_one_left hjj))
      have ht : σ.inverseUnits y.val ∈ K := by
        rw [inverseUnits_eq_twist_star σ hσ hj, ← compactInverseUnits_apply,
          compactInverseUnits_eq_self_of_mem_compact y.2]
        exact (K).mul_mem ((K).mul_mem hjK y.2) hjK
      exact (K).mul_mem ((K).mul_mem ((K).inv_mem y.2) (p t).2) ht
    calc
      _ = ∫ _ : K, test (p t).val ∂μK := integral_congr_ae (ae_of_all _ fun y =>
        (htestInv (p t) ⟨_, hy y⟩ ⟨y.val, y.2, rfl⟩).symm)
      _ = _ := by simp
  have hOrbG (i : ℕ) (t : T) :
      (∫ x, f i (twistedConj σ.inverseUnits x (p t).val) *
        b (twistedConj σ.inverseUnits x (p t).val) ∂μG) =
      (∫ x, f i (twistedConj σ.inverseUnits x (p t).val) ∂μG) * b (p t).val := by
    rw [← integral_mul_const]
    exact integral_congr_ae (ae_of_all _ fun x =>
      congrArg (fun w : ℂ => f i (twistedConj σ.inverseUnits x (p t).val) * w)
        (hbInv (p t).val (twistedConj σ.inverseUnits x (p t).val)
          ⟨x, Subgroup.mem_top x, rfl⟩).symm)
  obtain ⟨hWG, hWK⟩ := twistedWeylIntegration n σ J hJ hσ a.val a.2 ha dt hdt
  have hInt (i : ℕ) : (∫ g, f i g * b g ∂μG) = ∫ k : K, test k.val ∂μK := by
    have hG := hWG μG hμG (fun g => f i g * b g) ((hf i).mul hb)
      (HasCompactSupport.mul_right (f' := b) (hfc i))
      (tsupport_mul_subset_right.trans hbG)
    have hK := hWK μK hμK B' hB' test htestC
      (fun k hk => hparam k (hbK (htestS hk)).1)
    rw [hdt1, ENNReal.toReal_one, Complex.ofReal_one, one_mul] at hG hK
    rw [hG, hK]
    apply integral_congr_ae
    filter_upwards with t
    change (_ : ℂ) * (∫ x, f i (twistedConj σ.inverseUnits x (p t).val) *
        b (twistedConj σ.inverseUnits x (p t).val) ∂μG) =
      (_ : ℂ) * (∫ y : K, test (twistedConj σ.inverseUnits y.val (p t).val) ∂μK)
    rw [hOrbG, hOrbK, htest, hcard]
    by_cases ht : Reg (σ.twistedNorm (p t).val)
    · have hdeg := congrArg (fun V : Submodule ℝ A => Module.finrank ℝ V) (hLie t ht)
      have hfactor := (hweights (p t) ht).2.2
      change |(LinearMap.id + σ.twistLinear (t.val * a.val)).charpoly.coeff
          (Module.finrank ℝ (twistedCentralizerLie σ (p t).val))| =
        |(B' t).charpoly.coeff (Module.finrank ℝ (twistedCentralizerLie σ (p t).val))| *
          (D (p t)).det at hfactor
      rw [hdeg] at hfactor
      rw [hfactor, horb i (p t) ht]
      simp only [I, Δ, Complex.ofReal_div, Complex.ofReal_mul]
      ring
    · have hzero : b (p t).val = 0 := by
        by_contra hn
        exact ht (hUP (hbK (subset_tsupport (fun k : K => b k.val) hn)))
      simp only [hzero, mul_zero]
  have hEq : (∫ k : K, test k.val ∂μK) =
      ∫ k : K, Δ k * χ k.val * b k.val ∂μK := by
    apply tendsto_nhds_unique _ (hlim b hbSmooth)
    simp_rw [hInt]
    exact tendsto_const_nhds
  let z (k : K) : ℂ := q * (test k.val - Δ k * χ k.val * b k.val)
  have hcχ : Continuous (fun k : K => Δ k * χ k.val * b k.val) :=
    (hΔ.mul (hχ.comp continuous_subtype_val)).mul (hb.comp continuous_subtype_val)
  have hz : Continuous z := continuous_const.mul (htestC.sub hcχ)
  have hzi : Integrable z μK := hz.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace z)
  have hzZero : (∫ k, (z k).re ∂μK) = 0 := by
    change (∫ k, RCLike.re (z k) ∂μK) = 0
    rw [integral_re hzi]
    change (∫ k, q * (test k.val - Δ k * χ k.val * b k.val) ∂μK).re = 0
    rw [integral_const_mul, integral_sub
      (htestC.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (hcχ.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)),
      hEq, sub_self, mul_zero, Complex.zero_re]
  have hzCalc (k : K) : (z k).re = (D k).det * (b k.val).re * d k := by
    dsimp only [z, d, Δ]
    rw [htest]
    have he : q * (Complex.ofReal (D k).det * I k.val * b k.val -
        Complex.ofReal (D k).det * χ k.val * b k.val) =
        Complex.ofReal (D k).det * b k.val * (q * (I k.val - χ k.val)) := by ring
    rw [he, Complex.mul_re, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, (hbNonneg k).1]
    ring
  have hNonneg (k : K) : 0 ≤ (z k).re := by
    rw [hzCalc]
    by_cases hk : k ∈ U
    · exact mul_nonneg (mul_nonneg (hweights k (hUP hk)).1.le (hbNonneg k).2) hk.2.le
    · have hnot : k ∉ tsupport (fun l : K => b l.val) := fun hs => hk (hbK hs)
      have he := image_eq_zero_of_notMem_tsupport hnot
      change b k.val = 0 at he
      rw [he, Complex.zero_re, mul_zero, zero_mul]
  have hPos : 0 < (z a).re := by
    rw [hzCalc]
    exact mul_pos (mul_pos (hweights a ha).1 hbPos) hda
  have hposInt := integral_pos_of_integrable_nonneg_nonzero
    (Complex.continuous_re.comp hz) (Complex.reCLM.integrable_comp hzi) hNonneg hPos.ne'
  exact hposInt.ne' hzZero

end Langlands.RealReductive
