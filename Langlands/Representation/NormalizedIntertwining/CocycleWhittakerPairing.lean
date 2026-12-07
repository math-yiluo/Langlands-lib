import Langlands.Analysis.Local.CompactOpenCoverUnimodularityProof
import Langlands.Group.GL.UpperUnipotentCompactContainmentProof
import Langlands.Group.GL.LeviCentralQuotientMeasure
import Langlands.Representation.Twist.ContinuousSmoothProof
import Langlands.Representation.Shahidi.PairingMeasure
import Langlands.Representation.Whittaker.LocalFieldMultiplicityOneProof
import Langlands.Representation.GodementJacquet.SupercuspidalCoefficientTests
import Langlands.Representation.Unitary.HermitianDual
import Langlands.Representation.MatrixCoefficient.LawsProof
import Langlands.Representation.Derivative.TopLocalizationData
import Langlands.Representation.Hecke.ActionIntegrand
import Langlands.Representation.GodementJacquet.LocalTateLattice
import Langlands.Representation.NormalizedIntertwining.SupercuspidalWhittakerPairingNormalization
import Langlands.Representation.Unitary.AdmissibleFormUniqueness
import Langlands.Representation.Unitary.PositiveFormTensor

/-! # The matrix-coefficient integral of a supercuspidal Whittaker pairing -/

noncomputable section

namespace Langlands.Shahidi

open GeneralLinear HarmonicAnalysis MeasureTheory Whittaker _root_.Topology

universe uF uV

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p} (T : F.TopologicalData) {n : ℕ}
  {V : Type uV} [AddCommGroup V] [Module ℂ V]
  (π : Representation ℂ (GeneralLinear (n + 1) F.Carrier) V)
  (b : InvariantPositiveForm π)
  (ψ : letI := T.topology; UnitaryAdditiveCharacter F.Carrier)

set_option maxHeartbeats 700000 in
/-- The Whittaker pairing kernel of a unitary supercuspidal representation
is continuous and compactly supported on the upper unipotent group. -/
theorem whittakerPairingIntegrand_continuous_compactSupport
    (hπ : letI := T.topology; IsSmooth π)
    (hcusp : letI := T.topology; IsSupercuspidal π) (v w : V) :
    letI := T.topology
    Continuous (whittakerPairingIntegrand ψ n π b v w) ∧
      HasCompactSupport (whittakerPairingIntegrand ψ n π b v w) := by
  let := T.topology
  let := T.valuativeRel
  let := T.localField
  let := T.generalLinearTopologicalGroup (n + 1)
  let : IsTopologicalRing F.Carrier := inferInstance
  let := T.fieldT2
  let U := upperUnipotent (n + 1) F.Carrier
  let D := (T.determinantNorm (n + 1)).ker
  let e (u : U) : D := ⟨u.val, Derivative.TopLocalization.determinantNorm_upper T u⟩
  have he : IsClosedEmbedding e :=
    IsClosedEmbedding.of_comp (g := (Subtype.val : D → GeneralLinear (n + 1) F.Carrier))
      IsEmbedding.subtypeVal (UpperUnipotent.isClosed (n := n + 1) (R := F.Carrier)).isClosedEmbedding_subtypeVal
  let ℓ := b.rightFunctional v
  have hD : HasCompactSupport (fun x : D => ℓ (π x.val w)) :=
    GodementJacquet.hasCompactSupport_determinantUnit_coefficient T (Nat.succ_pos n)
      π hcusp w ℓ (b.rightFunctional_mem_smoothVectors hπ v)
  have hs := hD.comp_isClosedEmbedding he
  have hcontG : Continuous (fun g : GeneralLinear (n + 1) F.Carrier => ℓ (π g w)) :=
    (matrixCoefficient_isLocallyConstant π ℓ w (hπ w)).continuous
  have hcont := hcontG.comp (continuous_subtype_val : Continuous ((↑) : U → _))
  have hchar : Continuous (fun u : U => (standardCharacter ψ n u : ℂ)) :=
    Units.continuous_val.comp (standardCharacterContinuous ψ n).continuous
  have heq : whittakerPairingIntegrand ψ n π b v w =
      fun u => starRingEnd ℂ (ℓ (π u.val w)) * (standardCharacter ψ n u : ℂ) := by
    funext u
    change b.inner (π u.val w) v * (standardCharacter ψ n u : ℂ) =
      starRingEnd ℂ (b.inner v (π u.val w)) * (standardCharacter ψ n u : ℂ)
    exact congrArg (fun y => y * (standardCharacter ψ n u : ℂ)) (b.conj_inner_symm _ _).symm
  have hstar : HasCompactSupport (fun u : U => starRingEnd ℂ (ℓ (π u.val w))) :=
    hs.comp_left (g := starRingEnd ℂ) (map_zero (starRingEnd ℂ))
  rw [heq]
  exact ⟨hcont.star.mul hchar, hstar.mul_right⟩

/-- Integrating the pairing kernel in its linear variable gives a standard
Whittaker functional. -/
theorem exists_whittakerPairingFunctional
    (hπ : letI := T.topology; IsSmooth π)
    (hcusp : letI := T.topology; IsSupercuspidal π) (w : V) :
    letI := T.topology
    ∀ [MeasurableSpace (upperUnipotent (n + 1) F.Carrier)]
      [BorelSpace (upperUnipotent (n + 1) F.Carrier)]
      (μ : Measure (upperUnipotent (n + 1) F.Carrier)) [μ.IsHaarMeasure],
      ∃ L : glFunctionals ψ n π, ∀ v, L.val v = ∫ u, whittakerPairingIntegrand ψ n π b v w u ∂μ := by
  let := T.topology
  let := T.generalLinearTopologicalGroup (n + 1)
  intro _ _ μ _
  let U := upperUnipotent (n + 1) F.Carrier
  let χ := standardCharacter ψ n
  let f (v : V) := whittakerPairingIntegrand ψ n π b v w
  have hi (v : V) : Integrable (f v) μ :=
    let h := whittakerPairingIntegrand_continuous_compactSupport T π b ψ hπ hcusp v w
    h.1.integrable_of_hasCompactSupport h.2
  let L : Module.Dual ℂ V :=
    { toFun := fun v => ∫ u, f v u ∂μ
      map_add' := fun v v' => by
        change (∫ u, f (v + v') u ∂μ) = (∫ u, f v u ∂μ) + ∫ u, f v' u ∂μ
        rw [← integral_add (hi v) (hi v')]
        exact integral_congr_ae (Filter.Eventually.of_forall
          (whittakerPairingIntegrand_add_left ψ n π b v v' w))
      map_smul' := fun a v => by
        change (∫ u, f (a • v) u ∂μ) = a * ∫ u, f v u ∂μ
        rw [← integral_const_mul]
        exact integral_congr_ae (Filter.Eventually.of_forall
          (whittakerPairingIntegrand_smul_left ψ n π b a v w)) }
  refine ⟨⟨L, ?_⟩, fun _ => rfl⟩
  intro u v
  change (∫ x, f (π u.val v) x ∂μ) = (χ u : ℂ) * ∫ x, f v x ∂μ
  rw [← integral_const_mul, ← integral_mul_left_eq_self (μ := μ)
    (fun x => (χ u : ℂ) * f v x) u⁻¹]
  apply integral_congr_ae
  filter_upwards with x
  have hπ₁ : π ((u⁻¹ * x : U).val) w = π u.val⁻¹ (π x.val w) :=
    congrArg (fun A : Module.End ℂ V => A w) (map_mul π u.val⁻¹ x.val)
  have hπ₂ : π u.val⁻¹ (π u.val v) = v := by
    rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]
  have hb : b.inner (π x.val w) (π u.val v) = b.inner (π ((u⁻¹ * x : U).val) w) v :=
    (b.invariant u.val⁻¹ _ _).symm.trans (congrArg₂ b.inner hπ₁.symm hπ₂)
  have hχ : (χ u : ℂ) * (χ (u⁻¹ * x) : ℂ) = (χ x : ℂ) := by
    rw [← Units.val_mul, ← map_mul, mul_inv_cancel_left]
  change b.inner (π x.val w) (π u.val v) * (χ x : ℂ) =
    (χ u : ℂ) * (b.inner (π ((u⁻¹ * x : U).val) w) v * (χ (u⁻¹ * x) : ℂ))
  rw [hb, ← hχ]
  ring

set_option maxHeartbeats 850000 in
private theorem compactInnerIntegral_re_pos {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] {ρ : Representation ℂ G V}
    (hρ : IsSmooth ρ) (b : InvariantPositiveForm ρ) (μ : Measure G) [μ.IsHaarMeasure]
    (C : OpenSubgroup G) (hC : IsCompact (C : Set G)) (v : V)
    (L : Module.Dual ℂ V) (hLv : L v ≠ 0) (hL : ∀ g ∈ C, L (ρ g v) = L v) :
    0 < (∫ g in (C : Set G), b.inner (ρ g v) v ∂μ).re := by
  let e := GodementJacquet.LocalTate.indicatorSB ⟨C.isClosed, C.isOpen⟩ hC
  let f := Hecke.actionIntegrand ρ hρ e v
  let w := AlgebraicIntegral.integral μ f
  have hf := Hecke.actionIntegrand_finMeasSupp μ ρ hρ e v
  have heval (A : Module.Dual ℂ V) : A w = ∫ g in (C : Set G), A (ρ g v) ∂μ := by
    change A (AlgebraicIntegral.integral μ f) = _
    rw [← AlgebraicIntegral.integral_linearMap f hf A,
      AlgebraicIntegral.integral_eq_bochner _ (hf.map A.map_zero),
      ← integral_indicator C.isOpen.measurableSet]
    apply integral_congr_ae
    filter_upwards with g
    change A (((C : Set G).indicator (fun _ => (1 : ℂ)) g) • ρ g v) =
      (C : Set G).indicator (fun x => A (ρ x v)) g
    by_cases hg : g ∈ C
    · simp [Set.indicator_of_mem hg]
    · simp [Set.indicator_of_notMem hg]
  have hμC : 0 < μ.real (C : Set G) :=
    ENNReal.toReal_pos (C.isOpen.measure_ne_zero _ ⟨1, C.one_mem⟩) hC.measure_ne_top
  have hLw : L w = (μ.real (C : Set G) : ℂ) * L v := by
    refine (heval L).trans ?_
    rw [setIntegral_congr_fun C.isOpen.measurableSet hL, setIntegral_const, Complex.real_smul]
  have hw : w ≠ 0 := by
    intro hw
    rw [hw, map_zero] at hLw
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hμC.ne') hLv hLw.symm
  have hfixed (k : G) (hk : k ∈ C) : ρ k w = w := by
    have hpre : (fun x : G => k * x) ⁻¹' (C : Set G) = (C : Set G) :=
      Set.ext fun x => C.toSubgroup.mul_mem_cancel_left hk
    have hmp := (measurePreserving_mul_left μ k).restrict_preimage C.isOpen.measurableSet
    rw [hpre] at hmp
    apply sub_eq_zero.mp
    apply (Module.forall_dual_apply_eq_zero_iff ℂ _).mp
    intro A
    rw [map_sub, sub_eq_zero]
    calc
      A (ρ k w) = ∫ g in (C : Set G), A (ρ (k * g) v) ∂μ := by
        simpa only [LinearMap.comp_apply, map_mul, Module.End.mul_apply] using heval (A.comp (ρ k))
      _ = ∫ g in (C : Set G), A (ρ g v) ∂μ :=
        hmp.integral_comp (Homeomorph.mulLeft k).measurableEmbedding (fun g => A (ρ g v))
      _ = A w := (heval A).symm
  have hww : b.inner w w = (μ.real (C : Set G) : ℂ) * b.inner w v := by
    refine (heval (b.rightFunctional w)).trans ?_
    have hh (g : G) (hg : g ∈ C) : b.inner w (ρ g v) = b.inner w v := by
      simpa only [hfixed g hg] using b.invariant g w v
    change (∫ g in (C : Set G), b.inner w (ρ g v) ∂μ) = _
    rw [setIntegral_congr_fun C.isOpen.measurableSet hh, setIntegral_const, Complex.real_smul]
  have hreal := congrArg Complex.re hww
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hreal
  have hpos : 0 < (b.inner w v).re := by
    by_contra hn
    have hnonpos := mul_nonpos_of_nonneg_of_nonpos hμC.le (le_of_not_gt hn)
    exact (not_lt_of_ge (hreal.trans_le hnonpos)) (b.inner_self_re_pos hw)
  have hpair : b.inner w v = ∫ g in (C : Set G), b.inner (ρ g v) v ∂μ := by
    calc
      b.inner w v = starRingEnd ℂ (b.inner v w) := (b.conj_inner_symm w v).symm
      _ = starRingEnd ℂ (∫ g in (C : Set G), b.inner v (ρ g v) ∂μ) :=
        congrArg (starRingEnd ℂ) (heval (b.rightFunctional v))
      _ = ∫ g in (C : Set G), b.inner (ρ g v) v ∂μ := by
        rw [← integral_conj]
        exact integral_congr_ae (Filter.Eventually.of_forall fun g => b.conj_inner_symm (ρ g v) v)
  simpa only [← hpair] using hpos

private theorem star_standardCharacter_eq_inverse (ψ : letI := T.topology;
    UnitaryAdditiveCharacter F.Carrier) (u : upperUnipotent (n + 1) F.Carrier) :
    letI := T.topology
    starRingEnd ℂ (standardCharacter ψ n u : ℂ) = (inverseStandardCharacter ψ n u : ℂ) := by
  let := T.topology
  let c := standardCharacter ψ n u
  apply mul_right_cancel₀ c.ne_zero
  change starRingEnd ℂ (c : ℂ) * (c : ℂ) = (↑c⁻¹ : ℂ) * (c : ℂ)
  rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, norm_standardCharacter,
    one_pow, Complex.ofReal_one, ← Units.val_mul, inv_mul_cancel, Units.val_one]

set_option maxHeartbeats 850000 in
private theorem whittakerPairingIntegral_re_pos
    (hπ : letI := T.topology; IsSmooth π)
    (hcusp : letI := T.topology; IsSupercuspidal π)
    (L : letI := T.topology; glFunctionals ψ n π) (v : V) (hLv : L.val v ≠ 0) :
    letI := T.topology
    ∀ [MeasurableSpace (upperUnipotent (n + 1) F.Carrier)]
      [BorelSpace (upperUnipotent (n + 1) F.Carrier)]
      (μ : Measure (upperUnipotent (n + 1) F.Carrier)) [μ.IsHaarMeasure],
      0 < (∫ g, whittakerPairingIntegrand ψ n π b v v g ∂μ).re := by
  let := T.topology
  let := T.valuativeRel
  let := T.localField
  let := T.generalLinearTopologicalGroup (n + 1)
  let := T.upperUnipotentNonarchimedean (n + 1)
  intro _ _ μ _
  let U := upperUnipotent (n + 1) F.Carrier
  let χ := inverseStandardCharacter ψ n
  let ρ := twist χ (π.comp U.subtype)
  have hr : IsSmooth ρ :=
    (isSmooth_twist_iff_of_continuous χ (π.comp U.subtype)
      (inverseStandardCharacterContinuous ψ n).continuous).mpr
      (isSmooth_comp U.subtype continuous_subtype_val hπ)
  have hχ (g : U) : starRingEnd ℂ (χ g : ℂ) = (standardCharacter ψ n g : ℂ) := by
    rw [← star_standardCharacter_eq_inverse T]
    exact starRingEnd_self_apply _
  have hχmul (g : U) : starRingEnd ℂ (χ g : ℂ) * (χ g : ℂ) = 1 := by
    rw [hχ]
    change (standardCharacter ψ n g : ℂ) * (↑(standardCharacter ψ n g)⁻¹ : ℂ) = 1
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  let b' : InvariantPositiveForm ρ :=
    { toInnerProductCore := b.toInnerProductCore
      invariant := fun g a a' => by
        change b.inner ((χ g : ℂ) • π g.val a) ((χ g : ℂ) • π g.val a') = b.inner a a'
        rw [b.smul_left, show b.inner (π g.val a) ((χ g : ℂ) • π g.val a') =
          (χ g : ℂ) * b.inner (π g.val a) (π g.val a') from
            (b.rightFunctional (π g.val a)).map_smul (χ g : ℂ) (π g.val a'),
          ← mul_assoc, hχmul, one_mul, b.invariant] }
  have hL (g : U) : L.val (ρ g v) = L.val v := by
    change L.val ((χ g : ℂ) • π g.val v) = L.val v
    rw [map_smul, smul_eq_mul, L.property g v, ← mul_assoc]
    change (↑(standardCharacter ψ n g)⁻¹ : ℂ) * (standardCharacter ψ n g : ℂ) * L.val v = _
    rw [← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
  let f := whittakerPairingIntegrand ψ n π b v v
  have hf : HasCompactSupport f :=
    (whittakerPairingIntegrand_continuous_compactSupport T π b ψ hπ hcusp v v).2
  obtain ⟨C, hC, hsub⟩ := upperUnipotentCompactContainment p inferInstance F T (n + 1) _ hf
  have hfC : (C : Set U).indicator f = f := by
    funext g
    by_cases hg : g ∈ C
    · exact Set.indicator_of_mem hg _
    · rw [Set.indicator_of_notMem hg]
      symm
      by_contra hne
      exact hg (hsub (subset_tsupport f hne))
  have hpair (g : U) : b'.inner (ρ g v) v = f g := by
    change b.inner ((χ g : ℂ) • π g.val v) v = b.inner (π g.val v) v * (standardCharacter ψ n g : ℂ)
    rw [b.smul_left, hχ, mul_comm]
  have hpos := compactInnerIntegral_re_pos hr b' μ C hC v L.val hLv (fun g _ => hL g)
  rw [setIntegral_congr_fun C.isOpen.measurableSet (fun g _ => hpair g),
    ← integral_indicator C.isOpen.measurableSet, hfC] at hpos
  exact hpos

set_option maxHeartbeats 1500000 in
/-- The Whittaker pairing of a unitary supercuspidal representation can be
normalized for a given nonzero Whittaker functional and regular Haar measure
by scaling the invariant positive form. -/
theorem exists_normalized_supercuspidalWhittakerPairing
    (hπ : letI := T.topology; IsSmooth π)
    (hcusp : letI := T.topology; IsSupercuspidal π)
    (hirr : π.IsIrreducible)
    (ℓ : letI := T.topology; glFunctionals ψ n π) (hℓ : ℓ.val ≠ 0) :
    letI := T.topology
    ∀ [MeasurableSpace (upperUnipotent (n + 1) F.Carrier)]
      [BorelSpace (upperUnipotent (n + 1) F.Carrier)]
      (μ : Measure (upperUnipotent (n + 1) F.Carrier)) [μ.IsHaarMeasure],
      ∃ (a : ℝ) (ha : 0 < a), IsWhittakerPairingNormalized ψ n π (b.rescale a ha) ℓ μ := by
  let := T.topology
  let := T.valuativeRel
  let := T.localField
  let := T.generalLinearTopologicalGroup (n + 1)
  let := T.upperUnipotentLocallyCompactSpace (n + 1)
  let := T.generalLinearSecondCountableTopology (n + 1)
  let := T.upperUnipotentT2Space (n + 1)
  intro _ _ μ _
  let U := upperUnipotent (n + 1) F.Carrier
  let : SecondCountableTopology U := IsEmbedding.subtypeVal.secondCountableTopology
  let : μ.Regular := inferInstance
  have hcover (u : U) : ∃ C : OpenSubgroup U, IsCompact (C : Set U) ∧ u ∈ C := by
    obtain ⟨C, hC, hu⟩ :=
      upperUnipotentCompactContainment p inferInstance F T (n + 1) {u} isCompact_singleton
    exact ⟨C, hC, hu (Set.mem_singleton u)⟩
  let : μ.IsMulRightInvariant := (Haar.compactOpenCoverUnimodularity hcover).1 μ
  let : μ.IsInvInvariant := isInvInvariant_of_isMulRightInvariant μ
  let I (v w : V) := ∫ u, whittakerPairingIntegrand ψ n π b v w u ∂μ
  have hsymm (v w : V) : starRingEnd ℂ (I v w) = I w v := by
    change starRingEnd ℂ (∫ u, whittakerPairingIntegrand ψ n π b v w u ∂μ) =
      ∫ u, whittakerPairingIntegrand ψ n π b w v u ∂μ
    rw [← integral_conj, ← integral_inv_eq_self (whittakerPairingIntegrand ψ n π b w v) μ]
    apply integral_congr_ae
    filter_upwards with u
    have hact : π u.val (π u.val⁻¹ v) = v := by
      rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]
    have hb := b.invariant u.val (π u.val⁻¹ v) w
    rw [hact] at hb
    have hchar : (inverseStandardCharacter ψ n u : ℂ) = (standardCharacter ψ n u⁻¹ : ℂ) :=
      congrArg Units.val ((standardCharacter ψ n).map_inv u).symm
    change starRingEnd ℂ (b.inner (π u.val w) v * (standardCharacter ψ n u : ℂ)) =
      b.inner (π u.val⁻¹ v) w * (standardCharacter ψ n u⁻¹ : ℂ)
    rw [map_mul, b.conj_inner_symm, hb, star_standardCharacter_eq_inverse T, hchar]
  obtain ⟨v₀, hv₀⟩ : ∃ v, ℓ.val v = 1 := by
    obtain ⟨v, hv⟩ := DFunLike.ne_iff.mp hℓ
    refine ⟨(ℓ.val v)⁻¹ • v, ?_⟩
    rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hv]
  have hfact (v w : V) : I v w = I v₀ w * ℓ.val v := by
    obtain ⟨L, hL⟩ := exists_whittakerPairingFunctional T π b ψ hπ hcusp w μ
    obtain ⟨c, hc, _⟩ :=
      localFieldMultiplicityOne F.Carrier n V ψ π hcusp.1 hirr ℓ L hℓ
    have h (x : V) : I x w = c * ℓ.val x :=
      (hL x).symm.trans (congrArg (fun A : glFunctionals ψ n π => A.val x) hc)
    rw [h v, h v₀, hv₀, mul_one]
  let d := (I v₀ v₀).re
  have hpos : 0 < d :=
    whittakerPairingIntegral_re_pos T π b ψ hπ hcusp ℓ v₀
      (by rw [hv₀]; exact one_ne_zero) μ
  have hdiag : I v₀ v₀ = (d : ℂ) := by
    have hi := congrArg Complex.im (hsymm v₀ v₀)
    rw [Complex.conj_im] at hi
    exact Complex.ext rfl (by rw [Complex.ofReal_im]; linarith)
  have hval (v w : V) : I v w = (d : ℂ) * (ℓ.val v * starRingEnd ℂ (ℓ.val w)) := by
    rw [hfact v w, ← hsymm w v₀, hfact w v₀, hdiag, map_mul, Complex.conj_ofReal,
      mul_right_comm, mul_assoc]
  refine ⟨d⁻¹, inv_pos.mpr hpos, fun v w => ⟨?_, ?_⟩⟩
  · have h := whittakerPairingIntegrand_continuous_compactSupport T π
      (b.rescale d⁻¹ (inv_pos.mpr hpos)) ψ hπ hcusp v w
    exact h.1.integrable_of_hasCompactSupport h.2
  · have hkernel (u : U) :
        whittakerPairingIntegrand ψ n π (b.rescale d⁻¹ (inv_pos.mpr hpos)) v w u =
          (d⁻¹ : ℝ) * whittakerPairingIntegrand ψ n π b v w u := by
      simp only [whittakerPairingIntegrand, InvariantPositiveForm.rescale_inner, mul_assoc]
    simp_rw [hkernel]
    rw [integral_const_mul, show (∫ u, whittakerPairingIntegrand ψ n π b v w u ∂μ) = I v w from rfl,
      hval, Complex.ofReal_inv, ← mul_assoc, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hpos.ne'),
      one_mul]

/-- The normalized Whittaker pairing for unitary supercuspidal blocks. -/
theorem supercuspidalWhittakerPairingNormalization :
    SupercuspidalWhittakerPairingNormalizationStatement.{uF, uV} := by
  intro p hp F T n V hV hmodule π b hπ hcusp hirr ψ ℓ hℓ
  exact exists_normalized_supercuspidalWhittakerPairing T π b ψ hπ hcusp hirr ℓ hℓ

end Langlands.Shahidi
