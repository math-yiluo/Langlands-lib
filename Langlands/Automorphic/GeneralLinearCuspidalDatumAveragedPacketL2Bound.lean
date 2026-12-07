import Langlands.Automorphic.GeneralLinearCuspidalDatumAveragedPacketApproximation
import Langlands.Automorphic.GeneralLinearCanonicalFormClassNorm
import Langlands.Automorphic.GeneralLinearCuspidalDatumAbsolutePacketBound
import Langlands.Global.LeftCosetQuotientTonelli
import Langlands.Global.AdelicHaarUnimodularityProof

/-! # Square-mean approximation of averaged translated packets

On the norm-one rational quotient of `GL_n(𝔸)`, the class of the compact average of the right
translates of a pseudo-Eisenstein packet by `κ a` (`a` of norm one) is approximated, up to `ε`
times a fixed finite quantity, by a finite sum of classes of packets of averaged sections. -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory Set
open scoped ENNReal CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Automorphic.DiscreteHeckeIsolation

open Langlands.Global Langlands.GroupScheme Langlands.GroupScheme.GeneralLinear
  AdelicGroupPoints GeneralLinearGroupPoints Langlands.Global.AdelicBlockParabolic
  Langlands.Global.RankinSelbergGlobal.Unfolding Langlands.Global.PrimitiveAdelicHeight
  Langlands.Global.RestrictionSplitCentre Langlands.Automorphic.GroupSchemeFunctions

attribute [local instance] blockCompactMeasurableSpace blockCompactBorelSpace
  blockCompactSecondCountable

private local instance packetL2GLAffine (F : Type) [Field F] (n : ℕ) :
    IsAffine (groupScheme (Fin n) (CommRingCat.of F)).X.left :=
  isAffine_groupScheme (Fin n) _

private local instance packetL2GLFiniteType (F : Type) [Field F] (n : ℕ) :
    LocallyOfFiniteType (groupScheme (Fin n) (CommRingCat.of F)).X.hom :=
  have := (isConnectedReductive_generalLinear F (Fin n)).smooth
  inferInstance

/-- A smooth compactly supported complex function on `ℝ^k` of modulus at least `1` on a given
compact set. -/
theorem exists_smooth_hasCompactSupport_one_le {k : ℕ} {E : Set (Fin k → ℝ)}
    (hE : IsCompact E) :
    ∃ h : (Fin k → ℝ) → ℂ, ContDiff ℝ (⊤ : ℕ∞) h ∧ HasCompactSupport h ∧
      ∀ x ∈ E, 1 ≤ ‖h x‖ := by
  obtain ⟨R, hR⟩ := hE.isBounded.subset_closedBall 0
  set R' := max R 0 with hR'
  have hR'0 : 0 ≤ R' := le_max_right R 0
  let b : ContDiffBump (0 : Fin k → ℝ) := ⟨R' + 1, R' + 2, by linarith, by linarith⟩
  refine ⟨fun x => ((b x : ℝ) : ℂ), ?_, ?_, ?_⟩
  · exact Complex.ofRealCLM.contDiff.comp b.contDiff
  · exact b.hasCompactSupport.comp_left Complex.ofReal_zero
  · intro x hx
    have hx' : x ∈ Metric.closedBall (0 : Fin k → ℝ) b.rIn := by
      have h := hR hx
      rw [Metric.mem_closedBall] at h ⊢
      change dist x 0 ≤ R' + 1
      linarith [le_max_left R 0]
    show 1 ≤ ‖((b x : ℝ) : ℂ)‖
    rw [b.one_of_mem_closedBall hx']
    simp

section Absolute

variable {F : Type} [Field F] [NumberField F] {n k : ℕ} (d : Fin k → ℕ)
  (hd : ∑ j, (d j + 1) = n)

local notation "pr" => cuspidalDatumCentreProjection d
local notation "H" => cuspidalDatumHeight d hd

/-- Archimedean points of the standard compact subgroup have norm one. -/
theorem symm_ofInfinite_mem_normOneSubgroup (κ : standardInfiniteCompact F n) :
    (adelicHomeomorph F n).symm (AdelicGL.ofInfinite F n κ.val) ∈
      normOneSubgroup F (groupScheme (Fin n) (CommRingCat.of F)) := by
  let e := adelicHomeomorph F n
  let K : Subgroup (AdelicGroupPoints F (groupScheme (Fin n) (CommRingCat.of F))) :=
    (standardCompact F n).comap e.toMulEquiv.toMonoidHom
  have hK : IsCompact (K : Set (AdelicGroupPoints F (groupScheme (Fin n) (CommRingCat.of F)))) := by
    change IsCompact (e ⁻¹' (standardCompact F n : Set (AdelicGL F n)))
    exact e.toHomeomorph.isCompact_preimage.mpr (isCompact_standardCompact F n)
  refine compactSubgroup_le_normOneSubgroup F _ K hK ?_
  change e (e.symm _) ∈ standardCompact F n
  rw [ContinuousMulEquiv.apply_symm_apply]
  exact Langlands.Global.AdelicBlockScalarSections.ofInfinite_mem_standardCompact F κ

/-- Evaluation of a difference of a continuous rational-invariant function and a finite sum. -/
theorem evaluate_sub_sum (f' : ContinuousRationalFunctions F n) {J : Type*} (s : Finset J)
    (f : J → ContinuousRationalFunctions F n) (g : AdelicGL F n) :
    ContinuousRationalFunctions.evaluate F n (f' - ∑ y ∈ s, f y) g =
      ContinuousRationalFunctions.evaluate F n f' g -
        ∑ y ∈ s, ContinuousRationalFunctions.evaluate F n (f y) g := by
  simp only [ContinuousRationalFunctions.evaluate, Submodule.coe_sub, Submodule.coe_sum,
    Pi.sub_apply, Finset.sum_apply]

/-- The absolute packet is left invariant under the rational points of `GL_n`, as soon as the
section is left invariant under the rational points of the block parabolic. -/
theorem cuspidalDatumAbsolutePacket_rational_mul {φ : AdelicGL F n → ℂ} (h : (Fin k → ℝ) → ℂ)
    (hφ : ∀ q ∈ (cuspidalDatumShape d hd).parabolic F, ∀ x : AdelicGL F n,
      φ (AdelicGL.rational F n q * x) = φ x)
    (t : RationalGL F n) (x : AdelicGL F n) :
    cuspidalDatumAbsolutePacket d hd φ h (AdelicGL.rational F n t * x) =
      cuspidalDatumAbsolutePacket d hd φ h x := by
  classical
  let P := (cuspidalDatumShape d hd).parabolic F
  let T : RationalGL F n → ℝ≥0∞ := fun c =>
    ‖h (pr (H (AdelicGL.rational F n c * x)))‖ₑ * ‖φ (AdelicGL.rational F n c * x)‖ₑ
  have hT : ∀ p ∈ P, ∀ c, T (p * c) = T c := by
    intro p hp c
    simp only [T, map_mul, mul_assoc]
    rw [cuspidalDatumCentreProjection_height_rational_mul F d hd ⟨p, hp⟩, hφ p hp]
  let e : Quotient (QuotientGroup.rightRel P) ≃ Quotient (QuotientGroup.rightRel P) :=
    Quotient.congr (Equiv.mulRight t) fun a b => by
      rw [QuotientGroup.rightRel_apply, QuotientGroup.rightRel_apply]
      simp only [Equiv.coe_mulRight, mul_inv_rev, mul_assoc, mul_inv_cancel_left]
  have hL : cuspidalDatumAbsolutePacket d hd φ h (AdelicGL.rational F n t * x) =
      ∑' c : Quotient (QuotientGroup.rightRel P), T (Quotient.out c * t) := by
    unfold cuspidalDatumAbsolutePacket
    refine tsum_congr fun c => ?_
    simp only [T, map_mul, mul_assoc]
  rw [hL]
  calc ∑' c : Quotient (QuotientGroup.rightRel P), T (Quotient.out c * t) =
        ∑' c : Quotient (QuotientGroup.rightRel P), T (Quotient.out (e c)) := by
          refine tsum_congr fun c => ?_
          have hec : e c = Quotient.mk _ (Quotient.out c * t) := by
            conv_lhs => rw [← Quotient.out_eq c]
            rfl
          have hrel : Quotient.out (e c) * (Quotient.out c * t)⁻¹ ∈ P := by
            have h2 := Quotient.exact ((Quotient.out_eq (e c)).trans hec).symm
            exact (QuotientGroup.rightRel_apply).mp h2
          rw [← hT _ hrel, inv_mul_cancel_right]
    _ = ∑' c : Quotient (QuotientGroup.rightRel P), T (Quotient.out c) :=
          e.tsum_eq (fun c => T (Quotient.out c))
    _ = cuspidalDatumAbsolutePacket d hd φ h x := rfl

/-- Along a continuous map, the absolute packet of continuous data is lower semicontinuous. -/
theorem lowerSemicontinuous_cuspidalDatumAbsolutePacket {φ : AdelicGL F n → ℂ}
    (hφ : Continuous φ) {h : (Fin k → ℝ) → ℂ} (hh : Continuous h) {Y : Type*}
    [TopologicalSpace Y] {ψ : Y → AdelicGL F n} (hψ : Continuous ψ) :
    LowerSemicontinuous fun y => cuspidalDatumAbsolutePacket d hd φ h (ψ y) := by
  unfold cuspidalDatumAbsolutePacket
  refine lowerSemicontinuous_tsum fun c => ?_
  have hx : Continuous fun y => AdelicGL.rational F n (Quotient.out c) * ψ y :=
    continuous_const.mul hψ
  have h1 : Continuous fun y => h (pr (H (AdelicGL.rational F n (Quotient.out c) * ψ y))) *
      φ (AdelicGL.rational F n (Quotient.out c) * ψ y) :=
    (hh.comp ((continuous_centreProjection_height d hd).comp hx)).mul (hφ.comp hx)
  have h2 : (fun y => ‖h (pr (H (AdelicGL.rational F n (Quotient.out c) * ψ y)))‖ₑ *
      ‖φ (AdelicGL.rational F n (Quotient.out c) * ψ y)‖ₑ) =
      fun y => ‖h (pr (H (AdelicGL.rational F n (Quotient.out c) * ψ y))) *
        φ (AdelicGL.rational F n (Quotient.out c) * ψ y)‖ₑ :=
    funext fun y => (enorm_mul _ _).symm
  rw [h2]
  exact h1.enorm.lowerSemicontinuous

end Absolute

section Main

variable {F : Type} [Field F] [NumberField F] {r k : ℕ} (d : Fin k → ℕ)
  (hd : ∑ j, (d j + 1) = r + 1)

local notation "G" => groupScheme (Fin (r + 1)) (CommRingCat.of F)
local notation "V" => Lp ℂ 2 (canonicalMeasure F G)
local notation "m" => adelicHomeomorph F (r + 1)
local notation "K∞" => standardInfiniteCompact F (r + 1)
local notation "μK" => Langlands.Analysis.compactProbabilityHaar K∞
local notation "ν" => normOneRationalQuotientHaarMeasure F G
local notation "pr" => cuspidalDatumCentreProjection d
local notation "H" => cuspidalDatumHeight d hd
local notation "ofInf" => AdelicGL.ofInfinite F (r + 1)

set_option maxHeartbeats 4000000 in
set_option synthInstance.maxHeartbeats 400000 in
/-- **Square-mean approximation of averaged translated packets.** Let `a` be an adelic point of
norm one with `‖c_a‖ ≤ C`, and let the profiles `χ_y` approximate `h₀(x + c)` by
`∑_y χ_y(x) h₀(y + c)` within `ε 1_{K₀}(x)` for `‖c‖ ≤ C`. Let `h₁` be continuous with
`|h₁| ≥ 1` on `K₀ + B̄(0, C)`. If `X` is the class of `g ↦ ∫ w(κ) Π(φ, h₀)(g κ a) dκ` and `v_y`
is the class of the packet `Π(Θ_y, χ_y)`, then
`‖X - ∑_y v_y‖² ≤ ε² ‖w‖² ∫ |Π|(φ, h₁)(q)² dq` over the norm-one rational quotient, where
`|Π|(φ, h₁)` is the absolute packet. -/
theorem enorm_sq_averagedPacket_sub_le [CompactSpace (AdeleQuotient F)]
    {S : ∀ j, CuspidalOperatorRealization F (d j)}
    (hS : ∀ j, CuspidalPairPoles.IsTrivialOnSplitCentre (S j)) {φ : AdelicGL F (r + 1) → ℂ}
    (hφ : IsCuspidalDatumSection d hd S φ)
    {h₀ : (Fin k → ℝ) → ℂ} (hh₀ : Continuous h₀) (hs₀ : HasCompactSupport h₀)
    (w : C(K∞, ℂ)) {a : AdelicGL F (r + 1)} (ha : (m).symm a ∈ normOneSubgroup F G) {C ε : ℝ}
    (hC : ∀ g, ‖cuspidalDatumHeightShift d hd a g‖ ≤ C)
    (s : Finset (Fin k → ℝ)) (χ : (Fin k → ℝ) → (Fin k → ℝ) → ℝ)
    (hχs : ∀ y ∈ s, HasCompactSupport (χ y)) (K₀ : Set (Fin k → ℝ))
    (happrox : ∀ x c : Fin k → ℝ, ‖c‖ ≤ C →
      ‖h₀ (x + c) - ∑ y ∈ s, (χ y x : ℂ) * h₀ (y + c)‖ ≤ ε * K₀.indicator 1 x)
    {h₁ : (Fin k → ℝ) → ℂ} (hh₁ : Continuous h₁)
    (hh₁K : ∀ x ∈ K₀, ∀ c : Fin k → ℝ, ‖c‖ ≤ C → 1 ≤ ‖h₁ (x + c)‖)
    {X : V} {f' : ContinuousRationalFunctions F (r + 1)}
    (hX : IsCanonicalGeneralLinearFormClass F r X f')
    (hf' : ∀ g, ContinuousRationalFunctions.evaluate F (r + 1) f' g =
      ∫ κ, w κ * cuspidalDatumPacket d hd φ h₀ (g * ofInf κ.val * a) ∂μK)
    (v : (Fin k → ℝ) → V) (f : (Fin k → ℝ) → ContinuousRationalFunctions F (r + 1))
    (hv : ∀ y ∈ s, IsCanonicalGeneralLinearFormClass F r (v y) (f y))
    (hf : ∀ y ∈ s, ∀ g, ContinuousRationalFunctions.evaluate F (r + 1) (f y) g =
      cuspidalDatumPacket d hd
        (compactAveragedSection F (heightProfileWeight d hd w (fun z => h₀ (y + z)) a) φ a)
        (fun x => (χ y x : ℂ)) g) :
    ‖X - ∑ y ∈ s, v y‖ₑ ^ 2 ≤ ENNReal.ofReal ε ^ 2 * (‖w‖ₑ ^ 2 *
      ∫⁻ q : NormOneRationalQuotient F G,
        cuspidalDatumAbsolutePacket d hd φ h₁ (m q.out.val) ^ 2 ∂ν) := by
  classical
  obtain ⟨J, hJ⟩ := hφ.2.1
  have hφc : Continuous φ := continuous_of_smooth_slices φ hφ.1 J hJ
  have hφP := hφ.rational_parabolic_mul d hd (Nat.succ_pos r) hS
  set P : AdelicGL F (r + 1) → ℝ≥0∞ := cuspidalDatumAbsolutePacket d hd φ h₁ with hPdef
  have hofInf : Continuous fun κ : K∞ => ofInf κ.val :=
    (AdelicGL.ofInfinite F (r + 1)).continuous.comp continuous_subtype_val
  -- pointwise bound on the norm-one quotient
  have hpt : ∀ q : NormOneRationalQuotient F G,
      ‖ContinuousRationalFunctions.evaluate F (r + 1) (f' - ∑ y ∈ s, f y) (m q.out.val)‖ₑ ^ 2 ≤
        ENNReal.ofReal ε ^ 2 * (‖w‖ₑ ^ 2 * ∫⁻ κ, P (m q.out.val * ofInf κ.val * a) ^ 2 ∂μK) := by
    intro q
    set g := m q.out.val with hgdef
    have hg : (m).symm g ∈ normOneSubgroup F G := by
      rw [hgdef, ContinuousMulEquiv.symm_apply_apply]
      exact q.out.property
    have hpw := enorm_averagedPacket_sub_le d hd (Nat.succ_pos r) hφc hh₀ hs₀ w a hC s χ hχs K₀
      happrox g hg
    have heval : ContinuousRationalFunctions.evaluate F (r + 1) (f' - ∑ y ∈ s, f y) g =
        (∫ κ, w κ * cuspidalDatumPacket d hd φ h₀ (g * ofInf κ.val * a) ∂μK) -
          ∑ y ∈ s, cuspidalDatumPacket d hd
            (compactAveragedSection F (heightProfileWeight d hd w (fun z => h₀ (y + z)) a) φ a)
            (fun x => (χ y x : ℂ)) g := by
      rw [evaluate_sub_sum, hf', Finset.sum_congr rfl fun y hy => hf y hy g]
    rw [heval]
    let T : Quotient (QuotientGroup.rightRel ((cuspidalDatumShape d hd).parabolic F)) →
        K∞ → ℝ≥0∞ := fun c κ =>
      ‖h₁ (pr (H (AdelicGL.rational F (r + 1) (Quotient.out c) * (g * ofInf κ.val * a))))‖ₑ *
        ‖φ (AdelicGL.rational F (r + 1) (Quotient.out c) * (g * ofInf κ.val * a))‖ₑ
    have hTmeas : ∀ c, Measurable (T c) := by
      intro c
      have hψ : Continuous fun κ : K∞ =>
          AdelicGL.rational F (r + 1) (Quotient.out c) * (g * ofInf κ.val * a) :=
        continuous_const.mul ((continuous_const.mul hofInf).mul continuous_const)
      exact ((hh₁.comp ((continuous_centreProjection_height d hd).comp hψ)).enorm.measurable).mul
        (hφc.comp hψ).enorm.measurable
    have hterm : ∀ c κ, ‖w κ‖ₑ * K₀.indicator (fun _ => (1 : ℝ≥0∞))
        (pr (H (AdelicGL.rational F (r + 1) (Quotient.out c) * g))) *
        ‖φ (AdelicGL.rational F (r + 1) (Quotient.out c) * g * ofInf κ.val * a)‖ₑ ≤
          ‖w‖ₑ * T c κ := by
      intro c κ
      have hassoc : AdelicGL.rational F (r + 1) (Quotient.out c) * (g * ofInf κ.val * a) =
          AdelicGL.rational F (r + 1) (Quotient.out c) * g * ofInf κ.val * a := by
        simp only [mul_assoc]
      simp only [T]
      rw [hassoc, mul_assoc]
      gcongr ?_ * (?_ * _)
      · exact enorm_le_iff_norm_le.mpr (w.norm_coe_le_norm κ)
      by_cases hx : pr (H (AdelicGL.rational F (r + 1) (Quotient.out c) * g)) ∈ K₀
      · rw [indicator_of_mem hx, centreProjection_height_mul_ofInfinite_mul d hd a _ κ,
          ← ofReal_norm]
        exact ENNReal.one_le_ofReal.mpr (hh₁K _ hx _ (hC _))
      · rw [indicator_of_notMem hx]
        exact zero_le
    have hM : (∑' c : Quotient (QuotientGroup.rightRel ((cuspidalDatumShape d hd).parabolic F)),
        ∫⁻ κ, ‖w κ‖ₑ * K₀.indicator (fun _ => (1 : ℝ≥0∞))
          (pr (H (AdelicGL.rational F (r + 1) (Quotient.out c) * g))) *
          ‖φ (AdelicGL.rational F (r + 1) (Quotient.out c) * g * ofInf κ.val * a)‖ₑ ∂μK) ≤
        ‖w‖ₑ * ∫⁻ κ, P (g * ofInf κ.val * a) ∂μK := by
      calc _ ≤ ∑' c, ∫⁻ κ, ‖w‖ₑ * T c κ ∂μK :=
            ENNReal.tsum_le_tsum fun c => lintegral_mono fun κ => hterm c κ
        _ = ∑' c, ‖w‖ₑ * ∫⁻ κ, T c κ ∂μK :=
            tsum_congr fun c => lintegral_const_mul' _ _ enorm_ne_top
        _ = ‖w‖ₑ * ∑' c, ∫⁻ κ, T c κ ∂μK := ENNReal.tsum_mul_left
        _ = ‖w‖ₑ * ∫⁻ κ, ∑' c, T c κ ∂μK := by
            rw [lintegral_tsum fun c => (hTmeas c).aemeasurable]
        _ = ‖w‖ₑ * ∫⁻ κ, P (g * ofInf κ.val * a) ∂μK := rfl
    have hPκ : Measurable fun κ : K∞ => P (g * ofInf κ.val * a) :=
      (lowerSemicontinuous_cuspidalDatumAbsolutePacket d hd hφc hh₁
        ((continuous_const.mul hofInf).mul continuous_const)).measurable
    have hJen := Langlands.Automorphic.CuspidalAdmissible.sq_lintegral_le μK hPκ.aemeasurable
    calc _ ≤ (ENNReal.ofReal ε * (‖w‖ₑ * ∫⁻ κ, P (g * ofInf κ.val * a) ∂μK)) ^ 2 := by
          gcongr
          exact hpw.trans (by gcongr)
      _ = ENNReal.ofReal ε ^ 2 * (‖w‖ₑ ^ 2 * (∫⁻ κ, P (g * ofInf κ.val * a) ∂μK) ^ 2) := by
          ring
      _ ≤ _ := by gcongr
  -- rational invariance of the absolute packet
  have hrat : ∀ t ∈ rationalNormOneSubgroup F G, ∀ y : AdelicGL F (r + 1),
      P (m t.val * y) = P y := by
    intro t ht y
    have hmem : t.val ∈ AdelicGroupPoints.rationalSubgroup F G := by
      obtain ⟨q, hq⟩ := ht
      exact ⟨q, congrArg Subtype.val hq⟩
    have hm : m t.val = AdelicGL.rational F (r + 1)
        (rationalSubgroupEquiv F (r + 1) ⟨t.val, hmem⟩) := by
      rw [adelicEquiv_rationalSubgroupEquiv]
      rfl
    rw [hm]
    exact cuspidalDatumAbsolutePacket_rational_mul d hd h₁ hφP _ y
  -- Tonelli on the quotient
  let Gf : normOneSubgroup F G → K∞ → ℝ≥0∞ := fun x κ => P (m x.val * ofInf κ.val * a) ^ 2
  have hGf : Measurable (Function.uncurry Gf) := by
    have hψ : Continuous fun p : normOneSubgroup F G × K∞ => m p.1.val * ofInf p.2.val * a :=
      (((m).continuous.comp (continuous_subtype_val.comp continuous_fst)).mul
        (hofInf.comp continuous_snd)).mul continuous_const
    exact ((lowerSemicontinuous_cuspidalDatumAbsolutePacket d hd hφc hh₁ hψ).measurable).pow_const 2
  have hGinv : ∀ t ∈ rationalNormOneSubgroup F G, ∀ (x : normOneSubgroup F G) (κ : K∞),
      Gf (t * x) κ = Gf x κ := by
    intro t ht x κ
    simp only [Gf, Subgroup.coe_mul, map_mul, mul_assoc]
    rw [hrat t ht]
  have hswap : ∫⁻ q : NormOneRationalQuotient F G, ∫⁻ κ, Gf q.out κ ∂μK ∂ν =
      ∫⁻ κ, ∫⁻ q : NormOneRationalQuotient F G, Gf q.out κ ∂ν ∂μK :=
    LeftCosetSpace.lintegral_comp_out_lintegral_swap (rationalNormOneSubgroup F G)
      (isDiscrete_rationalNormOneSubgroup F G) Measure.haar μK hGf hGinv
  -- right translation by the norm-one point `κ a`
  have hR : (Measure.haar : Measure (normOneSubgroup F G)).IsMulRightInvariant :=
    adelicHaarUnimodularity.1 F G (isConnectedReductive_generalLinear F (Fin (r + 1))).smooth
      (isConnectedReductive_generalLinear F (Fin (r + 1))).connectedSpace
  have hfm : Measurable fun x : normOneSubgroup F G => P (m x.val) ^ 2 :=
    ((lowerSemicontinuous_cuspidalDatumAbsolutePacket d hd hφc hh₁
      ((m).continuous.comp continuous_subtype_val)).measurable).pow_const 2
  have hfinv : ∀ t ∈ rationalNormOneSubgroup F G, ∀ x : normOneSubgroup F G,
      P (m (t * x).val) ^ 2 = P (m x.val) ^ 2 := by
    intro t ht x
    rw [Subgroup.coe_mul, map_mul, hrat t ht]
  have htrans : ∀ κ : K∞, ∫⁻ q : NormOneRationalQuotient F G, Gf q.out κ ∂ν =
      ∫⁻ q : NormOneRationalQuotient F G, P (m q.out.val) ^ 2 ∂ν := by
    intro κ
    let t : normOneSubgroup F G := ⟨(m).symm (ofInf κ.val * a), by
      rw [map_mul]
      exact mul_mem (symm_ofInfinite_mem_normOneSubgroup κ) ha⟩
    have h := LeftCosetSpace.lintegral_comp_out_mul_right (rationalNormOneSubgroup F G) t
      (measurePreserving_rightTranslate_normOneRationalQuotientHaarMeasure F G t) hfm hfinv
    refine Eq.trans ?_ h
    refine lintegral_congr fun q => ?_
    change P (m q.out.val * ofInf κ.val * a) ^ 2 = P (m (q.out * t).val) ^ 2
    rw [Subgroup.coe_mul, map_mul]
    simp only [t, ContinuousMulEquiv.apply_symm_apply, mul_assoc]
  -- assembly
  have hD := hX.sub (IsCanonicalGeneralLinearFormClass.sum s hv)
  rw [enorm_sq_eq_lintegral_of_isCanonicalGeneralLinearFormClass hD]
  calc _ ≤ ∫⁻ q : NormOneRationalQuotient F G,
        ENNReal.ofReal ε ^ 2 * (‖w‖ₑ ^ 2 * ∫⁻ κ, Gf q.out κ ∂μK) ∂ν := lintegral_mono hpt
    _ = ENNReal.ofReal ε ^ 2 * (‖w‖ₑ ^ 2 *
        ∫⁻ q : NormOneRationalQuotient F G, ∫⁻ κ, Gf q.out κ ∂μK ∂ν) := by
      rw [lintegral_const_mul' _ _ (ENNReal.pow_ne_top ENNReal.ofReal_ne_top),
        lintegral_const_mul' _ _ (ENNReal.pow_ne_top enorm_ne_top)]
    _ = _ := by
      rw [hswap, lintegral_congr htrans, lintegral_const, measure_univ, mul_one]

variable (F) in
/-- **Square-mean approximation of averaged translated packets (statement).** For cuspidal
realizations trivial on the split centres, a section `φ` of the cuspidal datum, a continuous
compactly supported profile `h₀`, a compact weight `w`, an adelic point `a` of norm one with
`‖c_a‖ ≤ C`, profiles `χ_y` (`y ∈ s`) with compact supports such that
`‖h₀(x + c) - ∑_y χ_y(x) h₀(y + c)‖ ≤ ε 1_{K₀}(x)` for `‖c‖ ≤ C`, and a continuous `h₁` with
`|h₁(x + c)| ≥ 1` for `x ∈ K₀`, `‖c‖ ≤ C`: if `X` is the canonical class of a continuous
function with values `∫ w(κ) Π(φ, h₀)(g κ a) dκ` and each `v_y` is the canonical class of a
continuous function with values `Π(Θ_y, χ_y)(g)`, where `Θ_y` is the compact average with weight
`w(κ) h₀(y + c_a(g κ))`, then `‖X - ∑_y v_y‖² ≤ ε² ‖w‖² ∫ |Π|(φ, h₁)(q)² dq` over the norm-one
rational quotient. -/
def AveragedPacketSquareMeanApproximationStatement [CompactSpace (AdeleQuotient F)] : Prop :=
  ∀ (S : ∀ j, CuspidalOperatorRealization F (d j)),
    (∀ j, CuspidalPairPoles.IsTrivialOnSplitCentre (S j)) →
  ∀ (φ : AdelicGL F (r + 1) → ℂ), IsCuspidalDatumSection d hd S φ →
  ∀ (h₀ : (Fin k → ℝ) → ℂ), Continuous h₀ → HasCompactSupport h₀ →
  ∀ (w : C(K∞, ℂ)) (a : AdelicGL F (r + 1)), (m).symm a ∈ normOneSubgroup F G →
  ∀ (C ε : ℝ), (∀ g, ‖cuspidalDatumHeightShift d hd a g‖ ≤ C) →
  ∀ (s : Finset (Fin k → ℝ)) (χ : (Fin k → ℝ) → (Fin k → ℝ) → ℝ),
    (∀ y ∈ s, HasCompactSupport (χ y)) → ∀ K₀ : Set (Fin k → ℝ),
    (∀ x c : Fin k → ℝ, ‖c‖ ≤ C →
      ‖h₀ (x + c) - ∑ y ∈ s, (χ y x : ℂ) * h₀ (y + c)‖ ≤ ε * K₀.indicator 1 x) →
  ∀ (h₁ : (Fin k → ℝ) → ℂ), Continuous h₁ →
    (∀ x ∈ K₀, ∀ c : Fin k → ℝ, ‖c‖ ≤ C → 1 ≤ ‖h₁ (x + c)‖) →
  ∀ (X : V) (f' : ContinuousRationalFunctions F (r + 1)),
    IsCanonicalGeneralLinearFormClass F r X f' →
    (∀ g, ContinuousRationalFunctions.evaluate F (r + 1) f' g =
      ∫ κ, w κ * cuspidalDatumPacket d hd φ h₀ (g * ofInf κ.val * a) ∂μK) →
  ∀ (v : (Fin k → ℝ) → V) (f : (Fin k → ℝ) → ContinuousRationalFunctions F (r + 1)),
    (∀ y ∈ s, IsCanonicalGeneralLinearFormClass F r (v y) (f y)) →
    (∀ y ∈ s, ∀ g, ContinuousRationalFunctions.evaluate F (r + 1) (f y) g =
      cuspidalDatumPacket d hd
        (compactAveragedSection F (heightProfileWeight d hd w (fun z => h₀ (y + z)) a) φ a)
        (fun x => (χ y x : ℂ)) g) →
    ‖X - ∑ y ∈ s, v y‖ₑ ^ 2 ≤ ENNReal.ofReal ε ^ 2 * (‖w‖ₑ ^ 2 *
      ∫⁻ q : NormOneRationalQuotient F G,
        cuspidalDatumAbsolutePacket d hd φ h₁ (m q.out.val) ^ 2 ∂ν)

theorem averagedPacketSquareMeanApproximation [CompactSpace (AdeleQuotient F)] :
    AveragedPacketSquareMeanApproximationStatement F d hd :=
  fun _ hS _ hφ _ hh₀ hs₀ w _ ha _ _ hC s χ hχs K₀ happrox _ hh₁ hh₁K _ _ hX hf' v f hv hf =>
    enorm_sq_averagedPacket_sub_le d hd hS hφ hh₀ hs₀ w ha hC s χ hχs K₀ happrox hh₁ hh₁K hX hf'
      v f hv hf

end Main

end Langlands.Automorphic.DiscreteHeckeIsolation
