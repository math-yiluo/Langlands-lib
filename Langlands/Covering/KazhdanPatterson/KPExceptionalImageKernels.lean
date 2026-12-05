import Langlands.Covering.KazhdanPatterson.KPIntertwinerNonvanishing
import Langlands.Covering.KazhdanPatterson.KPExceptionalRootData
import Langlands.Covering.KazhdanPatterson.KPIntertwiningConvergenceProof
import Langlands.Covering.KazhdanPatterson.KPExceptionalKernelStatement
import Langlands.Covering.KazhdanPatterson.KPIntertwiningCompositionProof
import Langlands.Representation.Classification.SegmentFullJacquetCentral

/-! # Kernels of standard intertwiners at exceptional characters -/

noncomputable section

open scoped ENNReal
open MeasureTheory

namespace Langlands.KazhdanPatterson

open GeneralLinear (permutation permutationInversions permutationInversionCount)
open GeneralLinear.Iwasawa (IsUniformizingElement diagonalUnits)
open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction

universe u

section Combinatorics

/-- Length additivity against the longest permutation: `ℓ(w₀ u) + ℓ(u) = ℓ(w₀)`. -/
theorem permutationInversionCount_revPerm_mul_add {m : ℕ} (u : Equiv.Perm (Fin m)) :
    permutationInversionCount m (Fin.revPerm * u) + permutationInversionCount m u =
      permutationInversionCount m Fin.revPerm := by
  classical
  have h := GeneralLinear.card_reversedPairs_mul_add (Fin.revPerm : Equiv.Perm (Fin m)) u
  have hsub : GeneralLinear.reversedPairs u ∩
      GeneralLinear.transportedReversedPairs Fin.revPerm u = GeneralLinear.reversedPairs u := by
    apply Finset.inter_eq_left.mpr
    intro ab hab
    rw [GeneralLinear.mem_reversedPairs] at hab
    simp only [GeneralLinear.transportedReversedPairs, Finset.mem_filter, Finset.mem_univ, true_and,
      GeneralLinear.mem_reversedPairs, Fin.revPerm_apply, Fin.rev_lt_rev, iff_self, and_true]
    exact u.injective.ne hab.1
  rw [hsub, GeneralLinear.card_reversedPairs, GeneralLinear.card_reversedPairs,
    GeneralLinear.card_reversedPairs] at h
  omega

/-- A permutation other than the longest one has an ascent at some adjacent pair. -/
theorem exists_castSucc_lt_succ_of_ne_revPerm {m : ℕ} {w : Equiv.Perm (Fin (m + 1))}
    (hw : w ≠ Fin.revPerm) : ∃ i : Fin m, w i.castSucc < w i.succ := by
  have hrr : (Fin.revPerm : Equiv.Perm (Fin (m + 1))) * Fin.revPerm = 1 := by
    ext i
    simp
  have hne : Fin.revPerm * w ≠ 1 := fun h =>
    hw ((eq_inv_of_mul_eq_one_right h).trans (inv_eq_of_mul_eq_one_right hrr))
  obtain ⟨k, hk, hdesc⟩ := SegmentFullJacquet.exists_descent_of_ne_one hne
  refine ⟨⟨k, by omega⟩, ?_⟩
  simpa only [Equiv.Perm.mul_apply, Fin.revPerm_apply, Fin.rev_lt_rev, Fin.castSucc_mk,
    Fin.succ_mk] using hdesc

end Combinatorics

section Measures

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {s n : ℕ} {σ : CentralTwoCocycle (GeneralLinear (s + 1) F) (rootsOfUnity n F)}
  {D : LocalSplitData (projection σ)} {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)}
  (hn : (n : F) ≠ 0)

/-- Scaling the Haar measure by a finite constant scales the standard integral. -/
theorem HasKPIntertwiningIntegral.smul_measure {P : KPPrincipalSeriesCharacter σ D ε}
    {w : Equiv.Perm (Fin (s + 1))} {g : σ.Extension}
    {hg : projection σ g = permutation (s + 1) F w}
    {μ : @Measure (kpIntertwiningSubgroup σ D hn g) (kpIntertwiningBorel σ D hn g)}
    {I : KPPrincipalSeriesIntertwiner hn P (P.weylTwist hg)}
    (hI : HasKPIntertwiningIntegral hn P hg μ I) {a : ℝ≥0∞} (ha : a ≠ ⊤) :
    HasKPIntertwiningIntegral hn P hg (a • μ) ((a.toReal : ℂ) • I) := by
  let : TopologicalSpace σ.Extension := D.topology
  intro f x
  obtain ⟨hi, hv⟩ := hI f x
  simp only at hi hv ⊢
  refine ⟨hi.smul_measure ha, ?_⟩
  rw [integral_smul_measure, scalarValue_smul_intertwiner hn, hv, Complex.real_smul]

/-- For a nonzero finite multiple of a measure, vanishing of a standard integral operator on a
vector is vanishing of all the scalar integrals for the measure itself. -/
private theorem HasKPIntertwiningIntegral.apply_eq_zero_iff {P : KPPrincipalSeriesCharacter σ D ε}
    {w : Equiv.Perm (Fin (s + 1))} {g : σ.Extension}
    {hg : projection σ g = permutation (s + 1) F w}
    {ν : @Measure (kpIntertwiningSubgroup σ D hn g) (kpIntertwiningBorel σ D hn g)}
    {a : ℝ≥0∞} (ha0 : a ≠ 0) (hat : a ≠ ⊤)
    {I : KPPrincipalSeriesIntertwiner hn P (P.weylTwist hg)}
    (hI : HasKPIntertwiningIntegral hn P hg (a • ν) I)
    (f : letI := D.topology; (P.principalSeries hn).obj) :
    I f = 0 ↔ ∀ x : σ.Extension, ∫ b, P.scalarValue hn f (g⁻¹ * b.val * x) ∂ν = 0 := by
  let : TopologicalSpace σ.Extension := D.topology
  have hr : a.toReal ≠ 0 := ENNReal.toReal_ne_zero.mpr ⟨ha0, hat⟩
  constructor
  · intro h x
    obtain ⟨-, hv⟩ := hI f x
    simp only at hv
    rw [h, integral_smul_measure] at hv
    have h0 : (P.weylTwist hg).scalarValue hn 0 x = 0 := rfl
    rw [h0] at hv
    exact (smul_eq_zero.mp hv.symm).resolve_left hr
  · intro h
    apply (P.weylTwist hg).scalarValue_injective hn
    funext x
    obtain ⟨-, hv⟩ := hI f x
    simp only at hv
    rw [hv, integral_smul_measure, h x, smul_zero]
    rfl

/-- Two absolutely convergent standard integrals along the same lift, for any two Haar
measures, have the same kernel. The lifts may be given as different but equal group
elements, with possibly different permutation labels. -/
theorem HasKPIntertwiningIntegral.ker_eq {P : KPPrincipalSeriesCharacter σ D ε}
    {w w' : Equiv.Perm (Fin (s + 1))} {g g' : σ.Extension}
    {hg : projection σ g = permutation (s + 1) F w}
    {hg' : projection σ g' = permutation (s + 1) F w'}
    {μ : @Measure (kpIntertwiningSubgroup σ D hn g) (kpIntertwiningBorel σ D hn g)}
    {μ' : @Measure (kpIntertwiningSubgroup σ D hn g') (kpIntertwiningBorel σ D hn g')}
    (hμ : letI := D.topology; letI := kpIntertwiningBorel σ D hn g; μ.IsHaarMeasure)
    (hμ' : letI := D.topology; letI := kpIntertwiningBorel σ D hn g'; μ'.IsHaarMeasure)
    {I : KPPrincipalSeriesIntertwiner hn P (P.weylTwist hg)}
    {I' : KPPrincipalSeriesIntertwiner hn P (P.weylTwist hg')}
    (hI : HasKPIntertwiningIntegral hn P hg μ I) (hI' : HasKPIntertwiningIntegral hn P hg' μ' I')
    (e : g = g') : I.ker = I'.ker := by
  subst e
  let : MeasurableSpace F := borel F
  let : BorelSpace F := ⟨rfl⟩
  obtain ⟨a, ha0, hat, rfl⟩ := exists_eq_smul_kpInversionMeasure hg Measure.addHaar μ hμ
  obtain ⟨a', ha0', hat', rfl⟩ := exists_eq_smul_kpInversionMeasure hg Measure.addHaar μ' hμ'
  ext f
  change I f = 0 ↔ I' f = 0
  rw [hI.apply_eq_zero_iff hn ha0 hat, hI'.apply_eq_zero_iff hn ha0' hat']

/-- Transport of the target along an equality of inducing data does not change the kernel. -/
theorem KPPrincipalSeriesIntertwiner.ker_eqRec {P Q Q' : KPPrincipalSeriesCharacter σ D ε}
    (e : Q = Q') (I : KPPrincipalSeriesIntertwiner hn P Q) :
    (Eq.ndrec (motive := KPPrincipalSeriesIntertwiner hn P) I e).ker = I.ker := by
  subst e
  rfl

/-- A Haar measure of `μF(𝒪_F)` is a nonzero real number. -/
theorem measure_ringOfIntegers_toReal_ne_zero (μF : @Measure F (borel F))
    (hF : letI : MeasurableSpace F := borel F; μF.IsAddHaarMeasure) :
    (μF (FML.ringOfIntegers F : Set F)).toReal ≠ 0 := by
  let : MeasurableSpace F := borel F
  let : BorelSpace F := ⟨rfl⟩
  have := hF
  have hopen : IsOpen (FML.ringOfIntegers F : Set F) :=
    Valuation.isOpen_integer (v := ValuativeRel.valuation F)
  exact ENNReal.toReal_ne_zero.mpr ⟨hopen.measure_ne_zero μF ⟨1, one_mem _⟩,
    (IsNonarchimedeanLocalField.isCompact_closedBall F 1).measure_ne_top⟩

end Measures

section Regularized

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {s n : ℕ} {σ : CentralTwoCocycle (GeneralLinear (s + 1) F) (rootsOfUnity n F)}
  {D : LocalSplitData (projection σ)} {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)}
  {ϖ : Fˣ} (hϖ : IsUniformizingElement (ValuativeRel.valuation F) ϖ)
  (hn : (n : F) ≠ 0)
  (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ) (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)
  (hσ : ∀ t v : Fin (s + 1) → Fˣ, σ (diagonalUnits t, diagonalUnits v) = torusPairing H c t v)

/-- Scaling the Haar measure by a finite constant scales the pole-cleared operator. -/
theorem IsKPRegularizedIntertwinerAt.smul_measure {P : KPPrincipalSeriesCharacter σ D ε}
    {w : Equiv.Perm (Fin (s + 1))} {g : σ.Extension}
    {hg : projection σ g = permutation (s + 1) F w}
    {μ : @Measure (kpIntertwiningSubgroup σ D hn g) (kpIntertwiningBorel σ D hn g)}
    {J : KPPrincipalSeriesIntertwiner hn P (P.weylTwist hg)}
    (hJ : IsKPRegularizedIntertwinerAt hϖ hn P H c hA hσ hg μ J) {a : ℝ≥0∞} (ha : a ≠ ⊤) :
    IsKPRegularizedIntertwinerAt hϖ hn P H c hA hσ hg (a • μ) ((a.toReal : ℂ) • J) := by
  obtain ⟨R, hR, rfl⟩ := hJ
  refine ⟨fun z => (a.toReal : ℂ) • R z, ⟨fun f x => ?_, fun z hz => ?_⟩, ?_⟩
  · obtain ⟨p, hp⟩ := hR.1 f x
    refine ⟨(a.toReal : ℂ) • p, fun z => ?_⟩
    simp only
    rw [scalarValue_smul_intertwiner hn, hp z, map_smul, smul_eq_mul]
  · obtain ⟨I, hI, hRz⟩ := hR.2 z hz
    refine ⟨(a.toReal : ℂ) • I, hI.smul_measure hn ha, ?_⟩
    simp only
    rw [hRz, smul_comm]
  · have key : ∀ (Q : KPPrincipalSeriesCharacter σ D ε) (e : Q = P)
        (X : KPPrincipalSeriesIntertwiner hn Q (Q.weylTwist hg)),
        Eq.ndrec (motive := fun Q => KPPrincipalSeriesIntertwiner hn Q (Q.weylTwist hg))
            ((a.toReal : ℂ) • X) e =
          (a.toReal : ℂ) •
            Eq.ndrec (motive := fun Q => KPPrincipalSeriesIntertwiner hn Q (Q.weylTwist hg)) X e := by
      intro Q e X
      subst e
      rfl
    exact key _ _ _

/-- If the original data lie in the convergence chamber of `w`, the pole-cleared operator is
the regularizing factor times the convergent standard integral. -/
theorem IsKPRegularizedIntertwinerAt.exists_eq_smul_of_norm_lt_one
    {P : KPPrincipalSeriesCharacter σ D ε} {w : Equiv.Perm (Fin (s + 1))} {g : σ.Extension}
    {hg : projection σ g = permutation (s + 1) F w}
    {μ : @Measure (kpIntertwiningSubgroup σ D hn g) (kpIntertwiningBorel σ D hn g)}
    {J : KPPrincipalSeriesIntertwiner hn P (P.weylTwist hg)}
    (hJ : IsKPRegularizedIntertwinerAt hϖ hn P H c hA hσ hg μ J)
    (hconv : ∀ ij ∈ permutationInversions (s + 1) w,
      ‖(kpRootPowerCharacter σ H c n hA hσ P.centralCharacter ij.1 ij.2 ϖ : ℂ)‖ < 1) :
    ∃ I : KPPrincipalSeriesIntertwiner hn P (P.weylTwist hg),
      HasKPIntertwiningIntegral hn P hg μ I ∧
        J = kpIntertwiningRegularizingFactor ϖ w
          (kpRootPowerCharacter σ H c n hA hσ P.centralCharacter) • I := by
  obtain ⟨R, hR, rfl⟩ := hJ
  have key : ∀ (Q : KPPrincipalSeriesCharacter σ D ε) (e : Q = P)
      (X : KPPrincipalSeriesIntertwiner hn Q (Q.weylTwist hg)),
      (∃ I : KPPrincipalSeriesIntertwiner hn Q (Q.weylTwist hg),
        HasKPIntertwiningIntegral hn Q hg μ I ∧
          X = kpIntertwiningRegularizingFactor ϖ w
            (kpRootPowerCharacter σ H c n hA hσ Q.centralCharacter) • I) →
      ∃ I : KPPrincipalSeriesIntertwiner hn P (P.weylTwist hg),
        HasKPIntertwiningIntegral hn P hg μ I ∧
          Eq.ndrec (motive := fun Q => KPPrincipalSeriesIntertwiner hn Q (Q.weylTwist hg)) X e =
            kpIntertwiningRegularizingFactor ϖ w
              (kpRootPowerCharacter σ H c n hA hσ P.centralCharacter) • I := by
    intro Q e X h
    subst e
    exact h
  apply key _ (P.unramifiedTwist_one hϖ) (R 1)
  apply hR.2 1
  intro ij hij
  show ‖(kpRootPowerCharacter σ H c n hA hσ
    (KPPrincipalSeriesCharacter.unramifiedTwist (σ := σ) (D := D) hϖ P 1).centralCharacter
      ij.1 ij.2 ϖ : ℂ)‖ < 1
  rw [P.unramifiedTwist_one hϖ]
  exact hconv ij hij

/-- The conductor and Haar normalization scale is nonzero. -/
theorem kpIntertwiningNormalizationScale_ne_zero (P : KPPrincipalSeriesCharacter σ D ε)
    {m : ℝ} (hm : m ≠ 0) (w : Equiv.Perm (Fin (s + 1))) :
    kpIntertwiningNormalizationScale hn P H c hA hσ m w ≠ 0 := by
  unfold kpIntertwiningNormalizationScale
  rw [Finset.prod_ne_zero_iff]
  intro ij _
  simp only [ne_eq, Complex.ofReal_eq_zero]
  unfold kpIntertwiningConductorScale
  have h1 : 0 < LocalField.residueNormalizedAbsoluteValue F (n : F) :=
    (LocalField.residueNormalizedAbsoluteValue F).pos hn
  have hq : (0 : ℝ) < (LocalField.residueCardinality F : ℝ) := by
    exact_mod_cast (zero_lt_one.trans (LocalField.residueCardinality_gt_one F))
  refine mul_ne_zero (mul_ne_zero (inv_ne_zero (Real.sqrt_pos.mpr h1).ne')
    (Real.sqrt_pos.mpr (pow_pos hq _)).ne') (inv_ne_zero hm)

/-- The root characters of the simple pullback of an exceptional character are the powers
`|·|^{s(j) - s(i)}` of the absolute value. -/
theorem kpRootPowerCharacter_of_weylTwist_simple_exceptional {R : KPPrincipalSeriesCharacter σ D ε}
    {i : Fin s} {g : σ.Extension} (hg : projection σ g = permutation (s + 1) F (simpleSwap i))
    (hP : IsKPExceptionalCharacter σ H c hA hσ (R.weylTwist hg).centralCharacter) (a b : Fin (s + 1)) :
    kpRootPowerCharacter σ H c n hA hσ R.centralCharacter a b =
      kpAbsoluteValueCharacter F ^ (((simpleSwap i b).val : ℤ) - (simpleSwap i a).val) := by
  have h1 := kpRootPowerCharacter_weylTwist σ H c n hA hσ hg R.centralCharacter
    (simpleSwap i a) (simpleSwap i b)
  have h2 := kpRootPowerCharacter_exceptional σ H c hA hσ _ hP (simpleSwap i a) (simpleSwap i b)
  simp only [Equiv.symm_apply_apply] at h1
  rw [← h1]
  exact h2

/-- The main step of the vanishing, for a normalized measure on the simple lift. Theorem I.2.6
at `R` with `w₁ = w₂ = s` has vanishing denominator `d₂`, so the composite of the two simple
pole-cleared operators vanishes; at the exceptional character the second one is a nonzero
multiple of the convergent simple integral, and the longest integral factors through it. -/
private theorem comp_regularized_simple_eq_zero_aux
    (hrat : KPIntertwiningRationalityAtCover (σ := σ) (D := D) (ε := ε) hn H c hA hσ)
    (hweyl : KPNormalizedWeylIntertwiningAtCover (σ := σ) (D := D) (ε := ε) hn H c hA hσ)
    {R : KPPrincipalSeriesCharacter σ D ε} {i : Fin s} {g₂ : σ.Extension}
    {h₂ : projection σ g₂ = permutation (s + 1) F (simpleSwap i)}
    (hP : IsKPExceptionalCharacter σ H c hA hσ (R.weylTwist h₂).centralCharacter)
    {g₀ : σ.Extension} {h₀ : projection σ g₀ = permutation (s + 1) F Fin.revPerm}
    {μ₀ : @Measure (kpIntertwiningSubgroup σ D hn g₀) (kpIntertwiningBorel σ D hn g₀)}
    (hμ₀ : letI := D.topology; letI := kpIntertwiningBorel σ D hn g₀; μ₀.IsHaarMeasure)
    {I₀ : KPPrincipalSeriesIntertwiner hn (R.weylTwist h₂) ((R.weylTwist h₂).weylTwist h₀)}
    (hI₀ : HasKPIntertwiningIntegral hn (R.weylTwist h₂) h₀ μ₀ I₀)
    (μF : @Measure F (borel F)) (hF : letI : MeasurableSpace F := borel F; μF.IsAddHaarMeasure)
    {ν₂ : @Measure (kpIntertwiningSubgroup σ D hn g₂) (kpIntertwiningBorel σ D hn g₂)}
    (hν₂ : IsKPIntertwiningHaarMeasure σ D hn μF (simpleSwap i) g₂ ν₂)
    {J₂ : KPPrincipalSeriesIntertwiner hn R (R.weylTwist h₂)}
    (hJ₂ : IsKPRegularizedIntertwinerAt hϖ hn R H c hA hσ h₂ ν₂ J₂)
    (v : letI := D.topology; (R.principalSeries hn).obj) : I₀ (J₂ v) = 0 := by
  classical
  let : TopologicalSpace σ.Extension := D.topology
  let : MeasurableSpace F := borel F
  have hπ := ord_eq_one_of_isUniformizingElement hϖ
  set sw := simpleSwap i with hsw
  have hss : sw * sw = 1 := Equiv.swap_mul_self _ _
  have hχR := kpRootPowerCharacter_of_weylTwist_simple_exceptional H c hA hσ h₂ hP
  -- The denominators of Theorem I.2.6 at `R` with `w₁ = w₂ = s`.
  have hd₂ : kpIntertwiningNormalizingDenominator ϖ sw
      (kpRootPowerCharacter σ H c n hA hσ R.centralCharacter) = 0 := by
    apply kpIntertwiningNormalizingDenominator_eq_zero_of_rootPowerCharacter_eq_zpow σ H c hA hσ
      R.centralCharacter (fun a => ((sw a).val : ℤ)) hχR ϖ sw (i := i.castSucc) (j := i.succ)
    · rw [GeneralLinear.mem_permutationInversions_iff]
      simp only [hsw, simpleSwap, Equiv.swap_apply_left, Equiv.swap_apply_right]
      exact ⟨Fin.castSucc_lt_succ, Fin.castSucc_lt_succ⟩
    · simp only [hsw, simpleSwap, Equiv.swap_apply_left, Equiv.swap_apply_right,
        Fin.val_castSucc, Fin.val_succ]
      push_cast
      ring
  have hd₁₂ : kpIntertwiningNormalizingDenominator ϖ (sw * sw)
      (kpRootPowerCharacter σ H c n hA hσ R.centralCharacter) ≠ 0 := by
    apply kpIntertwiningNormalizingDenominator_ne_zero_of_rootPowerCharacter_eq_zpow σ H c hA hσ
      R.centralCharacter (fun a => ((sw a).val : ℤ)) hχR hπ
    intro ij hij
    rw [GeneralLinear.mem_permutationInversions_iff, hss] at hij
    exact absurd (hij.1.trans hij.2) (lt_irrefl _)
  have hm := measure_ringOfIntegers_toReal_ne_zero μF hF
  -- The pole-cleared operators `J₁` at `R^s` and `J₁₂` at `R`.
  obtain ⟨R₁, hR₁⟩ := hrat (R.weylTwist h₂) sw g₂ h₂ ϖ hϖ ν₂ hν₂.1
  have h₁₂ : projection σ (g₂ * g₂) = permutation (s + 1) F (sw * sw) := by
    rw [map_mul, h₂, map_mul]
  obtain ⟨ν₁₂, hν₁₂⟩ := exists_kpIntertwiningNormalizedHaarMeasure σ D hn μF hF (sw * sw) (g₂ * g₂)
  obtain ⟨R₁₂, hR₁₂⟩ := hrat R (sw * sw) (g₂ * g₂) h₁₂ ϖ hϖ ν₁₂ hν₁₂.1
  have hJ₁ : IsKPRegularizedIntertwinerAt hϖ hn (R.weylTwist h₂) H c hA hσ h₂ ν₂
      (kpUnramifiedIntertwinerAtOne hϖ hn (R.weylTwist h₂) h₂ R₁) := ⟨R₁, hR₁, rfl⟩
  have hw := hweyl R sw sw g₂ g₂ h₂ h₂ ϖ hϖ μF hF ν₂ ν₂ ν₁₂ hν₂ hν₂ hν₁₂ J₂
    (kpUnramifiedIntertwinerAtOne hϖ hn (R.weylTwist h₂) h₂ R₁)
    (kpUnramifiedIntertwinerAtOne hϖ hn R h₁₂ R₁₂) hJ₂ hJ₁ ⟨R₁₂, hR₁₂, rfl⟩
  dsimp only at hw
  rw [hd₂, mul_zero, zero_mul, zero_smul] at hw
  have hk : kpIntertwiningNormalizingDenominator ϖ (sw * sw)
      (kpRootPowerCharacter σ H c n hA hσ R.centralCharacter) *
      kpIntertwiningNormalizationScale hn (R.weylTwist h₂) H c hA hσ
        (μF (FML.ringOfIntegers F : Set F)).toReal sw *
      kpIntertwiningNormalizationScale hn R H c hA hσ
        (μF (FML.ringOfIntegers F : Set F)).toReal sw ≠ 0 :=
    mul_ne_zero (mul_ne_zero hd₁₂ (kpIntertwiningNormalizationScale_ne_zero hn H c hA hσ _ hm sw))
      (kpIntertwiningNormalizationScale_ne_zero hn H c hA hσ _ hm sw)
  -- The chamber identification of `J₁` with the convergent simple integral at `R^s`.
  obtain ⟨I₁, hI₁, hJ₁I⟩ := IsKPRegularizedIntertwinerAt.exists_eq_smul_of_norm_lt_one hϖ hn H c hA hσ
    hJ₁ (fun ij hij => by
      rw [GeneralLinear.mem_permutationInversions_iff] at hij
      exact norm_kpRootPowerCharacter_lt_one_of_isKPExceptionalCharacter σ H c hA hσ _ hP hπ hij.1)
  have hE := kpIntertwiningRegularizingFactor_ne_zero_of_isKPExceptionalCharacter σ H c hA hσ _ hP
    hπ sw
  have hI₁J₂ : I₁ (J₂ v) = 0 := by
    have h := congrArg (fun T => T v) hw
    simp only [Representation.IntertwiningMap.smul_apply, Representation.IntertwiningMap.comp_apply,
      Representation.IntertwiningMap.coe_zero, Pi.zero_apply] at h
    have h' := (smul_eq_zero.mp h.symm).resolve_left hk
    rw [← Representation.IntertwiningMap.mem_ker, KPPrincipalSeriesIntertwiner.ker_eqRec,
      Representation.IntertwiningMap.mem_ker, hJ₁I, Representation.IntertwiningMap.smul_apply] at h'
    exact (smul_eq_zero.mp h').resolve_left hE
  -- The longest integral at `R^s` factors through the simple one: `w₀ = (w₀ s) s`.
  have hinv : sw⁻¹ = sw := Equiv.swap_inv _ _
  have hpinv : (permutation (s + 1) F sw)⁻¹ = permutation (s + 1) F sw := by
    rw [← map_inv, hinv]
  have hg₁ : projection σ (g₀ * g₂⁻¹) = permutation (s + 1) F (Fin.revPerm * sw) := by
    rw [map_mul (projection σ), map_inv (projection σ), h₀, h₂, hpinv,
      map_mul (permutation (s + 1) F)]
  have hlen : permutationInversionCount (s + 1) (Fin.revPerm * sw * sw) =
      permutationInversionCount (s + 1) (Fin.revPerm * sw) +
        permutationInversionCount (s + 1) sw := by
    have h1 : permutationInversionCount (s + 1) (Fin.revPerm * sw) + 1 =
        permutationInversionCount (s + 1) Fin.revPerm :=
      GeneralLinear.permutationInversionCount_mul_simpleReflection (w := Fin.revPerm)
        (k := i.castSucc) (k' := i.succ) rfl (Fin.rev_lt_rev.mpr Fin.castSucc_lt_succ)
    have h2 : permutationInversionCount (s + 1) sw = 1 :=
      GeneralLinear.permutationInversionCount_simpleReflection (k := i.castSucc) (k' := i.succ) rfl
    rw [mul_assoc, hss, mul_one, h2]
    omega
  have hroot : ∀ a b : Fin (s + 1), a < b →
      (Fin.revPerm * sw : Equiv.Perm (Fin (s + 1))) b <
        (Fin.revPerm * sw : Equiv.Perm (Fin (s + 1))) a →
      ‖(kpRootPowerCharacter σ H c n hA hσ ((R.weylTwist h₂).weylTwist h₂).centralCharacter
        a b ϖ : ℂ)‖ < 1 := by
    intro a b _ hab
    have hlt : sw a < sw b := by
      have := hab
      simp only [Equiv.Perm.mul_apply, Fin.revPerm_apply, Fin.rev_lt_rev] at this
      exact this
    have hχ := kpRootPowerCharacter_kpWeylTwist_of_isKPExceptionalCharacter σ H c hA hσ _ hP h₂ a b
    have hsymm : sw.symm = sw := Equiv.symm_swap _ _
    rw [hsymm] at hχ
    change ‖(kpRootPowerCharacter σ H c n hA hσ
      (kpWeylTwist σ h₂ (R.weylTwist h₂).centralCharacter) a b ϖ : ℂ)‖ < 1
    rw [hχ, norm_kpAbsoluteValueCharacter_zpow_apply_of_ord_one hπ]
    apply zpow_lt_one_of_neg₀ (by exact_mod_cast LocalField.residueCardinality_gt_one F)
    have : (sw a).val < (sw b).val := hlt
    omega
  obtain ⟨ν₁, hν₁⟩ := exists_kpIntertwiningNormalizedHaarMeasure σ D hn μF hF (Fin.revPerm * sw)
    (g₀ * g₂⁻¹)
  obtain ⟨I₃, hI₃⟩ := kpIntertwiningConvergenceAtCover σ H c hn hA hσ D ε
    ((R.weylTwist h₂).weylTwist h₂) (Fin.revPerm * sw) (g₀ * g₂⁻¹) hg₁ ϖ hπ hroot ν₁ hν₁.1
  obtain ⟨ν₀', hν₀'⟩ := exists_kpIntertwiningNormalizedHaarMeasure σ D hn μF hF
    (Fin.revPerm * sw * sw) (g₀ * g₂⁻¹ * g₂)
  have hcomp := kpIntertwiningComposition F (s + 1) n σ D hn ε (R.weylTwist h₂) (Fin.revPerm * sw) sw
    (g₀ * g₂⁻¹) g₂ hg₁ h₂ hlen μF hF ν₁ ν₂ ν₀' hν₁ hν₂ hν₀' I₁ I₃ hI₁ hI₃
  have hker := HasKPIntertwiningIntegral.ker_eq hn hμ₀ hν₀'.1 hI₀ hcomp
    (inv_mul_cancel_right g₀ g₂).symm
  have hmem : J₂ v ∈ I₀.ker := by
    rw [hker, Representation.IntertwiningMap.mem_ker, Representation.IntertwiningMap.comp_apply,
      hI₁J₂, map_zero]
  rwa [Representation.IntertwiningMap.mem_ker] at hmem

/-- Kazhdan–Patterson, proof of Theorem I.2.9: let `P = R^s` be exceptional, with `s` a simple
reflection. Then the absolutely convergent longest standard integral at `P` kills the image of
the pole-cleared simple operator `V(R) → V(P)`, for every lift and every Haar measure. -/
theorem HasKPIntertwiningIntegral.comp_regularized_simple_eq_zero
    (hrat : KPIntertwiningRationalityAtCover (σ := σ) (D := D) (ε := ε) hn H c hA hσ)
    (hweyl : KPNormalizedWeylIntertwiningAtCover (σ := σ) (D := D) (ε := ε) hn H c hA hσ)
    {R P : KPPrincipalSeriesCharacter σ D ε}
    (hP : IsKPExceptionalCharacter σ H c hA hσ P.centralCharacter)
    {i : Fin s} {g₂ : σ.Extension} {h₂ : projection σ g₂ = permutation (s + 1) F (simpleSwap i)}
    (e : R.weylTwist h₂ = P)
    {g₀ : σ.Extension} {h₀ : projection σ g₀ = permutation (s + 1) F Fin.revPerm}
    {μ₀ : @Measure (kpIntertwiningSubgroup σ D hn g₀) (kpIntertwiningBorel σ D hn g₀)}
    (hμ₀ : letI := D.topology; letI := kpIntertwiningBorel σ D hn g₀; μ₀.IsHaarMeasure)
    {I₀ : KPPrincipalSeriesIntertwiner hn P (P.weylTwist h₀)}
    (hI₀ : HasKPIntertwiningIntegral hn P h₀ μ₀ I₀)
    {μ₂ : @Measure (kpIntertwiningSubgroup σ D hn g₂) (kpIntertwiningBorel σ D hn g₂)}
    (hμ₂ : letI := D.topology; letI := kpIntertwiningBorel σ D hn g₂; μ₂.IsHaarMeasure)
    {J₂ : KPPrincipalSeriesIntertwiner hn R (R.weylTwist h₂)}
    (hJ₂ : IsKPRegularizedIntertwinerAt hϖ hn R H c hA hσ h₂ μ₂ J₂) :
    I₀.comp (Eq.ndrec (motive := KPPrincipalSeriesIntertwiner hn R) J₂ e) = 0 := by
  subst e
  let : TopologicalSpace σ.Extension := D.topology
  let : MeasurableSpace F := borel F
  let : BorelSpace F := ⟨rfl⟩
  have hF : (Measure.addHaar : Measure F).IsAddHaarMeasure := inferInstance
  obtain ⟨ν₂, hν₂⟩ := exists_kpIntertwiningNormalizedHaarMeasure σ D hn Measure.addHaar hF
    (simpleSwap i) g₂
  obtain ⟨a, ha0, hat, rfl⟩ := exists_eq_smul_kpInversionMeasure h₂ Measure.addHaar μ₂ hμ₂
  rw [← eq_kpInversionMeasure h₂ Measure.addHaar ν₂ hν₂] at hJ₂
  have hJ₂' := IsKPRegularizedIntertwinerAt.smul_measure hϖ hn H c hA hσ hJ₂
    (ENNReal.inv_ne_top.mpr ha0)
  rw [smul_smul, ENNReal.inv_mul_cancel ha0 hat, one_smul] at hJ₂'
  have hr : ((a⁻¹).toReal : ℂ) ≠ 0 := by
    rw [Complex.ofReal_ne_zero]
    exact ENNReal.toReal_ne_zero.mpr ⟨ENNReal.inv_ne_zero.mpr hat, ENNReal.inv_ne_top.mpr ha0⟩
  apply Representation.IntertwiningMap.ext
  apply LinearMap.ext
  intro v
  change I₀ (J₂ v) = 0
  have h := comp_regularized_simple_eq_zero_aux hϖ hn H c hA hσ hrat hweyl hP hμ₀ hI₀
    Measure.addHaar hF hν₂ hJ₂' v
  rw [Representation.IntertwiningMap.smul_apply, map_smul] at h
  exact (smul_eq_zero.mp h).resolve_left hr

include hϖ in
/-- Kazhdan–Patterson, proof of Theorem I.2.9: at an exceptional character `P`, the kernel of
the longest standard integral is contained in the kernel of no other absolutely convergent
standard integral. For `w ≠ w₀` choose a simple `s` with `ℓ(ws) = ℓ(w) + 1`; the image of the
pole-cleared simple operator `V(P^s) → V(P)` lies in the kernel of the longest integral, but
not in the kernel of the integral along `w`. -/
theorem HasKPIntertwiningIntegral.not_ker_le_of_ne_revPerm
    (hrat : KPIntertwiningRationalityAtCover (σ := σ) (D := D) (ε := ε) hn H c hA hσ)
    (hweyl : KPNormalizedWeylIntertwiningAtCover (σ := σ) (D := D) (ε := ε) hn H c hA hσ)
    {P : KPPrincipalSeriesCharacter σ D ε}
    (hP : IsKPExceptionalCharacter σ H c hA hσ P.centralCharacter)
    {g₀ : σ.Extension} {h₀ : projection σ g₀ = permutation (s + 1) F Fin.revPerm}
    {μ₀ : @Measure (kpIntertwiningSubgroup σ D hn g₀) (kpIntertwiningBorel σ D hn g₀)}
    (hμ₀ : letI := D.topology; letI := kpIntertwiningBorel σ D hn g₀; μ₀.IsHaarMeasure)
    {I₀ : KPPrincipalSeriesIntertwiner hn P (P.weylTwist h₀)}
    (hI₀ : HasKPIntertwiningIntegral hn P h₀ μ₀ I₀)
    {w : Equiv.Perm (Fin (s + 1))} (hw : w ≠ Fin.revPerm) {g : σ.Extension}
    {hg : projection σ g = permutation (s + 1) F w}
    {μ : @Measure (kpIntertwiningSubgroup σ D hn g) (kpIntertwiningBorel σ D hn g)}
    (hμ : letI := D.topology; letI := kpIntertwiningBorel σ D hn g; μ.IsHaarMeasure)
    {I : KPPrincipalSeriesIntertwiner hn P (P.weylTwist hg)}
    (hI : HasKPIntertwiningIntegral hn P hg μ I) :
    ¬ I₀.ker ≤ I.ker := by
  classical
  let : TopologicalSpace σ.Extension := D.topology
  let : MeasurableSpace F := borel F
  let : BorelSpace F := ⟨rfl⟩
  have hπ := ord_eq_one_of_isUniformizingElement hϖ
  obtain ⟨i, hi⟩ := exists_castSucc_lt_succ_of_ne_revPerm hw
  obtain ⟨g₁, hg₁⟩ := NormalizedTwoCocycle.Extension.projection_surjective σ
    (permutation (s + 1) F (simpleSwap i))
  have h₂ : projection σ g₁⁻¹ = permutation (s + 1) F (simpleSwap i) := by
    rw [map_inv, hg₁, ← map_inv]
    rfl
  have e : (P.weylTwist hg₁).weylTwist h₂ = P := P.weylTwist_simple_inverse hg₁
  have hF : (Measure.addHaar : Measure F).IsAddHaarMeasure := inferInstance
  obtain ⟨ν₂, hν₂⟩ := exists_kpIntertwiningNormalizedHaarMeasure σ D hn Measure.addHaar hF
    (simpleSwap i) g₁⁻¹
  obtain ⟨R₂, hR₂⟩ := hrat (P.weylTwist hg₁) (simpleSwap i) g₁⁻¹ h₂ ϖ hϖ ν₂ hν₂.1
  have hJ₂ : IsKPRegularizedIntertwinerAt hϖ hn (P.weylTwist hg₁) H c hA hσ h₂ ν₂
      (kpUnramifiedIntertwinerAtOne hϖ hn (P.weylTwist hg₁) h₂ R₂) := ⟨R₂, hR₂, rfl⟩
  have hvan := HasKPIntertwiningIntegral.comp_regularized_simple_eq_zero hϖ hn H c hA hσ hrat hweyl
    hP e hμ₀ hI₀ hν₂.1 hJ₂
  have hlen : permutationInversionCount (s + 1) (w * simpleSwap i) =
      permutationInversionCount (s + 1) w + permutationInversionCount (s + 1) (simpleSwap i) := by
    have h1 : permutationInversionCount (s + 1) (w * simpleSwap i * simpleSwap i) + 1 =
        permutationInversionCount (s + 1) (w * simpleSwap i) :=
      GeneralLinear.permutationInversionCount_mul_simpleReflection (w := w * simpleSwap i)
        (k := i.castSucc) (k' := i.succ) rfl (by
          simp only [simpleSwap, Equiv.Perm.mul_apply, Equiv.swap_apply_left,
            Equiv.swap_apply_right]
          exact hi)
    have h2 : permutationInversionCount (s + 1) (simpleSwap i) = 1 :=
      GeneralLinear.permutationInversionCount_simpleReflection (k := i.castSucc) (k' := i.succ) rfl
    rw [mul_assoc, show simpleSwap i * simpleSwap i = 1 from Equiv.swap_mul_self _ _,
      mul_one] at h1
    omega
  have hE : kpIntertwiningRegularizingFactor ϖ (simpleSwap i)
      (kpRootPowerCharacter σ H c n hA hσ (P.weylTwist hg₁).centralCharacter) ≠ 0 :=
    kpIntertwiningRegularizingFactor_kpWeylTwist_ne_zero_of_isKPExceptionalCharacter σ H c hA hσ _
      hP hg₁ hπ (simpleSwap i)
  have hne := HasKPIntertwiningIntegral.comp_regularized_ne_zero hϖ hn H c hA hσ hlen e hμ hν₂.1
    hI hJ₂ hE
  intro hle
  apply hne
  apply Representation.IntertwiningMap.ext
  apply LinearMap.ext
  intro v
  have h0 := hle ((Representation.IntertwiningMap.mem_ker _ _ _ _).mpr
    (congrArg (fun T => T v) hvan))
  exact (Representation.IntertwiningMap.mem_ker _ _ _ _).mp h0

end Regularized

section Kernels

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {s n : ℕ} {σ : CentralTwoCocycle (GeneralLinear (s + 1) F) (rootsOfUnity n F)}
  {D : LocalSplitData (projection σ)} {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)}
  (hn : (n : F) ≠ 0)
  (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ) (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)
  (hσ : ∀ t v : Fin (s + 1) → Fˣ, σ (diagonalUnits t, diagonalUnits v) = torusPairing H c t v)

/-- At a Weyl pullback `P^v` of an exceptional character, the root character of a pair `(a, b)`
has absolute value less than one at an order-one element when `v⁻¹ a < v⁻¹ b`. -/
theorem norm_kpRootPowerCharacter_weylTwist_lt_one {P : KPPrincipalSeriesCharacter σ D ε}
    (hP : IsKPExceptionalCharacter σ H c hA hσ P.centralCharacter)
    {v : Equiv.Perm (Fin (s + 1))} {g : σ.Extension}
    (hg : projection σ g = permutation (s + 1) F v)
    {π : Fˣ} (hπ : FML.ord F (π : F) = 1) {a b : Fin (s + 1)} (hab : v.symm a < v.symm b) :
    ‖(kpRootPowerCharacter σ H c n hA hσ (P.weylTwist hg).centralCharacter a b π : ℂ)‖ < 1 := by
  change ‖(kpRootPowerCharacter σ H c n hA hσ (kpWeylTwist σ hg P.centralCharacter) a b π : ℂ)‖ < 1
  rw [kpRootPowerCharacter_kpWeylTwist_of_isKPExceptionalCharacter σ H c hA hσ _ hP hg,
    norm_kpAbsoluteValueCharacter_zpow_apply_of_ord_one hπ]
  apply zpow_lt_one_of_neg₀ (by exact_mod_cast LocalField.residueCardinality_gt_one F)
  have : (v.symm a).val < (v.symm b).val := hab
  omega

/-- Kazhdan–Patterson, proof of Theorem I.2.9: at an exceptional character `P`, the kernel of
every absolutely convergent standard integral is contained in the kernel of the longest one.
The longest integral factors through the integral along `w` as `w₀ = (w₀ w⁻¹) w`. -/
theorem HasKPIntertwiningIntegral.ker_le_ker_revPerm {P : KPPrincipalSeriesCharacter σ D ε}
    (hP : IsKPExceptionalCharacter σ H c hA hσ P.centralCharacter)
    {g₀ : σ.Extension} {h₀ : projection σ g₀ = permutation (s + 1) F Fin.revPerm}
    {μ₀ : @Measure (kpIntertwiningSubgroup σ D hn g₀) (kpIntertwiningBorel σ D hn g₀)}
    (hμ₀ : letI := D.topology; letI := kpIntertwiningBorel σ D hn g₀; μ₀.IsHaarMeasure)
    {I₀ : KPPrincipalSeriesIntertwiner hn P (P.weylTwist h₀)}
    (hI₀ : HasKPIntertwiningIntegral hn P h₀ μ₀ I₀)
    {w : Equiv.Perm (Fin (s + 1))} {g : σ.Extension}
    {hg : projection σ g = permutation (s + 1) F w}
    {μ : @Measure (kpIntertwiningSubgroup σ D hn g) (kpIntertwiningBorel σ D hn g)}
    (hμ : letI := D.topology; letI := kpIntertwiningBorel σ D hn g; μ.IsHaarMeasure)
    {I : KPPrincipalSeriesIntertwiner hn P (P.weylTwist hg)}
    (hI : HasKPIntertwiningIntegral hn P hg μ I) :
    I.ker ≤ I₀.ker := by
  classical
  let : TopologicalSpace σ.Extension := D.topology
  let : MeasurableSpace F := borel F
  let : BorelSpace F := ⟨rfl⟩
  have hF : (Measure.addHaar : Measure F).IsAddHaarMeasure := inferInstance
  let π : Fˣ := Units.mk0 (LocalField.uniformizer F) (LocalField.uniformizer_ne_zero F)
  have hπ : FML.ord F (π : F) = 1 := LocalField.ord_uniformizer F
  -- The integral along `g` for a normalized measure.
  obtain ⟨ν, hν⟩ := exists_kpIntertwiningNormalizedHaarMeasure σ D hn Measure.addHaar hF w g
  obtain ⟨Iν, hIν⟩ := kpIntertwiningConvergenceAtCover σ H c hn hA hσ D ε P w g hg π hπ
    (fun a b hab _ =>
      norm_kpRootPowerCharacter_lt_one_of_isKPExceptionalCharacter σ H c hA hσ _ hP hπ hab)
    ν hν.1
  have hker := HasKPIntertwiningIntegral.ker_eq hn hμ hν.1 hI hIν rfl
  -- The complementary integral along `g₀ g⁻¹` at `P^w`.
  have hg' : projection σ (g₀ * g⁻¹) = permutation (s + 1) F (Fin.revPerm * w⁻¹) := by
    rw [map_mul (projection σ), map_inv (projection σ), h₀, hg, map_mul (permutation (s + 1) F),
      map_inv (permutation (s + 1) F)]
  obtain ⟨ν', hν'⟩ := exists_kpIntertwiningNormalizedHaarMeasure σ D hn Measure.addHaar hF
    (Fin.revPerm * w⁻¹) (g₀ * g⁻¹)
  obtain ⟨I', hI'⟩ := kpIntertwiningConvergenceAtCover σ H c hn hA hσ D ε (P.weylTwist hg)
    (Fin.revPerm * w⁻¹) (g₀ * g⁻¹) hg' π hπ
    (fun a b _ hab => norm_kpRootPowerCharacter_weylTwist_lt_one H c hA hσ hP hg hπ (by
      simpa only [Equiv.Perm.mul_apply, Fin.revPerm_apply, Fin.rev_lt_rev,
        Equiv.Perm.inv_def] using hab))
    ν' hν'.1
  have hlen : permutationInversionCount (s + 1) (Fin.revPerm * w⁻¹ * w) =
      permutationInversionCount (s + 1) (Fin.revPerm * w⁻¹) +
        permutationInversionCount (s + 1) w := by
    have h := permutationInversionCount_revPerm_mul_add w⁻¹
    rw [GeneralLinear.permutationInversionCount_inv] at h
    rw [inv_mul_cancel_right]
    omega
  obtain ⟨ν₀', hν₀'⟩ := exists_kpIntertwiningNormalizedHaarMeasure σ D hn Measure.addHaar hF
    (Fin.revPerm * w⁻¹ * w) (g₀ * g⁻¹ * g)
  have hcomp := kpIntertwiningComposition F (s + 1) n σ D hn ε P (Fin.revPerm * w⁻¹) w
    (g₀ * g⁻¹) g hg' hg hlen Measure.addHaar hF ν' ν ν₀' hν' hν hν₀' Iν I' hIν hI'
  have hker₀ := HasKPIntertwiningIntegral.ker_eq hn hμ₀ hν₀'.1 hI₀ hcomp
    (inv_mul_cancel_right g₀ g).symm
  intro v hv
  rw [hker, Representation.IntertwiningMap.mem_ker] at hv
  rw [hker₀, Representation.IntertwiningMap.mem_ker, Representation.IntertwiningMap.comp_apply, hv,
    map_zero]

end Kernels

end Langlands.KazhdanPatterson
