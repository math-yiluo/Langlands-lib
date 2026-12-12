import Langlands.Representation.RealReductive.Bridge.HarrisNormOneRegularOrbitalStatement
import Langlands.Representation.RealReductive.Bridge.HarrisNormOneCompactDiagonalProof
import Langlands.Representation.RealReductive.Bridge.HarrisNormOneRegularityProof
import Langlands.Representation.RealReductive.Bridge.HarrisNormOneScopeProof
import Langlands.Representation.RealReductive.Bridge.HarrisNormOneStableOrbitalProof
import Langlands.BaseChange.TwistedOrbitalConjugation
import Langlands.Shimura.PEL.HarrisNonEllipticWittForm

/-! # Proof of the regular Harris stable orbital comparison -/

noncomputable section

open NumberField MeasureTheory MeasureTheory.Measure
open Langlands.BaseChange Langlands.QuotientIntegration Langlands.TraceFormula
open Langlands.Shimura Langlands.Shimura.KottwitzReal
open scoped Langlands.RealReductive

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.RealReductive.Bridge

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

universe u v w

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [NumberField.IsTotallyReal E]
  [Field F] [NumberField F] [NumberField.IsTotallyComplex F]
  [Algebra E F] [Algebra.IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

local notation "σ" => D.rationalInvolution
local notation "G" => AlgebraInvolution.Points σ ℝ
local notation "R" => harrisSimilitude D C
local notation "S" => harrisNormOneRealReductive D C

private theorem regularSemisimple_normalized {g : G} (h : IsRegularSemisimple D C g) :
    IsRegularSemisimple D C (normalized σ g).val := by
  have hn : 1 < n := D.rank_gt_one
  obtain ⟨r, hr⟩ : ∃ r : ℕ, n = r + 2 := ⟨n - 2, by omega⟩
  subst n
  exact isRegularSemisimple_normalized D C g h

private theorem isElliptic_of_normalized {g : G} (hν : 0 < (multiplier σ g : ℝ))
    (he : IsElliptic D C (normalized σ g).val) : IsElliptic D C g := by
  intro τ z hz
  let r : ℂˣ := Units.map Complex.ofRealHom.toMonoidHom (scale σ g)
  have hnorm : pointMatrices D C (normalized σ g).val τ = r⁻¹ • pointMatrices D C g τ := by
    rw [pointMatrices_normalized, Units.smul_def, Units.val_inv_eq_inv_val,
      RCLike.real_smul_eq_coe_smul (K := ℂ), RCLike.ofReal_inv (K := ℂ)]
    rfl
  have hzspec : z ∈ spectrum ℂ (pointMatrices D C g τ) :=
    Matrix.mem_spectrum_iff_isRoot_charpoly.mpr
      ((Polynomial.mem_roots (Matrix.charpoly_monic _).ne_zero).mp hz)
  have hs : r⁻¹ • z ∈ spectrum ℂ (pointMatrices D C (normalized σ g).val τ) := by
    rw [hnorm, spectrum.unit_smul_eq_smul]
    exact Set.mem_smul_set.mpr ⟨z, hzspec, rfl⟩
  have hroot := (Polynomial.mem_roots (Matrix.charpoly_monic _).ne_zero).mpr
    (Matrix.mem_spectrum_iff_isRoot_charpoly.mp hs)
  have h := he τ (r⁻¹ • z) hroot
  change Complex.normSq (((r⁻¹ : ℂˣ) : ℂ) * z) = _ at h
  rw [Complex.normSq_mul, Units.val_inv_eq_inv_val, Complex.normSq_inv,
    multiplier_normalized_eq_one D hν, Units.val_one] at h
  have hr : Complex.normSq (r : ℂ) = (multiplier σ g : ℝ) := by
    change Complex.normSq ((scale σ g : ℝ) : ℂ) = _
    rw [Complex.normSq_ofReal, ← pow_two]
    change (Real.sqrt |(multiplier σ g : ℝ)|) ^ 2 = _
    rw [Real.sq_sqrt (abs_nonneg _), abs_of_pos hν]
  rw [hr, inv_mul_eq_div, div_eq_iff (multiplier σ g).ne_zero, one_mul] at h
  exact h

private theorem exists_orbitalMeasureData_conj [Module.Finite ℚ A]
    {μ : Measure (S).zeroGroup} [IsHaarMeasure μ] {a b : (S).zeroGroup}
    (h : IsConj a b) (m : OrbitalMeasureData μ a) :
    ∃ m' : OrbitalMeasureData μ b, m'.centralizer Set.univ = m.centralizer Set.univ ∧
      ∀ f, orbitalIntegralOn m' f = orbitalIntegralOn m f := by
  obtain ⟨x, hx⟩ := isConj_iff.mp h
  have hconj : twistedConj (MonoidHom.id (S).zeroGroup) x⁻¹ a = b := by
    simpa only [twistedConj, MonoidHom.id_apply, inv_inv] using hx
  subst b
  let θ := MonoidHom.id (S).zeroGroup
  let eH := BaseChange.twistedCentralizerConj θ a x⁻¹
  let eQ := twistedOrbitQuotientConj θ a x⁻¹
  let := m.haar
  let := m.rightInvariant
  let : IsMulRightInvariant (Measure.map eH m.centralizer) :=
    isMulRightInvariant_map eH m.centralizer
  let m' : OrbitalMeasureData μ (twistedConj θ x⁻¹ a) :=
    { centralizer := Measure.map eH m.centralizer
      haar := eH.isHaarMeasure_map m.centralizer
      rightInvariant := isMulRightInvariant_map eH m.centralizer
      quotient := Measure.map eQ m.quotient
      compatible := isCompatible_map_twistedConj θ a x⁻¹ m.centralizer
        (Measure.map eH m.centralizer) μ rfl m.quotient m.compatible }
  refine ⟨m', ?_, fun f => (twistedOrbitalIntegral_map_conj θ a x⁻¹ m.quotient f).2⟩
  change (Measure.map eH m.centralizer) Set.univ = _
  have heH : Measurable eH := eH.continuous.measurable
  rw [Measure.map_apply heH MeasurableSet.univ, Set.preimage_univ]

set_option maxHeartbeats 800000 in
theorem harrisNormOneRegularOrbital : HarrisNormOneRegularOrbitalStatement D C := by
  classical
  let : Module.Finite ℚ A := D.finite_rat
  intro hRank μ hμ γ M hreg
  let : IsHaarMeasure μ := hμ
  let e := harrisNormOneSectionEquiv D C
  let ζ := normOneZeroGroupEquiv σ (D.realPositiveKottwitzHom C)
  let δ (i : Fin M.size) := normalized σ (M.representatives i)
  let : IsHaarMeasure (harrisNormOneMeasure D C μ) := e.isHaarMeasure_map μ
  obtain ⟨_, hconn, htop⟩ := harrisNormOneScopeStatement D C hRank
  obtain ⟨m, hmass, hsum⟩ := harrisNormOneStableOrbital D C μ γ M
  have hinv (i : Fin M.size) : KottwitzReal.IsStablyConjugate D γ (M.representatives i) :=
    M.inStableClass i
  have hregi (i : Fin M.size) : IsRegularSemisimple D C (M.representatives i) :=
    isRegularSemisimple_of_isStablyConjugate D C (hinv i) hreg
  have hregδ (i : Fin M.size) : IsRegularSemisimple D C (δ i).val :=
    regularSemisimple_normalized D C (hregi i)
  have hpos (i : Fin M.size) : 0 < (multiplier σ (M.representatives i) : ℝ) :=
    D.realMultiplier_positive C hRank (M.representatives i)
  constructor
  · intro hn χ f f₀ hf hvanish
    rw [hsum χ f f₀ hf, Finset.sum_eq_zero, mul_zero]
    intro i _
    have ⟨hSreg, hSell⟩ := harrisNormOneRegularity D C hconn (ζ (δ i)) (hregδ i)
    have hne : ¬ (S).IsEllipticRegular (e (δ i) : (R).zeroGroup) := by
      intro he
      exact hn ((isElliptic_iff_of_isStablyConjugate D C (hinv i)).mpr
        (isElliptic_of_normalized D C (hpos i) (hSell.mp he)))
    rw [hvanish (e (δ i)) hSreg hne (m i), mul_zero]
  intro he
  obtain ⟨d, j, k, hd, hdiag, hconj⟩ := harrisNormOneCompactDiagonal D C hRank μ γ M hreg he
  let k₀ (a : Fin n) : (S).zeroGroup := ⟨(k a).val, (S).maximalCompact_le_zeroGroup (k a).property⟩
  have hconj₀ (i : Fin M.size) : IsConj (e (δ i)) (k₀ (j i)) := by
    obtain ⟨x, hx⟩ := isConj_iff.mp (hconj i)
    exact isConj_iff.mpr ⟨⟨x, htop.symm ▸ Subgroup.mem_top x⟩, Subtype.ext hx⟩
  choose m' hmass' horb using fun i => exists_orbitalMeasureData_conj D C (hconj₀ i) (m i)
  refine ⟨d, j, k, m', hd, hdiag, ?_, ?_, ?_, ?_⟩
  · intro a
    obtain ⟨i, rfl⟩ := j.surjective a
    have hst : KottwitzReal.IsStablyConjugate D (δ i).val (k (j i)).val.val :=
      (AlgebraInvolution.pointsMap σ ((Algebra.ofId ℝ ℂ).restrictScalars ℚ)).map_isConj
        ((R).zeroGroup.subtype.map_isConj (hconj i))
    refine (harrisNormOneRegularity D C hconn _ ?_).2.mpr ?_
    · exact isRegularSemisimple_of_isStablyConjugate D C hst (hregδ i)
    · apply (isElliptic_iff_of_isStablyConjugate D C hst).mp
      intro τ z hz
      rw [multiplier_normalized_eq_one D (hpos i), Units.val_one]
      exact normSq_root_normalized_of_isElliptic D C
        ((isElliptic_iff_of_isStablyConjugate D C (hinv i)).mp he) hz
  · intro a
    obtain ⟨i, rfl⟩ := j.surjective a
    have hs := scale_eq_of_multiplier_eq D (multiplier_eq_of_isStablyConjugate D (hinv i))
    have h := (R).zeroGroup.subtype.map_isConj (hconj i)
    change IsConj (δ i).val (k (j i)).val.val at h
    obtain ⟨x, hx⟩ := isConj_iff.mp h
    apply (hinv i).trans
    apply (AlgebraInvolution.pointsMap σ ((Algebra.ofId ℝ ℂ).restrictScalars ℚ)).map_isConj
    refine isConj_iff.mpr ⟨x, ?_⟩
    rw [hs]
    conv_lhs => rw [← scalarPoint_mul_normalized σ (M.representatives i)]
    let c := scalarPoint σ (scale σ (M.representatives i))
    have hc : x * c = c * x :=
      Subgroup.mem_center_iff.mp (scalarCentral σ (scale σ (M.representatives i))).property x
    change x * (c * (δ i).val) * x⁻¹ = c * (k (j i)).val.val
    rw [← mul_assoc x c, hc, mul_assoc c, mul_assoc c, hx]
  · intro i
    rw [hmass' i, hmass i]
    exact harrisRegularEllipticCentralizerVolume D C μ hμ γ hreg he M i
  · intro χ f f₀ hf
    rw [hsum χ f f₀ hf]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [centralizerSign_eq_one_of_isRegularSemisimple D C (hregi i), one_mul, horb i]

end Langlands.RealReductive.Bridge
