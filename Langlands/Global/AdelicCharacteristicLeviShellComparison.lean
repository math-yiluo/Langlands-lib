import Langlands.Global.AdelicCharacteristicCorootShellIntegral

/-! # Comparing a characteristic shell integral with a Levi-level model

The module `Langlands.Global.AdelicCharacteristicCorootShellIntegral` writes the integral of a
radical-invariant function over the lifted characteristic shell of a standard parabolic as a
positive scalar times an iterated integral over the compact, the split shell in coroot
coordinates and the intrinsic Levi height region. This module proves that the inner Levi
integrals are integrable in the split and compact variables, and that a pointwise bound for the
inner Levi integrals minus a model function integrates to a bound for the shell integral minus
the integrated model, with the volume of the split shell bounded polynomially in the increment.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory Set
open scoped CategoryTheory.MonObj ENNReal NNReal

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4000

namespace Langlands.Global.StandardParabolicFamily

open GroupScheme GroupScheme.RealTorusSpace AdelicGroupPoints AdelicSubgroupPoints PositiveRealTorus
  AdelicGroupPoints.ParabolicIwasawaMeasure AdelicSiegelFactors ArthurTruncation

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  (fam : StandardParabolicFamily F G) (J : StandardIndex F G fam.i fam.ν)
  {K : Subgroup (AdelicGroupPoints F G)} (hK : IsIwasawaCompact (fam.p fam.bot) K)
  (C : CompactFactors F G (Standard.unipotentScheme fam.i fam.ν ∅)
    (Standard.leviScheme fam.i fam.ν ∅))

local notation "M" => fam.M J
local notation "T" => fam.T
local notation "Δ" => simpleRelativeRoots fam.i fam.ν
local notation "B" => relativePositiveSubgroup (fam.l J ≫ fam.p J) (fam.a J)
local notation "X" => (fam.relativeSimpleRoots J → ℝ)
local notation "e" => fam.relativeSplitCoordinatesEquiv J
local notation "Γ" => parabolicRationalNormOneSubgroup (F := F) (fam.p J)
local notation "Q" => LeftCosetSpace Γ
local notation "dQ" => LeftCosetSpace.haarQuotientMeasure Γ
  (isDiscrete_parabolicRationalNormOneSubgroup (fam.p J))
local notation "rad" => SubgroupFunctor.range (fam.iU J ≫ fam.p J)
local notation "N" => adelicPoints F G rad
local notation "M₁" => normOneSubgroup F M
local notation "ΓN" => AdelicSubgroupPoints.rationalSubgroup F G rad
local notation "ΓM" => rationalNormOneSubgroup F M
local notation "DN" => LeftCosetSpace.fundamentalDomain ΓN
  (AdelicSubgroupPoints.isDiscrete_rationalSubgroup F G rad)
local notation "DM" => LeftCosetSpace.fundamentalDomain ΓM (isDiscrete_rationalNormOneSubgroup F M)
local notation "qM" => LeftCosetSpace.mk ΓM
local notation "ψ" => fam.characteristicShellCoordinates J hK
local notation "δ" => relativePositiveDensity (fam.p J) (fam.l J) (fam.a J)
local notation "dn" => normalizedHaarMeasure F G rad
local notation "dM" => normOneRationalQuotientHaarMeasure F M
local notation "dk" => compactHaarProbability F G K hK.isCompact
set_option quotPrecheck false in
local notation "KM" => K.comap (map F M G (fam.l J ≫ fam.p J)).toMonoidHom
local notation "sq" => fun b : B => fam.halfModulus J (fam.relativeParabolicSplitPoint J b) ^ 2
local notation "Lreg[" T₀ "," Tp "]" => fam.characteristicLeviHeightRegion J hK T₀ Tp
local notation "Bshell[" Tp "," S "]" => fam.characteristicSplitHeightRegion J hK Tp S
local notation "Xshell[" Tp "," S "]" => fam.characteristicCorootSplitShell J Tp S

private theorem measurable_relativePositiveDensity_levi : Measurable (δ : B → ℝ≥0∞) :=
  ENNReal.measurable_ofReal.comp ((continuous_inverseModulus (fam.l J)).measurable.comp
    ((positivePointMap F M (fam.A J) (fam.a J)).continuous.measurable.comp measurable_subtype_coe))

set_option maxHeartbeats 1600000 in
/-- One compact slice of the fixed-measure Fubini formula: integrability of the slice gives
integrability of the inner Levi integrals on the split shell and identifies the slice integral. -/
private theorem characteristicShell_slice (dn' : Measure N) (da : Measure B) [SFinite dn']
    [SigmaFinite da] (h₁ : dn' univ = 1) (T₀ Tp S : V T) (f : Q → ℂ) (hf : Measurable f)
    (hinv : ∀ (n : N) (b : B) (m : M₁) (k : K),
      f (ψ ((n, (b, m)), k)) = f (ψ ((1, (b, m)), k))) (k : K)
    (hk : Integrable (fun y => f (ψ (y, k)))
      (dn'.prod (((da.withDensity δ).restrict (Bshell[Tp,S])).prod
        (((Measure.haar : Measure M₁).restrict DM).restrict (qM ⁻¹' Lreg[T₀,Tp]))))) :
    IntegrableOn (fun b => ∫ m in Lreg[T₀,Tp],
        fam.normalizedCharacteristicShellLeviFunction J hK f b k m ∂dM) (Bshell[Tp,S]) da ∧
      (∫ y, f (ψ (y, k)) ∂(dn'.prod (((da.withDensity δ).restrict (Bshell[Tp,S])).prod
          (((Measure.haar : Measure M₁).restrict DM).restrict (qM ⁻¹' Lreg[T₀,Tp]))))) =
        ∫ b in Bshell[Tp,S], ∫ m in Lreg[T₀,Tp],
          fam.normalizedCharacteristicShellLeviFunction J hK f b k m ∂dM ∂da := by
  let L := Lreg[T₀,Tp]
  let Xs := Bshell[Tp,S]
  let dm' := ((Measure.haar : Measure M₁).restrict DM).restrict (qM ⁻¹' L)
  let da' := (da.withDensity δ).restrict Xs
  let F' (b : B) (m : M₁) := f (ψ ((1, (b, m)), k))
  let Lb (b : B) := ∫ m in L, fam.normalizedCharacteristicShellLeviFunction J hK f b k m ∂dM
  have hquot : MeasurePreserving qM dm' ((dM).restrict L) :=
    (LeftCosetSpace.measurePreserving_mk ΓM Measure.haar DM).restrict_preimage
      (fam.measurableSet_characteristicLeviHeightRegion J hK T₀ Tp)
  have hconst (b : B) (m : M₁) : (∫ n, f (ψ ((n, (b, m)), k)) ∂dn') = F' b m := by
    simp only [hinv, integral_const, measureReal_def, h₁, ENNReal.toReal_one, one_smul, F']
  have hF : Integrable (fun y : B × M₁ => F' y.1 y.2) (da'.prod dm') :=
    hk.integral_prod_right.congr (Filter.Eventually.of_forall fun y => hconst y.1 y.2)
  have hslice (b : B) :
      (∫ m, F' b m ∂dm') = ∫ q in L, f (fam.characteristicShellLeviCoordinates J hK b k q) ∂dM := by
    have hmeas : AEStronglyMeasurable (f ∘ fam.characteristicShellLeviCoordinates J hK b k)
        (Measure.map qM dm') :=
      (hf.comp (fam.measurable_characteristicShellLeviCoordinates J hK b k)).aestronglyMeasurable
    simpa only [hquot.map_eq, Function.comp_def, characteristicShellLeviCoordinates_mk, F'] using
      (integral_map hquot.measurable.aemeasurable hmeas).symm
  have hnorm (b : B) :
      (∫ q in L, f (fam.characteristicShellLeviCoordinates J hK b k q) ∂dM) = sq b * Lb b := by
    have hs : sq b ≠ 0 := pow_ne_zero _ (parameterPower_ne_zero _ _)
    simp only [Lb, normalizedCharacteristicShellLeviFunction, integral_const_mul, ← mul_assoc,
      mul_inv_cancel₀ hs, one_mul]
  have hint : Integrable (fun b => sq b * Lb b) da' :=
    hF.integral_prod_left.congr (Filter.Eventually.of_forall fun b => (hslice b).trans (hnorm b))
  refine ⟨?_, ?_⟩
  · have hda' : da' = (da.restrict Xs).withDensity δ := restrict_withDensity' Xs δ
    rw [hda', integrable_withDensity_iff_integrable_smul'
      (fam.measurable_relativePositiveDensity_levi J)
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)] at hint
    refine hint.congr (Filter.Eventually.of_forall fun b => ?_)
    have hs : sq b ≠ 0 := pow_ne_zero _ (parameterPower_ne_zero _ _)
    change (δ b).toReal • (sq b * Lb b) = Lb b
    rw [Complex.real_smul, fam.relativePositiveDensity_toReal J, ← mul_assoc, inv_mul_cancel₀ hs,
      one_mul]
  · rw [integral_prod_symm _ hk]
    simp_rw [hconst]
    rw [integral_prod _ hF]
    simp_rw [hslice, hnorm]
    exact fam.integral_relativePositiveDensity_cancel J da Xs Lb

set_option maxHeartbeats 1600000 in
/-- **Integrability of the inner Levi integrals** for a prescribed split measure with the rational
parabolic quotient formula: for almost every compact point the Levi integrals are integrable on
the split shell, and their split integrals are integrable over the compact. -/
theorem characteristicShellIntegrable_fixedMeasure (dn₀ : Measure N) (da : Measure B)
    [dn₀.IsHaarMeasure] [SigmaFinite da] (hm₁ : dn₀ DN = 1)
    (hμ : MeasurePreserving ψ (fam.characteristicShellCoordinateMeasure J hK dn₀ da) dQ)
    (hKM : IsMaximalCompactSubgroup F M KM) (hcov : IsRationalCovering C)
    (T₀ Tp S : V T) (hcut : ∀ α ∈ Δ, 0 ≤ eval T α (Tp - T₀)) (hS : ∀ α ∈ J.val, 0 ≤ eval T α S)
    (f : Q → ℂ) (hf : Measurable f)
    (hI : IntegrableOn f (fam.presentedCharacteristicShellLift J hK C T₀ Tp S) dQ)
    (hinv : ∀ (n : N) (b : B) (m : M₁) (k : K),
      f (ψ ((n, (b, m)), k)) = f (ψ ((1, (b, m)), k))) :
    (∀ᵐ k ∂dk, IntegrableOn (fun b => ∫ m in Lreg[T₀,Tp],
        fam.normalizedCharacteristicShellLeviFunction J hK f b k m ∂dM) (Bshell[Tp,S]) da) ∧
      Integrable (fun k => ∫ b in Bshell[Tp,S], ∫ m in Lreg[T₀,Tp],
        fam.normalizedCharacteristicShellLeviFunction J hK f b k m ∂dM ∂da) dk := by
  let dn' := dn₀.restrict DN
  have h₁ : dn' univ = 1 := (Measure.restrict_apply_univ _).trans hm₁
  have hψ := fam.characteristicRelativeProductMeasure_preserving_lift_of_measure J hK C
    hKM hcov dn₀ da hμ T₀ Tp S hcut hS
  have hI' : Integrable (f ∘ ψ) (fam.characteristicRelativeProductMeasure J hK dn₀ da T₀ Tp S) :=
    hψ.integrable_comp_of_integrable hI
  change Integrable (f ∘ ψ) ((dn'.prod (((da.withDensity δ).restrict (Bshell[Tp,S])).prod
    (((Measure.haar : Measure M₁).restrict DM).restrict (qM ⁻¹' Lreg[T₀,Tp])))).prod dk) at hI'
  have hslices := hI'.prod_left_ae
  refine ⟨hslices.mono fun k hk =>
    (fam.characteristicShell_slice J hK dn' da h₁ T₀ Tp S f hf hinv k hk).1, ?_⟩
  refine hI'.integral_prod_right.congr ?_
  filter_upwards [hslices] with k hk
  exact (fam.characteristicShell_slice J hK dn' da h₁ T₀ Tp S f hf hinv k hk).2

/-- **Integrability of the inner Levi integrals in coroot coordinates.** For an integrable
radical-invariant function on the lifted characteristic shell, the inner Levi integrals of the
normalized function are integrable on the split shell in coroot coordinates for almost every
compact point, and their split integrals are integrable over the compact. -/
def CharacteristicCorootShellIntegrableStatement : Prop :=
  IsMaximalCompactSubgroup F M KM → IsRationalCovering C →
    ∀ T₀ Tp S : V T, (∀ α ∈ Δ, 0 ≤ eval T α (Tp - T₀)) → (∀ α ∈ J.val, 0 ≤ eval T α S) →
      ∀ f : Q → ℂ, Measurable f →
        IntegrableOn f (fam.presentedCharacteristicShellLift J hK C T₀ Tp S) dQ →
        (∀ (n : N) (b : B) (m : M₁) (k : K),
          f (ψ ((n, (b, m)), k)) = f (ψ ((1, (b, m)), k))) →
        (∀ᵐ k ∂dk, IntegrableOn (fun x => ∫ m in Lreg[T₀,Tp],
            fam.normalizedCharacteristicShellLeviFunction J hK f ((e).symm x) k m ∂dM)
          (Xshell[Tp,S])) ∧
        Integrable (fun k => ∫ x in Xshell[Tp,S], ∫ m in Lreg[T₀,Tp],
            fam.normalizedCharacteristicShellLeviFunction J hK f ((e).symm x) k m ∂dM) dk

set_option maxHeartbeats 2600000 in
theorem characteristicCorootShellIntegrable :
    fam.CharacteristicCorootShellIntegrableStatement J hK C := by
  intro hKM hcov T₀ Tp S hcut hS f hf hI hinv
  obtain ⟨da, _, hsf, c, hc, hchart, -, hquotient⟩ := fam.relativeCorootIwasawaMeasure J hK
  let : SigmaFinite da := hsf
  let : IsClosed (N : Set (AdelicGroupPoints F G)) :=
    isClosed_adelicPoints_range F G (fam.iU J ≫ fam.p J)
  let : CompactSpace (AdelicSubgroupPoints.RationalQuotient F G rad) :=
    fam.compactSpace_radicalRationalQuotient J
  let : (dn).IsHaarMeasure := isHaarMeasure_normalizedHaarMeasure rad
  obtain ⟨hin, hout⟩ := fam.characteristicShellIntegrable_fixedMeasure J hK C dn da
    (normalizedHaarMeasure_fundamentalDomain rad) hquotient hKM hcov T₀ Tp S hcut hS f hf hI hinv
  have hfinite := (standardLeviCentralDirections.1 F G fam.connectedReductive T fam.i
    fam.maximalSplit fam.ν fam.generic J.val J.property).2.1
  let : Module.Finite ℝ (V T) := hfinite
  let : Module.Free ℝ (V T) := Module.Free.of_divisionRing ℝ (V T)
  let eT := (Module.finBasis ℝ (V T)).equivFun
  have hb := (fam.characteristicSplitVolume J hK eT).1 Tp S
  have hchart' : MeasurePreserving (e).symm ((c : ℝ≥0∞) • (volume : Measure X)) da := hchart
  have hres := hchart'.restrict_preimage hb
  rw [fam.relativeSplitCoordinatesEquiv_symm_preimage_shell J hK Tp S, Measure.restrict_smul] at hres
  have hc0 : (c : ℝ≥0∞) ≠ 0 := by exact_mod_cast hc.ne'
  let Fk (k : K) (b : B) := ∫ m in Lreg[T₀,Tp],
    fam.normalizedCharacteristicShellLeviFunction J hK f b k m ∂dM
  have hcomp (k : K) : IntegrableOn (Fk k) (Bshell[Tp,S]) da ↔
      IntegrableOn (fun x => Fk k ((e).symm x)) (Xshell[Tp,S]) := by
    rw [IntegrableOn, ← hres.integrable_comp_emb (e).symm.toMeasurableEquiv.measurableEmbedding,
      IntegrableOn, integrable_smul_measure hc0 ENNReal.coe_ne_top]
    rfl
  have hint (k : K) : (∫ b in Bshell[Tp,S], Fk k b ∂da) =
      (c : ℂ) * ∫ x in Xshell[Tp,S], Fk k ((e).symm x) := by
    rw [← hres.integral_comp (e).symm.toMeasurableEquiv.measurableEmbedding (Fk k),
      integral_smul_measure, ENNReal.coe_toReal, Complex.real_smul]
  refine ⟨hin.mono fun k hk => (hcomp k).mp hk, ?_⟩
  refine (hout.const_mul ((c : ℂ)⁻¹)).congr (Filter.Eventually.of_forall fun k => ?_)
  have hc' : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  change (c : ℂ)⁻¹ * (∫ b in Bshell[Tp,S], Fk k b ∂da) = ∫ x in Xshell[Tp,S], Fk k ((e).symm x)
  rw [hint k, ← mul_assoc, inv_mul_cancel₀ hc', one_mul]

/-- **Comparison of a characteristic shell integral with a Levi-level model.** There is a
positive scalar `c`, pinned by the coroot measure normalization of `G(𝔸)¹`, such that the split
shells in coroot coordinates have finite volume bounded by `V₀ (A (1 + ‖eT S‖))^r` (`r` the
number of simple roots outside `J`), and such that for every integrable radical-invariant
function on the lifted characteristic shell and every model `ω` of its inner Levi integrals, a
uniform pointwise bound `D` for the inner Levi integrals minus `ω` gives the bound
`c · V₀ (A (1 + ‖eT S‖))^r · D` for the shell integral minus `c` times the integrated model. -/
def CharacteristicLeviShellComparisonStatement {d : ℕ} (eT : V T ≃ₗ[ℝ] (Fin d → ℝ)) : Prop :=
  ∃ c : ℝ≥0, 0 < c ∧
    MeasurePreserving (fam.relativeCorootGroupCoordinates J hK)
      ((c : ℝ≥0∞) • fam.relativeCorootGroupMeasure J hK)
      (Measure.haar : Measure (normOneSubgroup F G)) ∧
    ∃ A > (0 : ℝ), ∃ V₀ > (0 : ℝ),
      (∀ Tp S : V T, volume (Xshell[Tp,S]) < ⊤ ∧
        volume.real (Xshell[Tp,S]) ≤
          V₀ * (A * (1 + ‖eT S‖)) ^ Fintype.card (fam.relativeSimpleRoots J)) ∧
      (IsMaximalCompactSubgroup F M KM → IsRationalCovering C →
        ∀ T₀ Tp S : V T, (∀ α ∈ Δ, 0 ≤ eval T α (Tp - T₀)) → (∀ α ∈ J.val, 0 ≤ eval T α S) →
          ∀ f : Q → ℂ, Measurable f →
            IntegrableOn f (fam.presentedCharacteristicShellLift J hK C T₀ Tp S) dQ →
            (∀ (n : N) (b : B) (m : M₁) (k : K),
              f (ψ ((n, (b, m)), k)) = f (ψ ((1, (b, m)), k))) →
            ∀ (ω : X → K → ℂ) (D : ℝ), 0 ≤ D →
              (∀ᵐ k ∂dk, IntegrableOn (fun x => ω x k) (Xshell[Tp,S])) →
              Integrable (fun k => ∫ x in Xshell[Tp,S], ω x k) dk →
              (∀ x ∈ Xshell[Tp,S], ∀ k : K, ‖(∫ m in Lreg[T₀,Tp],
                  fam.normalizedCharacteristicShellLeviFunction J hK f ((e).symm x) k m ∂dM) -
                    ω x k‖ ≤ D) →
              ‖(∫ q in fam.presentedCharacteristicShellLift J hK C T₀ Tp S, f q ∂dQ) -
                  (c : ℂ) * ∫ k, (∫ x in Xshell[Tp,S], ω x k) ∂dk‖ ≤
                (c : ℝ) * (V₀ * (A * (1 + ‖eT S‖)) ^ Fintype.card (fam.relativeSimpleRoots J)) *
                  D)

set_option maxHeartbeats 2600000 in
theorem characteristicLeviShellComparison {d : ℕ} (eT : V T ≃ₗ[ℝ] (Fin d → ℝ)) :
    fam.CharacteristicLeviShellComparisonStatement J hK C eT := by
  obtain ⟨c, hc, hgroup, hmain⟩ := fam.characteristicCorootShellIntegral J hK C
  obtain ⟨da, hda, hsf, c', hc', hchart, -, -⟩ := fam.relativeCorootIwasawaMeasure J hK
  obtain ⟨hmeas, A, hA, hvol⟩ := fam.characteristicSplitVolume J hK eT
  obtain ⟨c₁, hc₁, hb⟩ := hvol da hda
  have hc'0 : (c' : ℝ≥0∞) ≠ 0 := by exact_mod_cast hc'.ne'
  have hc'pos : (0 : ℝ) < c' := hc'
  refine ⟨c, hc, hgroup, A, hA, (c₁ : ℝ) / c', div_pos hc₁ hc', ?_⟩
  have hvolume (Tp S : V T) : volume (Xshell[Tp,S]) < ⊤ ∧
      volume.real (Xshell[Tp,S]) ≤ (c₁ : ℝ) / c' *
        (A * (1 + ‖eT S‖)) ^ Fintype.card (fam.relativeSimpleRoots J) := by
    have hpre := hchart.measure_preimage (hmeas Tp S).nullMeasurableSet
    rw [fam.relativeSplitCoordinatesEquiv_symm_preimage_shell J hK Tp S, Measure.smul_apply,
      ENNReal.smul_def, smul_eq_mul] at hpre
    have hle := (hb Tp S).2
    rw [← hpre] at hle
    have hP : 0 ≤ (A * (1 + ‖eT S‖)) ^ Fintype.card (fam.relativeSimpleRoots J) :=
      pow_nonneg (mul_nonneg hA.le (by positivity)) _
    have hlt : (c' : ℝ≥0∞) * volume (Xshell[Tp,S]) < ⊤ :=
      hle.trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top ENNReal.ofReal_lt_top)
    have hfin : volume (Xshell[Tp,S]) < ⊤ := by
      by_contra h
      rw [not_lt, top_le_iff] at h
      rw [h, ENNReal.mul_top hc'0] at hlt
      exact lt_irrefl _ hlt
    refine ⟨hfin, ?_⟩
    have hreal := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top)
      hle
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.coe_toReal,
      ENNReal.toReal_ofReal hP] at hreal
    change (c' : ℝ) * volume.real (Xshell[Tp,S]) ≤ _ at hreal
    rw [div_mul_eq_mul_div, le_div_iff₀ hc'pos, mul_comm]
    exact hreal
  refine ⟨hvolume, fun hKM hcov T₀ Tp S hcut hS f hf hI hinv ω D hD hω hω' hbound => ?_⟩
  let : IsProbabilityMeasure dk := compactHaarProbability_isProbabilityMeasure F G K hK.isCompact
  let Lv (x : X) (k : K) : ℂ := ∫ m in Lreg[T₀,Tp],
    fam.normalizedCharacteristicShellLeviFunction J hK f ((e).symm x) k m ∂dM
  obtain ⟨hin, hout⟩ := fam.characteristicCorootShellIntegrable J hK C hKM hcov T₀ Tp S hcut hS f
    hf hI hinv
  have hid := hmain hKM hcov T₀ Tp S hcut hS f hf hI hinv
  obtain ⟨hfin, hV⟩ := hvolume Tp S
  set P := (A * (1 + ‖eT S‖)) ^ Fintype.card (fam.relativeSimpleRoots J) with hPdef
  have hdiff : (∫ q in fam.presentedCharacteristicShellLift J hK C T₀ Tp S, f q ∂dQ) -
      (c : ℂ) * ∫ k, (∫ x in Xshell[Tp,S], ω x k) ∂dk =
        (c : ℂ) * ∫ k, (∫ x in Xshell[Tp,S], (Lv x k - ω x k)) ∂dk := by
    rw [hid, ← mul_sub, ← integral_sub hout hω']
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [hin, hω] with k hk hk'
    exact (integral_sub hk hk').symm
  have hk (k : K) : ‖∫ x in Xshell[Tp,S], (Lv x k - ω x k)‖ ≤ D * ((c₁ : ℝ) / c' * P) :=
    (norm_setIntegral_le_of_norm_le_const hfin fun x hx => hbound x hx k).trans
      (mul_le_mul_of_nonneg_left hV hD)
  have hK' : ‖∫ k, (∫ x in Xshell[Tp,S], (Lv x k - ω x k)) ∂dk‖ ≤
      D * ((c₁ : ℝ) / c' * P) * (dk).real univ :=
    MeasureTheory.norm_integral_le_of_norm_le_const (Filter.Eventually.of_forall hk)
  rw [probReal_univ, mul_one] at hK'
  rw [hdiff, norm_mul, Complex.norm_of_nonneg (NNReal.coe_nonneg c)]
  calc (c : ℝ) * ‖∫ k, (∫ x in Xshell[Tp,S], (Lv x k - ω x k)) ∂dk‖
      ≤ (c : ℝ) * (D * ((c₁ : ℝ) / c' * P)) := mul_le_mul_of_nonneg_left hK' (NNReal.coe_nonneg c)
    _ = (c : ℝ) * ((c₁ : ℝ) / c' * P) * D := by ring

end Langlands.Global.StandardParabolicFamily
