import Langlands.Analysis.Local.QuotientMeasureEquiv
import Langlands.Analysis.Local.QuotientMeasureExistence
import Langlands.HarmonicAnalysis.Distribution.PrincipalOrbitIntegrals
import Langlands.HarmonicAnalysis.UnitConjugation.SubgroupLieSlicePrincipalAveraging
import Langlands.HarmonicAnalysis.UnitConjugation.SubgroupRegularOrbitalDensityStatement

/-! # Regular subgroup orbital vanishing on a Lie algebra slice -/

noncomputable section

namespace Langlands.HarmonicAnalysis.UnitConjugation

open Function MeasureTheory MeasureTheory.Measure QuotientIntegration Set _root_.Topology
open scoped NNReal

universe u v

section Slice

variable {F : Type u} [Field F] {A : Type v} [Ring A] [Algebra F A] [FiniteDimensional F A]
  [TopologicalSpace A] [IsTopologicalRing A] [T2Space A]
  [LocallyCompactSpace Aˣ] [SecondCountableTopology Aˣ]
  [MeasurableSpace Aˣ] [BorelSpace Aˣ]
  (B : Subalgebra F A) [IsTopologicalRing B]
  [LocallyCompactSpace Bˣ] [SecondCountableTopology Bˣ]
  [MeasurableSpace Bˣ] [BorelSpace Bˣ] (Γ : Subgroup Aˣ) [Γ.Normal] (U : Set B)
  [MeasurableSpace Γ] [BorelSpace Γ]
  [MeasurableSpace (sliceUnitSubgroup B Γ)] [BorelSpace (sliceUnitSubgroup B Γ)]

local notation "j" => Units.map B.val.toMonoidHom
local notation "L" => sliceUnitSubgroup B Γ
local notation "ΩΓ" => subgroupSliceSaturation B Γ U

/-- Vanishing of regular orbital integrals on the ambient subgroup orbits
transfers to the pullback subgroup under principal slice averaging. -/
theorem regularSubgroupOrbitalVanishing_of_principalSliceAveraging
    (hΓ : IsOpen (Γ : Set Aˣ)) (hU : IsClopen U) (hΩΓ : IsClopen ΩΓ)
    (hInv : ∀ g : Bˣ, ∀ x ∈ U, conjugationHomeomorph g x ∈ U)
    (hTransport : ∀ (g : Aˣ) (x y : B), x ∈ U → y ∈ U →
      conjugationHomeomorph g x.val = y.val → (g : A) ∈ B)
    (hReg : ∀ x ∈ U, x ∈ regularSet F B → x.val ∈ regularSet F A)
    (hConv : ∀ x ∈ regularSet F A,
      ∀ [MeasurableSpace (LeftQuotient (conjugationCentralizer x))]
        [BorelSpace (LeftQuotient (conjugationCentralizer x))]
        (ν : Measure (LeftQuotient (conjugationCentralizer x))) [IsFiniteMeasureOnCompacts ν],
        OrbitalIntegralConverges x ν)
    (μG : Measure Aˣ) [μG.IsHaarMeasure] [μG.IsMulRightInvariant] [μG.IsInvInvariant]
    (μΓ : Measure Γ) [μΓ.IsHaarMeasure] (hμΓ : μΓ = μG.comap Γ.subtype)
    (μL : Measure L) [μL.IsHaarMeasure]
    (P : SchwartzBruhat (Γ × U) →ₗ[ℂ] SchwartzBruhat ΩΓ)
    (hP : ∀ a (g : Γ) (y : U), P a (subgroupSliceConjugationToSaturation B Γ U (g, y)) =
      ∫ h, a (g * sliceUnitSubgroupHom B Γ h, conjugationHomeomorphOn U hInv h.val⁻¹ y) ∂μL)
    (a : SchwartzBruhat (Γ × U))
    (hVan : RegularSubgroupOrbitalVanishing F Γ (SchwartzBruhat.extendZero hΩΓ.2 (P a))) :
    RegularSubgroupOrbitalVanishing F L (SchwartzBruhat.extendZero hU.2
      (Distribution.partialApplyFst (Distribution.ofMeasure μΓ) a)) := by
  intro x hx _ _ μH _ μT _ _ νH hνH hconvH
  rw [subgroupOrbitalDistribution_apply]
  by_cases hxU : x ∈ U
  · let S := conjugationCentralizer x.val
    let T := conjugationCentralizer x
    have hS : IsClosed (S : Set Aˣ) := by
      change IsClosed {g : Aˣ | g ∈ conjugationCentralizer x.val}
      simp only [mem_conjugationCentralizer_iff]
      exact isClosed_eq (Units.continuous_val.mul continuous_const)
        (continuous_const.mul Units.continuous_val)
    have hT : IsClosed (T : Set Bˣ) := by
      change IsClosed {g : Bˣ | g ∈ conjugationCentralizer x}
      simp only [mem_conjugationCentralizer_iff]
      exact isClosed_eq (Units.continuous_val.mul continuous_const)
        (continuous_const.mul Units.continuous_val)
    let : LocallyCompactSpace S := hS.locallyCompactSpace
    let : SecondCountableTopology S := inferInstanceAs (SecondCountableTopology ↥(S : Set Aˣ))
    let : MeasurableSpace (LeftQuotient S) := borel _
    let : BorelSpace (LeftQuotient S) := ⟨rfl⟩
    let e := sliceConjugationCentralizerEquiv B x (fun g hg =>
      hTransport g x x hxU hxU (by
        rw [conjugationHomeomorph_eq_smul]
        exact (mem_conjugationCentralizer_iff_smul _ _).mp hg))
    let μS : Measure S := μT.map e
    let : μS.IsHaarMeasure := e.isHaarMeasure_map μT
    let : μS.IsMulRightInvariant := isMulRightInvariant_map e μT
    let : μS.Regular := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure μS
    have hMeasure : μS.map Subtype.val = μT.map (fun t : T => j t.val) :=
      Measure.map_map continuous_subtype_val.measurable e.continuous.measurable
    obtain ⟨νG, hνG⟩ := compatibleMeasureExists S hS μG μS
    obtain ⟨ρ, _, hρ, _⟩ := exists_continuous_isNormalizingFunction S hS μS
    let : νG.Regular := hνG.regular
    have hZero := hVan x.val (hReg x hxU hx) μG μS νG hνG (hConv x.val (hReg x hxU hx) νG)
    rw [subgroupOrbitalDistribution_apply] at hZero
    let y : U := ⟨x, hxU⟩
    let ξ : LeftQuotient T → U :=
      descend T (fun h => conjugationHomeomorphOn U hInv h⁻¹ y) (by
        intro t h
        have ht : conjugationHomeomorph t.val⁻¹ x = x := by
          rw [conjugationHomeomorph_eq_smul]
          exact (mem_conjugationCentralizer_iff_smul _ _).mp (T.inv_mem t.property)
        apply Subtype.ext
        change conjugationHomeomorph (t.val * h)⁻¹ x = conjugationHomeomorph h⁻¹ x
        rw [mul_inv_rev, conjugationHomeomorph_mul, ht])
    have hξ (b : SchwartzBruhat U) :
        orbitalIntegrand x (SchwartzBruhat.extendZero hU.2 b) = fun q => b (ξ q) := by
      funext q
      induction q using Quotient.inductionOn with
      | _ h =>
        rw [orbitalIntegrand_mk]
        have he : ((h⁻¹ : Bˣ) : B) * x * (h : B) =
            (conjugationHomeomorphOn U hInv h⁻¹ y).val := by simp [y]
        rw [he, SchwartzBruhat.extendZero_apply_subtype]
        rfl
    let ι : Γ × U → Aˣ × U := fun p => (p.1.val, p.2)
    have hι : IsOpenEmbedding ι := hΓ.isOpenEmbedding_subtypeVal.prodMap IsOpenEmbedding.id
    let eι := hι.isEmbedding.toHomeomorph
    let a' := SchwartzBruhat.extendZero hι.isOpen_range (Hecke.TestFunction.pullback eι.symm a)
    have ha' (g : Γ) (z : U) : a' (g.val, z) = a (g, z) := by
      change a' (eι (g, z)).val = _
      simp [a', SchwartzBruhat.extendZero_apply_subtype, Hecke.TestFunction.pullback_apply]
    have ha'₀ (g : Aˣ) (z : U) (hg : g ∉ Γ) : a' (g, z) = 0 := by
      apply SchwartzBruhat.extendZero_apply_of_not_mem
      rintro ⟨⟨k, _⟩, hk⟩
      have hkg : k.val = g := congrArg Prod.fst hk
      exact hg (hkg ▸ k.property)
    have hΓemb := hΓ.isOpenEmbedding_subtypeVal.measurableEmbedding
    have hPartial (z : U) : Distribution.partialApplyFst (Distribution.ofMeasure μG) a' z =
        Distribution.partialApplyFst (Distribution.ofMeasure μΓ) a z := by
      simp only [Distribution.partialApplyFst_apply, Distribution.ofMeasure_apply]
      change (∫ g, a' (g, z) ∂μG) = ∫ g : Γ, a (g, z) ∂μΓ
      rw [hμΓ, ← setIntegral_eq_integral_of_forall_compl_eq_zero (fun g hg => ha'₀ g z hg),
        ← Subtype.range_coe (s := (Γ : Set Aˣ)), ← hΓemb.map_comap, hΓemb.integral_map]
      simp only [ha']
      rfl
    let C := subgroupOrbitCell T L
    let D := leftQuotientMap T ⁻¹' C
    let E := subgroupOrbitCell S Γ
    have hL := isOpen_sliceUnitSubgroup B Γ hΓ
    let : (sliceUnitSubgroup B Γ).Normal := Subgroup.Normal.comap inferInstance j
    let : LocallyCompactSpace (sliceUnitSubgroup B Γ) := hL.locallyCompactSpace
    let : SecondCountableTopology (sliceUnitSubgroup B Γ) :=
      hL.isOpenEmbedding_subtypeVal.isEmbedding.secondCountableTopology
    have hC : MeasurableSet C := (isClopen_subgroupOrbitCell T L hL).2.measurableSet
    have hD : MeasurableSet D := continuous_quotient_mk'.measurable hC
    have hE : MeasurableSet E := (isClopen_subgroupOrbitCell S Γ hΓ).2.measurableSet
    let μL' := μH.comap (sliceUnitSubgroup B Γ).subtype
    let : μL'.IsHaarMeasure :=
      Measure.IsHaarMeasure.comap (mH := inferInstance) μH hL.isOpenEmbedding_subtypeVal
    let c : ℝ≥0 := haarScalarFactor μL' μL
    have hscale : μL' = c • μL := isMulLeftInvariant_eq_smul μL' μL
    let f := orbitalIntegrand x.val (SchwartzBruhat.extendZero hΩΓ.2 (P a))
    have hf : Measurable f := by
      unfold f orbitalIntegrand
      apply measurable_descend hS
      exact ((SchwartzBruhat.extendZero hΩΓ.2 (P a)).continuous.comp
        ((Units.continuous_coe_inv.mul continuous_const).mul Units.continuous_val)).measurable
    let I (g : Aˣ) (h : Bˣ) : ℂ := a' (g⁻¹ * j h, ξ (leftQuotientMap T h))
    have hRepresentative (g : Γ) :
        ((c : ℝ) : ℂ) * f (leftQuotientMap S g.val) = ∫ h in D, I g.val h ∂μH := by
      have hConj : ((g.val⁻¹ : Aˣ) : A) * x.val * (g.val : A) =
          (subgroupSliceConjugationToSaturation B Γ U (g⁻¹, y)).val := by simp [y]
      have hRestrict : (∫ h in D, I g.val h ∂μH) = ∫ h in (L : Set Bˣ), I g.val h ∂μH := by
        rw [← integral_indicator hD, ← integral_indicator hL.measurableSet]
        refine integral_congr_ae (Filter.Eventually.of_forall fun h => ?_)
        by_cases hh : h ∈ L
        · have hhD : h ∈ D := ⟨h, hh, rfl⟩
          rw [indicator_of_mem hhD, indicator_of_mem hh]
        · have hz : I g.val h = 0 :=
            ha'₀ _ _ fun hg => hh (by
              change j h ∈ Γ
              simpa only [mul_inv_cancel_left] using Γ.mul_mem g.property hg)
          simp [hh, hz]
      have hLemb := hL.isOpenEmbedding_subtypeVal.measurableEmbedding
      rw [hRestrict, ← Subtype.range_coe (s := (L : Set Bˣ)), ← hLemb.map_comap, hLemb.integral_map]
      have hSection (h : L) : I g.val h.val =
          a (g⁻¹ * sliceUnitSubgroupHom B Γ h, conjugationHomeomorphOn U hInv h.val⁻¹ y) := by
        exact ha' (g⁻¹ * sliceUnitSubgroupHom B Γ h) _
      simp_rw [hSection]
      change _ = ∫ h, _ ∂μL'
      rw [hscale, integral_smul_nnreal_measure, NNReal.smul_def, Complex.real_smul]
      unfold f
      rw [leftQuotientMap_apply, orbitalIntegrand_mk, hConj, SchwartzBruhat.extendZero_apply_subtype, hP]
    have hTranslate (t : T) (g : Aˣ) :
        (∫ h in D, I (j t.val * g) h ∂μH) = ∫ h in D, I g h ∂μH := by
      simp only [← integral_indicator hD]
      rw [← integral_mul_left_eq_self (D.indicator (I (j t.val * g))) t.val]
      refine integral_congr_ae (Filter.Eventually.of_forall fun h => ?_)
      have hq : leftQuotientMap T (t.val * h) = leftQuotientMap T h := by
        symm
        apply Quotient.sound
        exact QuotientGroup.rightRel_apply.mpr (by simpa only [mul_inv_cancel_right] using t.property)
      have hm : t.val * h ∈ D ↔ h ∈ D := by
        change leftQuotientMap T (t.val * h) ∈ C ↔ leftQuotientMap T h ∈ C
        rw [hq]
      have hi : I (j t.val * g) (t.val * h) = I g h := by
        unfold I
        rw [hq]
        simp [mul_assoc]
      change D.indicator (I (j t.val * g)) (t.val * h) = D.indicator (I g) h
      by_cases hh : h ∈ D
      · rw [indicator_of_mem (hm.mpr hh), indicator_of_mem hh, hi]
      · rw [indicator_of_notMem (fun ht => hh (hm.mp ht)), indicator_of_notMem hh]
    have hFiber (g : Aˣ) :
        ((c : ℝ) : ℂ) * E.indicator f (leftQuotientMap S g) = ∫ h in D, I g h ∂μH := by
      by_cases hg : leftQuotientMap S g ∈ E
      · obtain ⟨k, hk, hkg⟩ := hg
        have hs : g * k⁻¹ ∈ S := QuotientGroup.rightRel_apply.mp (Quotient.exact hkg)
        let t := e.symm ⟨g * k⁻¹, hs⟩
        have ht : j t.val * k = g := by
          change (e t).val * k = g
          simp [t]
        have hqk : leftQuotientMap S k ∈ E := ⟨k, hk, rfl⟩
        rw [← hkg, indicator_of_mem hqk, ← ht, hTranslate]
        exact hRepresentative ⟨k, hk⟩
      · rw [indicator_of_notMem hg, mul_zero, ← integral_indicator hD]
        symm
        refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun h => ?_)
        by_cases hh : h ∈ D
        · rw [indicator_of_mem hh]
          apply ha'₀
          intro hm
          obtain ⟨t, ht, l, hl, rfl⟩ := (leftQuotientMap_mem_subgroupOrbitCell T L h).mp hh
          apply hg
          apply (leftQuotientMap_mem_subgroupOrbitCell S Γ g).mpr
          refine ⟨j t, (e ⟨t, ht⟩).property, j l * (g⁻¹ * j (t * l))⁻¹,
            Γ.mul_mem hl (Γ.inv_mem hm), ?_⟩
          change j t * (j l * (g⁻¹ * j (t * l))⁻¹) = g
          rw [← mul_assoc, ← map_mul]
          simp only [mul_inv_rev, inv_inv, mul_inv_cancel_left]
        · exact indicator_of_notMem hh _
    obtain ⟨_, he⟩ := SchwartzBruhat.principalOrbitIntegral_restrict_eq j
      (continuous_subtype_val.units_map B.val.toMonoidHom) hS hT hνG hνH hMeasure hρ ξ
      (fun b => hξ b ▸ hconvH (SchwartzBruhat.extendZero hU.2 b)) hC a'
      (fun q => ((c : ℝ) : ℂ) * E.indicator f q) (measurable_const.mul (hf.indicator hE)) hFiber
    rw [integral_const_mul, integral_indicator hE, hZero, mul_zero] at he
    simp only [hξ, ← hPartial]
    exact he.symm
  · have hZero : orbitalIntegrand x (SchwartzBruhat.extendZero hU.2
        (Distribution.partialApplyFst (Distribution.ofMeasure μΓ) a)) = 0 := by
      funext q
      induction q using Quotient.inductionOn with
      | _ g =>
        rw [orbitalIntegrand_mk]
        apply SchwartzBruhat.extendZero_apply_of_not_mem
        intro hg
        have he : conjugationHomeomorph g (conjugationHomeomorph g⁻¹ x) = x := by
          rw [← conjugationHomeomorph_mul, mul_inv_cancel, conjugationHomeomorph_one]
        exact hxU (he ▸ hInv g _ (by simpa using hg))
    simp only [hZero, Pi.zero_apply, integral_zero]

end Slice

/-- Regular orbital vanishing transfers from principal averaging on an open normal
subgroup of ambient units to the first-coordinate average on a slice. -/
def SubgroupLieSliceOrbitalVanishingStatement : Prop :=
  ∀ {F : Type u} [Field F] {A : Type v} [Ring A] [Algebra F A] [FiniteDimensional F A]
    [TopologicalSpace A] [IsTopologicalRing A] [T2Space A]
    [LocallyCompactSpace Aˣ] [SecondCountableTopology Aˣ] [MeasurableSpace Aˣ] [BorelSpace Aˣ]
    (B : Subalgebra F A) [IsTopologicalRing B]
    [LocallyCompactSpace Bˣ] [SecondCountableTopology Bˣ] [MeasurableSpace Bˣ] [BorelSpace Bˣ]
    (Γ : Subgroup Aˣ) [Γ.Normal] [MeasurableSpace Γ] [BorelSpace Γ] (U : Set B),
    let L := sliceUnitSubgroup B Γ
    let Ω := subgroupSliceSaturation B Γ U
    ∀ [MeasurableSpace L] [BorelSpace L],
      IsOpen (Γ : Set Aˣ) →
      ∀ (hU : IsClopen U) (hΩ : IsClopen Ω)
        (hInv : ∀ g : Bˣ, ∀ x ∈ U, conjugationHomeomorph g x ∈ U),
        (∀ (g : Aˣ) (x y : B), x ∈ U → y ∈ U →
          conjugationHomeomorph g x.val = y.val → (g : A) ∈ B) →
        (∀ x ∈ U, x ∈ regularSet F B → x.val ∈ regularSet F A) →
        (∀ x ∈ regularSet F A,
          ∀ [MeasurableSpace (LeftQuotient (conjugationCentralizer x))]
            [BorelSpace (LeftQuotient (conjugationCentralizer x))]
            (ν : Measure (LeftQuotient (conjugationCentralizer x))) [IsFiniteMeasureOnCompacts ν],
            OrbitalIntegralConverges x ν) →
        ∀ (μG : Measure Aˣ) [μG.IsHaarMeasure] [μG.IsMulRightInvariant] [μG.IsInvInvariant]
          (μΓ : Measure Γ) [μΓ.IsHaarMeasure], μΓ = μG.comap Γ.subtype →
          ∀ (μL : Measure L) [μL.IsHaarMeasure]
            (P : SchwartzBruhat (Γ × U) →ₗ[ℂ] SchwartzBruhat Ω),
            (∀ a (g : Γ) (y : U), P a (subgroupSliceConjugationToSaturation B Γ U (g, y)) =
              ∫ h, a (g * sliceUnitSubgroupHom B Γ h,
                conjugationHomeomorphOn U hInv h.val⁻¹ y) ∂μL) →
            ∀ a : SchwartzBruhat (Γ × U),
              RegularSubgroupOrbitalVanishing F Γ (SchwartzBruhat.extendZero hΩ.2 (P a)) →
              RegularSubgroupOrbitalVanishing F L (SchwartzBruhat.extendZero hU.2
                (Distribution.partialApplyFst (Distribution.ofMeasure μΓ) a))

theorem subgroupLieSliceOrbitalVanishing : SubgroupLieSliceOrbitalVanishingStatement.{u, v} := by
  intro F _ A _ _ _ _ _ _ _ _ _ _ B _ _ _ _ _ Γ _ _ _ U
  dsimp only
  intro _ _
  exact regularSubgroupOrbitalVanishing_of_principalSliceAveraging B Γ U

end Langlands.HarmonicAnalysis.UnitConjugation
