import Langlands.Global.ArthurNormOneTruncation
import Langlands.Global.ArthurTruncationAverage
import Langlands.Global.AdelicParabolicPeriodVanishing

/-! # Radical averaging on a norm-one parabolic quotient -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped Classical CategoryTheory.MonObj ENNReal

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Global.ArthurTruncation

open GroupScheme AdelicGroupPoints

private theorem setIntegral_fibreAverage {H V : Type*} [Group H] [Group V]
    [MeasurableSpace H] [MeasurableSpace V] [MeasurableMul₂ H] [MeasurableInv H]
    [MeasurableMul₂ V] [MeasurableInv V] (mH : Measure H) [mH.IsMulLeftInvariant] [SFinite mH]
    (Λ : Subgroup H) [Countable Λ] (D : Set H) (hDm : MeasurableSet D)
    (hD : ∀ x : H, ∃! l : Λ, (l : H) * x ∈ D)
    (j : V →* H) (hj : Measurable j) (hjinj : Function.Injective j)
    (Γ : Subgroup V) (hΓ : ∀ v ∈ Γ, j v ∈ Λ)
    (cj : Λ → V → V) (hcj : ∀ l v, j (cj l v) = l * j v * (l : H)⁻¹)
    (hΓc : ∀ (l : Λ) (v : V), v ∈ Γ → cj l v ∈ Γ)
    (ν : Measure V) [ν.IsMulLeftInvariant] [ν.IsInvInvariant] [SFinite ν]
    (hcjm : ∀ l, MeasurePreserving (cj l) ν ν)
    (C : Set V) (hCm : MeasurableSet C) (hC : IsFundamentalDomain Γ C ν) (hCtop : ν C ≠ ∞)
    {f : H → ℂ} (hf : Measurable f) (hinv : ∀ (l : Λ) (x : H), f (l * x) = f x)
    (hint : IntegrableOn f D mH) :
    ∫ x in D, (∫ v in C, f (j v * x) ∂ν) ∂mH = (ν C).toReal • ∫ x in D, f x ∂mH := by
  let q := LeftCosetSpace.mk Λ
  let m := LeftCosetSpace.quotientMeasure Λ mH D
  let p : H × V → LeftCosetSpace Λ := fun z => q (j z.2 * z.1)
  have hp : Measurable p := (LeftCosetSpace.measurable_mk Λ).comp
    ((hj.comp measurable_snd).mul measurable_fst)
  have hmap : Measure.map p ((mH.restrict D).prod (ν.restrict C)) = (ν C) • m := by
    ext S hS
    let χ : H → ℝ≥0∞ := fun x => S.indicator 1 (q x)
    have hχ : Measurable χ := (measurable_one.indicator hS).comp (LeftCosetSpace.measurable_mk Λ)
    have hχinv (l : Λ) (x : H) : χ (l * x) = χ x := by
      change S.indicator 1 (LeftCosetSpace.mk Λ (l * x)) = S.indicator 1 (LeftCosetSpace.mk Λ x)
      rw [LeftCosetSpace.mk_subgroup_mul]
    rw [Measure.map_apply hp hS, ← lintegral_indicator_one (hp hS), Measure.smul_apply,
      smul_eq_mul, show m S = mH.restrict D (q ⁻¹' S) from
        Measure.map_apply (LeftCosetSpace.measurable_mk Λ) hS,
      ← lintegral_indicator_one ((LeftCosetSpace.measurable_mk Λ) hS),
      lintegral_prod _ (measurable_one.indicator (hp hS)).aemeasurable]
    change (∫⁻ x in D, ∫⁻ v in C, χ (j v * x) ∂ν ∂mH) = (ν C) * ∫⁻ x in D, χ x ∂mH
    exact Langlands.Analysis.FibreAverage.setLIntegral_fibreAverage mH Λ D hDm hD j hj hjinj Γ hΓ
      cj hcj hΓc ν hcjm C hCm hC hχ hχinv
  let fQ := LeftCosetSpace.lift Λ f hinv
  have hfQ : Measurable fQ := measurable_from_quotient.mpr hf
  have hIntQ : Integrable fQ m := by
    dsimp only [fQ]
    rw [← RankinSelbergGlobal.Unfolding.out_eq_lift Λ f hinv]
    exact (RankinSelbergGlobal.Unfolding.integrable_out_iff Λ hf hinv mH D).mpr hint
  have hmp : MeasurePreserving p ((mH.restrict D).prod (ν.restrict C)) ((ν C) • m) := ⟨hp, hmap⟩
  have hprod := hmp.integrable_comp_of_integrable (hIntQ.smul_measure hCtop)
  calc
    _ = ∫ z, (fQ ∘ p) z ∂((mH.restrict D).prod (ν.restrict C)) := (integral_prod _ hprod).symm
    _ = ∫ y, fQ y ∂((ν C) • m) := by
      rw [← hmap, integral_map hp.aemeasurable hfQ.aestronglyMeasurable]
      rfl
    _ = _ := by
      dsimp only [fQ]
      rw [integral_smul_measure, ← RankinSelbergGlobal.Unfolding.out_eq_lift Λ f hinv,
        RankinSelbergGlobal.Unfolding.integral_out_eq Λ hf hinv mH D]

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]

open AdelicSubgroupPoints in
/-- A radical contained in the norm-one group preserves integrals on the norm-one quotient by a
discrete subgroup containing its rational lattice and normalizing both radical subgroups. -/
theorem setIntegral_normOneCompactAverage (U : SubgroupFunctor G)
    [hclosed : IsClosed (adelicPoints F G U : Set (AdelicGroupPoints F G))]
    [CompactSpace (RationalQuotient F G U)]
    (hU : adelicPoints F G U ≤ normOneSubgroup F G)
    (Λ : Subgroup (normOneSubgroup F G)) (hΛ : IsDiscrete (Λ : Set (normOneSubgroup F G)))
    (Γ : Subgroup (AdelicGroupPoints F G))
    (hΓΛ : ∀ x : normOneSubgroup F G, x.val ∈ Γ ↔ x ∈ Λ)
    (hΓ : (∀ w ∈ AdelicSubgroupPoints.rationalSubgroup F G U,
      ((w : adelicPoints F G U) : AdelicGroupPoints F G) ∈ Γ) ∧
      ∀ l ∈ Γ, ∀ w ∈ AdelicSubgroupPoints.rationalSubgroup F G U,
        ∃ w' ∈ AdelicSubgroupPoints.rationalSubgroup F G U,
          ((w' : adelicPoints F G U) : AdelicGroupPoints F G) = l * w * l⁻¹)
    (hnorm : ∀ l ∈ Γ, ∀ w ∈ adelicPoints F G U, l * w * l⁻¹ ∈ adelicPoints F G U)
    {f : AdelicGroupPoints F G → ℂ} (hf : Measurable f)
    (hinv : ∀ l ∈ Γ, ∀ x, f (l * x) = f x)
    (hint : IntegrableOn (fun x : normOneSubgroup F G => f x.val)
      (LeftCosetSpace.fundamentalDomain Λ hΛ) Measure.haar)
    (hzero : ∀ x : normOneSubgroup F G, ConstantTermComposition.average U f x.val = 0) :
    ∫ x : normOneSubgroup F G in LeftCosetSpace.fundamentalDomain Λ hΛ,
      f x.val ∂Measure.haar = 0 := by
  let V := adelicPoints F G U
  let H := normOneSubgroup F G
  let E := AdelicSubgroupPoints.rationalSubgroup F G U
  let C := ConstantTermAverage.rationalFundamentalDomain F G U
  let D := LeftCosetSpace.fundamentalDomain Λ hΛ
  let : LocallyCompactSpace V := hclosed.locallyCompactSpace
  let ν : Measure V := Measure.haar
  let mH : Measure H := Measure.haar
  let j : V →* H := Subgroup.inclusion hU
  let cj (l : Λ) := ConstantTermAverage.conjEquiv F G U Γ hnorm
    ⟨l.val.val, (hΓΛ l.val).mpr l.property⟩
  have hj : Measurable j := (continuous_subtype_val.subtype_mk _).measurable
  have hΓc (l : Λ) (v : V) (hv : v ∈ E) : cj l v ∈ E :=
    (ConstantTermAverage.mem_rationalSubgroup_conjEquiv_iff F G U Γ hΓ hnorm _ _).mp hv
  have hcjm (l : Λ) : MeasurePreserving (cj l) ν ν :=
    ConstantTermAverage.measurePreserving_conjEquiv F G U Γ hΓ hnorm _
  let : Countable Λ := LeftCosetSpace.countable_of_isDiscrete Λ hΛ
  let : ν.IsMulRightInvariant := haar_isMulRightInvariant_of_compactRationalQuotient F G U
  let : ν.IsInvInvariant := ConstantTermAverage.isInvInvariant_of_isMulRightInvariant ν
  have hC0 := EisensteinConstantTerm.haar_fundamentalDomain_ne_zero U
  have hCtop := EisensteinConstantTerm.haar_fundamentalDomain_ne_top U
  have hC := LeftCosetSpace.isFundamentalDomain E (AdelicSubgroupPoints.isDiscrete_rationalSubgroup F G U) ν
  have hCm := LeftCosetSpace.measurableSet_fundamentalDomain E
    (AdelicSubgroupPoints.isDiscrete_rationalSubgroup F G U)
  have hAvg := setIntegral_fibreAverage mH Λ D (LeftCosetSpace.measurableSet_fundamentalDomain Λ hΛ)
    (LeftCosetSpace.fundamentalDomain_unique Λ hΛ) j hj (Subgroup.inclusion_injective hU) E
    (fun v hv => (hΓΛ (j v)).mp (hΓ.1 v hv)) (fun l v => cj l v) (fun _ _ => Subtype.ext rfl) hΓc ν hcjm
    C hCm hC hCtop (hf.comp continuous_subtype_val.measurable)
    (fun l x => hinv _ ((hΓΛ l.val).mpr l.property) x.val) hint
  have hvanish (x : H) : ∫ v in C, f (j v * x).val ∂ν = 0 := by
    let g : V → ℂ := fun v => f (v.val * x.val)
    have hg : Measurable g := hf.comp (continuous_subtype_val.measurable.mul_const x.val)
    have hgInv (l : E) (v : V) : g (l * v) = g v := by
      change f ((l.val.val * v.val) * x.val) = f (v.val * x.val)
      rw [mul_assoc, hinv _ (hΓ.1 l.val l.property)]
    have hx := hzero x
    change ∫ q : RationalQuotient F G U, g q.out ∂normalizedRationalQuotientHaarMeasure F G U = 0 at hx
    rw [normalizedRationalQuotientHaarMeasure, quotientMassNormalizer,
      ← EisensteinConstantTerm.haar_fundamentalDomain_eq U, integral_smul_measure] at hx
    change (ν C)⁻¹.toReal • (∫ q, g q.out ∂LeftCosetSpace.quotientMeasure E ν C) = 0 at hx
    rw [RankinSelbergGlobal.Unfolding.integral_out_eq E hg hgInv ν C] at hx
    exact (smul_eq_zero.mp hx).resolve_left (by
      rw [ENNReal.toReal_inv]
      exact inv_ne_zero (ENNReal.toReal_ne_zero.mpr ⟨hC0, hCtop⟩))
  change (∫ x in D, (∫ v in C, f (j v * x).val ∂ν) ∂mH) =
    (ν C).toReal • ∫ x in D, f x.val ∂mH at hAvg
  simp only [hvanish, integral_zero] at hAvg
  exact (smul_eq_zero.mp hAvg.symm).resolve_left (ENNReal.toReal_ne_zero.mpr ⟨hC0, hCtop⟩)

end Langlands.Global.ArthurTruncation
