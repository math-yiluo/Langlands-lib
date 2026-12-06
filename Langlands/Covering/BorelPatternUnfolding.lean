import Langlands.Covering.BorelWeylFactorization
import Langlands.Global.EisensteinConstantTerm.QuotientUnfolding

/-! # Unfolding one Weyl term on a covolume-one upper unitriangular domain -/

noncomputable section

set_option autoImplicit false

namespace Langlands.Covering.GenuineAutomorphic

open MeasureTheory Langlands.GeneralLinear Langlands.Global NumberField
open EisensteinConstantTerm (integral_unfold isFundamentalDomain_iUnion_smul)
open scoped ENNReal Pointwise

universe u

variable (K : Type u) [Field K] [NumberField K] {r : ℕ} (v : Equiv.Perm (Fin r))

local notation "N" => FullUpper (Adeles K) r
local notation "H" => WeylPlus (Adeles K) v
local notation "V" => WeylMinus (Adeles K) v
local notation "Γ" => rationalPatternSubgroup K (fullUpperPattern (r := r)) fullUpperTransitive
local notation "Λ" => MonoidHom.range (weylPlusRational v K)
local notation "D" => patternAdeleDomain K (fullUpperPattern (r := r)) fullUpperTransitive
local notation "DH" => patternAdeleDomain K (weylPlusPattern v) (weylPlusTransitive v)

local instance weylUnfoldingMeasurableAdeles : MeasurableSpace (Adeles K) := borel _
local instance weylUnfoldingBorelAdeles : BorelSpace (Adeles K) := ⟨rfl⟩
local instance weylUnfoldingSecondCountableAdeles : SecondCountableTopology (Adeles K) := adeles_secondCountableTopology K
local instance weylUnfoldingLocallyCompactAdeles : LocallyCompactSpace (Adeles K) := adeles_locallyCompactSpace K
local instance weylUnfoldingMeasurablePattern (P : Fin r → Fin r → Prop) (hP : ∀ ⦃i k j⦄, P i k → P k j → P i j) :
    MeasurableSpace (unitriangularPattern (R := Adeles K) P hP) := borel _
local instance weylUnfoldingBorelPattern (P : Fin r → Fin r → Prop) (hP : ∀ ⦃i k j⦄, P i k → P k j → P i j) :
    BorelSpace (unitriangularPattern (R := Adeles K) P hP) := ⟨rfl⟩
local instance weylUnfoldingSecondCountablePattern (P : Fin r → Fin r → Prop) (hP : ∀ ⦃i k j⦄, P i k → P k j → P i j)
    [DecidableRel P] : SecondCountableTopology (unitriangularPattern (R := Adeles K) P hP) :=
  (unitriangularPatternHomeomorph (R := Adeles K) P hP).secondCountableTopology

/-- A fundamental domain for the rational plus subgroup in the full adelic radical. -/
def borelWeylDomain : Set N :=
  (borelWeylFactorizationHomeomorph (R := Adeles K) v).symm ⁻¹' (DH ×ˢ Set.univ)

private theorem borelWeylDomain_strict (x : N) :
    ∃! q : Λ, q.val * x ∈ borelWeylDomain K v := by
  let e := borelWeylFactorizationHomeomorph (R := Adeles K) v
  let z := e.symm x
  let d := rationalPatternHom K (weylPlusPattern v) (weylPlusTransitive v)
  have hx : e z = x := e.apply_symm_apply x
  have hcomp (q : WeylPlus K v) : weylPlusRational v K q * x = e (d q * z.1, z.2) := by
    rw [← hx, show e z = weylPlusInclusion v z.1 * weylMinusInclusion v z.2 from rfl]
    change weylPlusInclusion v (d q) * (weylPlusInclusion v z.1 * weylMinusInclusion v z.2) =
      weylPlusInclusion v (d q * z.1) * weylMinusInclusion v z.2
    rw [map_mul, mul_assoc]
  have hmem (q : WeylPlus K v) : weylPlusRational v K q * x ∈ borelWeylDomain K v ↔ d q * z.1 ∈ DH := by
    change (e.symm (weylPlusRational v K q * x)).1 ∈ DH ∧ _ ↔ _
    rw [hcomp, e.symm_apply_apply]
    simp
  obtain ⟨q, hq, hu⟩ := existsUnique_rationalPattern_mul_mem K _ _ z.1
  refine ⟨⟨weylPlusRational v K q, ⟨q, rfl⟩⟩, (hmem q).2 hq, ?_⟩
  rintro ⟨_, q', rfl⟩ hq'
  exact Subtype.ext (congrArg (weylPlusRational v K) (hu _ ((hmem q').1 hq')))

private theorem measurable_borelWeylDomain : MeasurableSet (borelWeylDomain K v) :=
  (borelWeylFactorizationHomeomorph (R := Adeles K) v).symm.measurable
    ((measurableSet_patternAdeleDomain K (weylPlusPattern v) (weylPlusTransitive v)).prod
      MeasurableSet.univ)

private theorem fullPatternDomain_strict (x : N) : ∃! q : Γ, q.val * x ∈ D := by
  obtain ⟨q, hq, hu⟩ := existsUnique_rationalPattern_mul_mem K fullUpperPattern fullUpperTransitive x
  refine ⟨⟨_, ⟨q, rfl⟩⟩, hq, ?_⟩
  rintro ⟨_, q', rfl⟩ hq'
  exact Subtype.ext (congrArg (rationalPatternHom K fullUpperPattern fullUpperTransitive) (hu _ hq'))

/-- The absolutely integrable periodization over the rational minus factors unfolds to the
adelic minus integral when `f` is left invariant by the adelic plus subgroup. -/
theorem borelWeylUnfolding (μ : Measure (Adeles K)) (hμ : IsCovolumeOneAdeleHaar μ)
    (f : N → ℂ) (hf : Measurable f)
    (hinv : ∀ (h : H) (x : N), f (weylPlusInclusion v h * x) = f x)
    (hfin : (∫⁻ x in D, ∑' q : WeylMinus K v, ‖f (weylMinusRational v K q * x)‖ₑ
      ∂patternAdeleMeasure K fullUpperPattern fullUpperTransitive μ) ≠ ∞) :
    Integrable (fun y : V => f (weylMinusInclusion v y))
      (patternAdeleMeasure K (weylMinusPattern v) (weylMinusTransitive v) μ) ∧
      (∫ x in D, ∑' q : WeylMinus K v, f (weylMinusRational v K q * x)
        ∂patternAdeleMeasure K fullUpperPattern fullUpperTransitive μ) =
      ∫ y : V, f (weylMinusInclusion v y)
        ∂patternAdeleMeasure K (weylMinusPattern v) (weylMinusTransitive v) μ := by
  have := hμ.1
  have : Countable K := numberField_countable K
  have : Countable (WeylPlus K v) :=
    (unitriangularPatternEquiv (R := K) (weylPlusPattern v) (weylPlusTransitive v)).injective.countable
  have : Countable (WeylMinus K v) :=
    (unitriangularPatternEquiv (R := K) (weylMinusPattern v) (weylMinusTransitive v)).injective.countable
  have : Countable Λ := (Set.countable_range (weylPlusRational v K)).to_subtype
  let ν := patternAdeleMeasure K (fullUpperPattern (r := r)) fullUpperTransitive μ
  let νH := patternAdeleMeasure K (weylPlusPattern v) (weylPlusTransitive v) μ
  let νV := patternAdeleMeasure K (weylMinusPattern v) (weylMinusTransitive v) μ
  let ρ := weylMinusRational v K
  let A := ⋃ q : WeylMinus K v, ρ q • D
  let B := borelWeylDomain K v
  have : ν.IsMulLeftInvariant := patternAdeleMeasure_isMulLeftInvariant K _ _ μ
  have hD := measurableSet_patternAdeleDomain K (fullUpperPattern (r := r)) fullUpperTransitive
  have hA : IsFundamentalDomain Λ A ν :=
    isFundamentalDomain_iUnion_smul (weylPlusRational_range_le v K) hD
      (fullPatternDomain_strict K) ρ (weylMinusRational_mem v K)
      (existsUnique_weylMinusRational_rep v K) ν
  have hB : IsFundamentalDomain Λ B ν :=
    IsFundamentalDomain.mk' (measurable_borelWeylDomain K v).nullMeasurableSet (borelWeylDomain_strict K v)
  have hInv (l : Λ) (x : N) : f (l.val * x) = f x := by
    obtain ⟨a, ha⟩ := l.property
    rw [← ha]
    exact hinv _ _
  obtain ⟨hI, _, hEq⟩ := integral_unfold ν hD (fullPatternDomain_strict K) ρ
    (weylMinusRational_mem v K) (existsUnique_weylMinusRational_rep v K) hf hInv hfin
  rw [RankinSelbergGlobal.Unfolding.integral_out_eq Λ hf hInv ν A] at hEq
  have hIA : IntegrableOn f A ν :=
    (RankinSelbergGlobal.Unfolding.integrable_out_iff Λ hf hInv ν A).1 hI
  have hIB : IntegrableOn f B ν := (hA.integrableOn_iff hB hInv).1 hIA
  have hAB : (∫ x in A, f x ∂ν) = ∫ x in B, f x ∂ν := hA.setIntegral_eq hB hInv
  let e := borelWeylFactorizationHomeomorph (R := Adeles K) v
  have hpre : e ⁻¹' B = DH ×ˢ Set.univ := by
    ext x
    change e.symm (e x) ∈ DH ×ˢ Set.univ ↔ _
    rw [e.symm_apply_apply]
  have hνH : IsProbabilityMeasure (νH.restrict DH) := by
    constructor
    rw [Measure.restrict_apply_univ, patternAdeleMeasure_domain K _ _ μ hμ]
  have : SigmaFinite νH :=
    (unitriangularPatternHomeomorph (R := Adeles K) (weylPlusPattern v)
      (weylPlusTransitive v)).symm.toMeasurableEquiv.sigmaFinite_map
  have hνV : SigmaFinite νV :=
    (unitriangularPatternHomeomorph (R := Adeles K) (weylMinusPattern v)
      (weylMinusTransitive v)).symm.toMeasurableEquiv.sigmaFinite_map
  have hmp0 := (measurePreserving_borelWeylFactorization v K μ).restrict_preimage_emb
    e.toMeasurableEquiv.measurableEmbedding B
  change MeasurePreserving e ((νH.prod νV).restrict (e ⁻¹' B)) (ν.restrict B) at hmp0
  have hmp : MeasurePreserving e ((νH.restrict DH).prod νV) (ν.restrict B) := by
    rw [hpre, ← Measure.prod_restrict, Measure.restrict_univ] at hmp0
    exact hmp0
  let F : V → ℂ := fun y => f (weylMinusInclusion v y)
  have hF : f ∘ e = fun x : H × V => F x.2 := by
    funext x
    change f (borelWeylFactorizationHomeomorph v x) = F x.2
    rw [borelWeylFactorizationHomeomorph_apply]
    exact hinv x.1 (weylMinusInclusion v x.2)
  have hIP := (hmp.integrable_comp_emb e.toMeasurableEquiv.measurableEmbedding).2 hIB
  rw [hF] at hIP
  have hμne : νH.restrict DH ≠ 0 := by
    intro h
    have hu := measure_univ (μ := νH.restrict DH)
    simp [h] at hu
  refine ⟨(Integrable.comp_snd_iff hμne).1 hIP, ?_⟩
  calc
    _ = ∫ x in A, f x ∂ν := hEq.symm
    _ = ∫ x in B, f x ∂ν := hAB
    _ = ∫ x, F x.2 ∂((νH.restrict DH).prod νV) := by
      rw [← hF]
      exact (hmp.integral_comp e.toMeasurableEquiv.measurableEmbedding _).symm
    _ = ∫ x, ∫ y, F y ∂νV ∂(νH.restrict DH) := integral_prod _ hIP
    _ = _ := by simp [F, νV]

end Langlands.Covering.GenuineAutomorphic
