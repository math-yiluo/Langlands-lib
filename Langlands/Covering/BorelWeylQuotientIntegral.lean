import Langlands.Covering.BorelWeylFactorization
import Langlands.Global.LeftCosetCompactFactorUnfolding

/-! # The Weyl quotient integral in plus and minus coordinates -/

noncomputable section

universe u

open MeasureTheory Topology NumberField
open Langlands.GeneralLinear Langlands.Global

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Covering.GenuineAutomorphic

variable (K : Type u) [Field K] [NumberField K] {r : ℕ} (v : Equiv.Perm (Fin r))

local notation "N" => FullUpper (Adeles K) r
local notation "H" => WeylPlus (Adeles K) v
local notation "V" => WeylMinus (Adeles K) v
local notation "Λ" => MonoidHom.range (weylPlusRational v K)
local notation "DH" => patternAdeleDomain K (weylPlusPattern v) (weylPlusTransitive v)
local notation "eW" => borelWeylFactorizationHomeomorph (R := Adeles K) v

private local instance : MeasurableSpace (Adeles K) := borel _
private local instance : BorelSpace (Adeles K) := ⟨rfl⟩
private local instance : SecondCountableTopology (Adeles K) := adeles_secondCountableTopology K
private local instance : LocallyCompactSpace (Adeles K) := adeles_locallyCompactSpace K
private local instance (P : Fin r → Fin r → Prop) (hP : ∀ ⦃i k j⦄, P i k → P k j → P i j) :
    MeasurableSpace (unitriangularPattern (R := Adeles K) P hP) := borel _
private local instance (P : Fin r → Fin r → Prop) (hP : ∀ ⦃i k j⦄, P i k → P k j → P i j) :
    BorelSpace (unitriangularPattern (R := Adeles K) P hP) := ⟨rfl⟩
private local instance (P : Fin r → Fin r → Prop) (hP : ∀ ⦃i k j⦄, P i k → P k j → P i j)
    [DecidableRel P] : SecondCountableTopology (unitriangularPattern (R := Adeles K) P hP) :=
  (unitriangularPatternHomeomorph (R := Adeles K) P hP).secondCountableTopology

private theorem continuous_weylPlusInclusion : Continuous (weylPlusInclusion (R := Adeles K) v) :=
  continuous_subtype_val.subtype_mk _

private theorem continuous_weylMinusInclusion : Continuous (weylMinusInclusion (R := Adeles K) v) :=
  continuous_subtype_val.subtype_mk _

private theorem weylMinusFactor_mul_weylPlus (a : H) (x : N) :
    ((eW).symm (weylPlusInclusion v a * x)).2 = ((eW).symm x).2 := by
  obtain ⟨⟨b, y⟩, rfl⟩ := (eW).surjective x
  rw [(eW).symm_apply_apply]
  have h : weylPlusInclusion v a * eW (b, y) = eW (a * b, y) := by
    simp [map_mul, mul_assoc]
  rw [h, (eW).symm_apply_apply]

/-- The minus factor of a coset of the rational Weyl plus subgroup in the full adelic radical. -/
def borelWeylQuotientProjection : LeftCosetSpace Λ → V :=
  LeftCosetSpace.lift Λ (fun x => ((eW).symm x).2) (by
    rintro ⟨_, a, rfl⟩ x
    exact weylMinusFactor_mul_weylPlus K v _ x)

theorem measurable_borelWeylQuotientProjection :
    Measurable (borelWeylQuotientProjection K v) :=
  measurable_from_quotient.mpr (measurable_snd.comp (eW).symm.measurable)

/-- The quotient measure for the full upper entry measure projects to the minus entry measure.
The covolume-one hypothesis removes the volume of the rational plus quotient. -/
theorem measurePreserving_borelWeylQuotientProjection
    (μ : Measure (Adeles K)) (hμ : IsCovolumeOneAdeleHaar μ)
    (hΛ : IsDiscrete (Λ : Set N)) :
    MeasurePreserving (borelWeylQuotientProjection K v)
      (LeftCosetSpace.discreteQuotientMeasure Λ hΛ
        (patternAdeleMeasure K fullUpperPattern fullUpperTransitive μ))
      (patternAdeleMeasure K (weylMinusPattern v) (weylMinusTransitive v) μ) := by
  have : μ.IsAddHaarMeasure := hμ.1
  let μH := patternAdeleMeasure K (weylPlusPattern v) (weylPlusTransitive v) μ
  let μV := patternAdeleMeasure K (weylMinusPattern v) (weylMinusTransitive v) μ
  let μN := patternAdeleMeasure K (fullUpperPattern (r := r)) fullUpperTransitive μ
  let ΓH := rationalPatternSubgroup K (weylPlusPattern v) (weylPlusTransitive v)
  let i := weylPlusInclusion (R := Adeles K) v
  let j := weylMinusInclusion (R := Adeles K) v
  have : SigmaFinite μH :=
    (unitriangularPatternHomeomorph (R := Adeles K) (weylPlusPattern v)
      (weylPlusTransitive v)).symm.toMeasurableEquiv.sigmaFinite_map
  have : SigmaFinite μV :=
    (unitriangularPatternHomeomorph (R := Adeles K) (weylMinusPattern v)
      (weylMinusTransitive v)).symm.toMeasurableEquiv.sigmaFinite_map
  have : μH.IsMulLeftInvariant := patternAdeleMeasure_isMulLeftInvariant K _ _ μ
  have hi : Function.Injective i := fun _ _ h => Subtype.ext (congrArg (fun x : N => x.val) h)
  have hm := LeftCosetSpace.discreteQuotientMeasure_map_mul_prod i hi
    (continuous_weylPlusInclusion K v).measurable j
    (continuous_weylMinusInclusion K v).measurable ΓH Λ hΛ μN μH μV
    (by
      change ΓH.map i = (i.comp (rationalPatternHom K (weylPlusPattern v)
        (weylPlusTransitive v))).range
      rw [MonoidHom.range_comp])
    (measurePreserving_borelWeylFactorization v K μ).map_eq
    (measurableSet_patternAdeleDomain K (weylPlusPattern v) (weylPlusTransitive v))
    (by
      intro x
      obtain ⟨a, ha, hu⟩ := existsUnique_rationalPattern_mul_mem K _ _ x
      refine ⟨⟨_, ⟨a, rfl⟩⟩, ha, ?_⟩
      rintro ⟨_, b, rfl⟩ hb
      exact Subtype.ext (congrArg (rationalPatternHom K _ _) (hu b hb)))
  let q : H × V → LeftCosetSpace Λ := fun x => LeftCosetSpace.mk Λ (eW x)
  have hq : Measurable q := (LeftCosetSpace.measurable_mk Λ).comp (eW).measurable
  have hcomp : borelWeylQuotientProjection K v ∘ q = Prod.snd := by
    funext x
    change ((eW).symm (eW x)).2 = x.2
    rw [(eW).symm_apply_apply]
  have hD : IsProbabilityMeasure (μH.restrict DH) := by
    constructor
    rw [Measure.restrict_apply_univ, patternAdeleMeasure_domain K _ _ μ hμ]
  have hP := measurable_borelWeylQuotientProjection K v
  refine ⟨hP, ?_⟩
  change LeftCosetSpace.discreteQuotientMeasure Λ hΛ μN = _ at hm
  change Measure.map (borelWeylQuotientProjection K v)
    (LeftCosetSpace.discreteQuotientMeasure Λ hΛ μN) = μV
  rw [hm, show (fun x : H × V => LeftCosetSpace.mk Λ (i x.1 * j x.2)) = q from rfl,
    Measure.map_map hP hq, hcomp, Measure.map_snd_prod, measure_univ, one_smul]

/-- Integrating a measurable function invariant under the adelic plus subgroup over the rational
plus quotient gives its integral along the adelic minus factor. -/
theorem integral_borelWeylQuotient
    (μ : Measure (Adeles K)) (hμ : IsCovolumeOneAdeleHaar μ)
    (hΛ : IsDiscrete (Λ : Set N)) (f : N → ℂ) (hf : Measurable f)
    (hinv : ∀ a : H, ∀ x : N, f (weylPlusInclusion v a * x) = f x) :
    (∫ x : LeftCosetSpace Λ, f x.out ∂LeftCosetSpace.discreteQuotientMeasure Λ hΛ
      (patternAdeleMeasure K fullUpperPattern fullUpperTransitive μ)) =
    ∫ y : V, f (weylMinusInclusion v y)
      ∂patternAdeleMeasure K (weylMinusPattern v) (weylMinusTransitive v) μ := by
  have hq := measurePreserving_borelWeylQuotientProjection K v μ hμ hΛ
  have hl (x : LeftCosetSpace Λ) :
      borelWeylQuotientProjection K v x = ((eW).symm x.out).2 := by
    conv_lhs => rw [← Quotient.out_eq x]
    rfl
  have hfactor (x : LeftCosetSpace Λ) :
      f x.out = f (weylMinusInclusion v (borelWeylQuotientProjection K v x)) := by
    rw [hl]
    nth_rw 1 [← (eW).apply_symm_apply x.out, borelWeylFactorizationHomeomorph_apply]
    exact hinv _ _
  let g : V → ℂ := fun y => f (weylMinusInclusion v y)
  have hg : Measurable g := hf.comp (continuous_weylMinusInclusion K v).measurable
  change _ = ∫ y, g y ∂_
  rw [← hq.map_eq, integral_map hq.measurable.aemeasurable hg.aestronglyMeasurable]
  exact integral_congr_ae (Filter.Eventually.of_forall hfactor)

end Langlands.Covering.GenuineAutomorphic
