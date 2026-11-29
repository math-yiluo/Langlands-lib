import Langlands.JacquetLanglands.DivisionCentralWeylMeasure
import Langlands.JacquetLanglands.MatchedWeylMeasures
import Langlands.JacquetLanglands.MatchedWeylRepresentatives

/-! # The split elliptic measure and the division central quotient pairing -/

noncomputable section

namespace Langlands.JacquetLanglands

open Langlands.BaseChange Langlands.QuotientIntegration
open MeasureTheory Measure Set _root_.Topology
open scoped ENNReal

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

universe u v

variable {F D : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] [DivisionRing D] [Algebra F D]
  [FiniteDimensional F D] [Algebra.IsCentral F D] [TopologicalSpace D] [IsModuleTopology F D]
  {n : ℕ}

local notation "Q" => (GeneralLinear n F ⧸ Subgroup.center (GeneralLinear n F))
local notation "Q'" => (Dˣ ⧸ Subgroup.center Dˣ)

variable [MeasurableSpace (GeneralLinear n F)] [BorelSpace (GeneralLinear n F)]
  [MeasurableSpace (GeneralLinear n F ⧸ Subgroup.center (GeneralLinear n F))]
  [BorelSpace (GeneralLinear n F ⧸ Subgroup.center (GeneralLinear n F))]
  [MeasurableSpace Dˣ] [BorelSpace Dˣ]
  [MeasurableSpace (Dˣ ⧸ Subgroup.center Dˣ)] [BorelSpace (Dˣ ⧸ Subgroup.center Dˣ)]

/-- The sum of the normalized split elliptic torus measures. -/
def splitEllipticMeasure (S : Set (WeylTorus F n))
    (μT : ∀ T : S, Measure T.val.val) : Measure Q :=
  Measure.sum fun T : S => T.val.ellipticOrbitMeasure (μT T)

omit [CharZero F] [BorelSpace (GeneralLinear n F)] [BorelSpace Q] in
private theorem ellipticOrbitMeasure_transport {T U : WeylTorus F n} (h : T = U)
    (μ : Measure U.val) :
    T.ellipticOrbitMeasure ((h.symm ▸ μ) : Measure T.val) = U.ellipticOrbitMeasure μ := by
  subst U
  rfl

omit [ValuativeRel F] [IsNonarchimedeanLocalField F] [CharZero F]
  [BorelSpace (GeneralLinear n F)] [MeasurableSpace Q] [BorelSpace Q] in
private theorem isHaarMeasure_transport {T U : WeylTorus F n} (h : T = U)
    (μ : Measure U.val) [μ.IsHaarMeasure] : ((h.symm ▸ μ) : Measure T.val).IsHaarMeasure := by
  subst U
  infer_instance

/-- Matching class functions carry the regular division window measure and the split elliptic
    measure to the same measure after accounting for the division window mass. -/
theorem map_divisionRegularWindowMeasure_eq_split (hd : Module.finrank F D = n ^ 2)
    (μ : Measure Dˣ) [μ.IsHaarMeasure] (S : Set (WeylTorus F n)) (hS : WeylTorus.IsRepresentativeSet S)
    (μT : ∀ T : S, Measure T.val.val) [∀ T : S, (μT T).IsHaarMeasure]
    {X : Type v} [MeasurableSpace X] {f : Q → X} {f' : Q' → X}
    (hf : Measurable f) (hf' : Measurable f')
    (hconj : ∀ x y : Dˣ, f' (QuotientGroup.mk (x⁻¹ * y * x)) = f' (QuotientGroup.mk y))
    (hmatch : ∀ (g : GeneralLinear n F) (g' : Dˣ), Corresponds F D g g' →
      f' (QuotientGroup.mk g') = f (QuotientGroup.mk g)) :
    (divisionRegularWindowMeasure F D μ).map f' =
      (divisionWindowMeasure F D μ univ) • (splitEllipticMeasure S μT).map f := by
  classical
  let : IsTopologicalRing D := isTopologicalRing F D
  let E := {T : S // T.val.IsElliptic}
  obtain ⟨P, hP, hinj, hS'⟩ := exists_matchedWeylRepresentatives hd S hS
  let S' := range fun T : E => (P T).divisionTorus
  let e : E ≃ S' := Equiv.ofInjective _ hinj
  let τ (T : E) : Measure (P T).splitTorus.val := (hP T).symm ▸ μT T.val
  let τ' (T : E) : Measure (e T).val.val := (P T).divisionTorusMeasure (τ T)
  let μT' : ∀ U : S', Measure U.val.val := Equiv.piCongrLeft (fun U : S' => Measure U.val.val) e τ'
  have hτ (T : E) : (τ T).IsHaarMeasure := by
    exact isHaarMeasure_transport (hP T) (μT T.val)
  have hμT' (T : E) : μT' (e T) = τ' T :=
    Equiv.piCongrLeft_apply_apply (fun U : S' => Measure U.val.val) e τ' T
  let : ∀ U : S', (μT' U).IsHaarMeasure := by
    intro U
    obtain ⟨T, rfl⟩ := e.surjective U
    rw [hμT' T]
    let := hτ T
    exact (P T).divisionTorusMeasure_isHaarMeasure (τ T)
  let : ∀ U : S', (μT' U).IsMulRightInvariant := fun U => U.val.haar_isMulRightInvariant (μT' U)
  choose ν hν using fun U : S' => U.val.exists_compatible μ (μT' U)
  rw [map_divisionRegularWindowMeasure μ S' hS' μT' ν hν hf' hconj]
  congr 1
  ext A hA
  rw [Measure.map_apply hf' hA, Measure.map_apply hf hA, Measure.sum_apply _ (hf' hA),
    splitEllipticMeasure, Measure.sum_apply _ (hf hA), ← e.tsum_eq]
  calc
    _ = ∑' T : E, T.val.val.ellipticOrbitMeasure (μT T.val) (f ⁻¹' A) := by
      apply tsum_congr
      intro T
      rw [hμT' T]
      change (P T).divisionTorus.centralOrbitMeasure ((P T).divisionTorusMeasure (τ T)) (f' ⁻¹' A) = _
      have hnorm := (P T).map_centralOrbitMeasure_eq (τ T) hf hf' (fun t =>
        hmatch _ _ ((P T).corresponds_regularHomeomorph t))
      have hnormA := congrArg (fun m : Measure X => m A) hnorm
      change (((P T).divisionTorus.centralOrbitMeasure ((P T).divisionTorusMeasure (τ T))).map f') A =
        (((P T).splitTorus.ellipticOrbitMeasure (τ T)).map f) A at hnormA
      rw [Measure.map_apply hf' hA, Measure.map_apply hf hA] at hnormA
      have htransport := ellipticOrbitMeasure_transport (hP T) (μT T.val)
      change (P T).splitTorus.ellipticOrbitMeasure (τ T) = _ at htransport
      rwa [htransport] at hnormA
    _ = _ := by
      let K : Set S := {T : S | T.val.IsElliptic}
      let weight (T : S) := T.val.ellipticOrbitMeasure (μT T) (f ⁻¹' A)
      change (∑' T : K, weight T.val) = ∑' T : S, weight T
      rw [tsum_subtype K weight]
      apply tsum_congr
      intro T
      by_cases hT : T.val.IsElliptic
      · exact indicator_of_mem (show T ∈ K from hT) _
      · rw [indicator_of_notMem (show T ∉ K from hT)]
        change 0 = T.val.ellipticOrbitMeasure (μT T) (f ⁻¹' A)
        rw [T.val.ellipticOrbitMeasure_eq_zero_of_not_isElliptic _ hT]
        rfl

/-- For matching complex class functions, the division Haar integral is the split elliptic
    integral times the total mass of the division central quotient. -/
theorem integrable_integral_of_matchingElliptic (hd : Module.finrank F D = n ^ 2)
    (S : Set (WeylTorus F n)) (hS : WeylTorus.IsRepresentativeSet S)
    (μT : ∀ T : S, Measure T.val.val) [∀ T : S, (μT T).IsHaarMeasure]
    (ν : Measure Q') [ν.IsHaarMeasure] {f : Q → ℂ} {f' : Q' → ℂ}
    (hf : Measurable f) (hf' : Measurable f')
    (hconj : ∀ x y : Dˣ, f' (QuotientGroup.mk (x⁻¹ * y * x)) = f' (QuotientGroup.mk y))
    (hmatch : ∀ (g : GeneralLinear n F) (g' : Dˣ), Corresponds F D g g' →
      f' (QuotientGroup.mk g') = f (QuotientGroup.mk g))
    (hzero : ∀ g : Dˣ, ¬ IsRegular F D g → f' (QuotientGroup.mk g) = 0)
    (hint : Integrable f (splitEllipticMeasure S μT)) :
    Integrable f' ν ∧ (∫ z, f' z ∂ν) = (ν univ).toReal • (∫ z, f z ∂splitEllipticMeasure S μT) := by
  let : IsTopologicalRing D := isTopologicalRing F D
  let : T2Space Dˣ := units_t2Space F D
  let : LocallyCompactSpace Dˣ := units_locallyCompactSpace F D
  let : SecondCountableTopology Dˣ := DivisionWeylTorus.units_secondCountableTopology (F := F)
  let : SecondCountableTopology Q' := QuotientGroup.isOpenQuotientMap_mk.secondCountableTopology
  let : CompactSpace Q' := compactSpace_divisionCentralQuotient F D
  let μ : Measure Dˣ := Measure.haar
  let ρ := divisionWindowMeasure F D μ
  let ρR := divisionRegularWindowMeasure F D μ
  let : ρ.IsHaarMeasure := divisionWindowMeasure_isHaarMeasure F D μ
  have he := map_divisionRegularWindowMeasure_eq_split hd μ S hS μT hf hf' hconj hmatch
  have hι : Measurable (id : ℂ → ℂ) := measurable_id
  have hIntId : Integrable (id : ℂ → ℂ) ((splitEllipticMeasure S μT).map f) :=
    (integrable_map_measure hι.aestronglyMeasurable hf.aemeasurable).mpr hint
  have hIntRId : Integrable (id : ℂ → ℂ) (ρR.map f') := by
    rw [show ρR.map f' = _ from he]
    exact hIntId.smul_measure (measure_ne_top ρ _)
  have hInt : Integrable f' ρ := (integrable_divisionWindowMeasure_iff hf' hzero).mpr
    ((integrable_map_measure hι.aestronglyMeasurable hf'.aemeasurable).mp hIntRId)
  have hIntEq : (∫ z, f' z ∂ρ) = (ρ univ).toReal • (∫ z, f z ∂splitEllipticMeasure S μT) := by
    calc
      _ = ∫ z, f' z ∂ρR := integral_divisionWindowMeasure_eq hf' hzero
      _ = ∫ w : ℂ, id w ∂ρR.map f' := (integral_map hf'.aemeasurable hι.aestronglyMeasurable).symm
      _ = _ := by
        rw [show ρR.map f' = _ from he, integral_smul_measure,
          integral_map hf.aemeasurable hι.aestronglyMeasurable]
        rfl
  have hclosed : IsClosed (Subgroup.center Dˣ : Set Dˣ) := by
    rw [Subgroup.coe_center, ← Set.centralizer_univ]
    exact Set.isClosed_centralizer _
  have : IsClosed (Subgroup.center Dˣ : Set Dˣ) := hclosed
  have hν : ν = (ν.haarScalarFactor ρ : ℝ≥0∞) • ρ := Measure.isMulLeftInvariant_eq_smul ν ρ
  constructor
  · rw [hν]
    exact hInt.smul_measure ENNReal.coe_ne_top
  · rw [hν, integral_smul_measure, hIntEq, Measure.smul_apply, smul_eq_mul,
      ENNReal.toReal_mul, smul_smul]

end Langlands.JacquetLanglands
