import Langlands.BaseChange.CentralQuotientWindowMeasure
import Langlands.BaseChange.CoefficientCharacterDescent
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.QuotientMeasureCompatibility
import Langlands.JacquetLanglands.EssentiallySquareIntegrable
import Langlands.Representation.MatrixCoefficient.LawsProof
import Mathlib.RepresentationTheory.Irreducible

/-! # Absolute convergence of a discrete-series character times a conjugate coefficient -/

namespace Langlands.BaseChange

open MeasureTheory JacquetLanglands
open scoped ENNReal

section CharacterProduct

universe u uV uW

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ}
  {V : Type uV} [AddCommGroup V] [Module ℂ V]
  {W : Type uW} [AddCommGroup W] [Module ℂ W]

attribute [local instance] LocalFieldTopology.generalLinear_t2Space
  LocalFieldTopology.generalLinear_locallyCompactSpace
  LocalFieldTopology.generalLinear_totallyDisconnectedSpace

local notation "G" => GeneralLinear n F
local notation "Z" => Subgroup.center G
local notation "Q" => G ⧸ Z

variable {ρ : Representation ℂ (GeneralLinear n F) V}
  {π : Representation ℂ (GeneralLinear n F) W} {hρ : IsAdmissible ρ}

/-- The descended character–coefficient product, extended by zero off the regular
semisimple set, is Borel measurable. -/
theorem measurable_characterCoefficientProduct
    (cρ : UnitaryCentralCharacter ρ) (cπ : UnitaryCentralCharacter π)
    (hc : cρ.character = cπ.character) (hπ : IsSmooth π) (Θ : G → ℂ)
    (hval : ∀ g, IsRegularSemisimple g → HasCharacterValue ρ hρ g (Θ g))
    (v : W) (ℓ : SmoothDual π) :
    letI := centralQuotientMeasurableSpace F n
    Measurable (characterCoefficientProduct cρ cπ hc Θ hval v ℓ) := by
  classical
  let : MeasurableSpace Q := centralQuotientMeasurableSpace F n
  have : BorelSpace Q := centralQuotientBorelSpace F n
  let q : G → Q := QuotientGroup.mk
  let S : Set G := {g | IsRegularSemisimple g}
  let U := q '' S
  let p := characterCoefficientProduct cρ cπ hc Θ hval v ℓ
  have hS : IsOpen S := (regularSemisimpleOpenConull F n).1
  have hq : IsOpenMap q := QuotientGroup.isOpenMap_coe (N := Z)
  have hU : IsOpen U := hq _ hS
  have hmaps : Set.MapsTo q S U := Set.mapsTo_image _ _
  have hcontinuous : Continuous q := (QuotientGroup.isQuotientMap_mk Z).continuous
  have hquot : Topology.IsQuotientMap hmaps.restrict := by
    apply (hq.mapsToRestrict hS hmaps).isQuotientMap (hcontinuous.restrict hmaps)
    intro x
    obtain ⟨g, hg, hqg⟩ := x.property
    exact ⟨⟨g, hg⟩, Subtype.ext hqg⟩
  have hp : ContinuousOn p U := by
    rw [continuousOn_iff_continuous_domRestrict, hquot.continuous_iff]
    have hpull : U.domRestrict p ∘ hmaps.restrict =
        fun g : S => Θ g.val * star (ℓ.val (π g.val v)) := by
      funext g
      change characterCoefficientProduct cρ cπ hc Θ hval v ℓ (QuotientGroup.mk g.val) = _
      rw [characterCoefficientProduct_mk, regularCharacterExtension,
        Set.indicator_of_mem g.property]
    rw [hpull]
    have hchar := isLocallyConstant_of_hasCharacterValue (fun g : S => hval g.val g.property)
    have hcoeff : Continuous (fun g : G => ℓ.val (π g v)) :=
      (matrixCoefficient_isLocallyConstant π ℓ.val v (hπ v)).continuous
    exact hchar.continuous.mul (hcoeff.comp continuous_subtype_val).star
  have hpEq : U.piecewise p (fun _ => 0) = p := by
    funext x
    induction x using QuotientGroup.induction_on with
    | H g =>
      change U.piecewise p (fun _ => 0) (q g) = p (q g)
      by_cases hg : q g ∈ U
      · exact Set.piecewise_eq_of_mem U p _ hg
      · have hgs : g ∉ S := fun h => hg ⟨g, h, rfl⟩
        rw [Set.piecewise_eq_of_notMem U p _ hg]
        change 0 = characterCoefficientProduct cρ cπ hc Θ hval v ℓ (QuotientGroup.mk g)
        rw [characterCoefficientProduct_mk, regularCharacterExtension,
          Set.indicator_of_notMem hgs, zero_mul]
  change Measurable p
  rw [← hpEq]
  exact hp.measurable_piecewise continuousOn_const hU.measurableSet

/-- Absolute convergence of the quotient product can be checked on the determinant
window for any Haar measure on the group. -/
theorem integrable_characterCoefficientProduct_iff_degreeWindow
    [MeasurableSpace (GeneralLinear n F)] [BorelSpace (GeneralLinear n F)]
    (hn : 0 < n) (μG : Measure G) [μG.IsHaarMeasure]
    (cρ : UnitaryCentralCharacter ρ) (cπ : UnitaryCentralCharacter π)
    (hc : cρ.character = cπ.character) (hπ : IsSmooth π) (Θ : G → ℂ)
    (hval : ∀ g, IsRegularSemisimple g → HasCharacterValue ρ hρ g (Θ g))
    (v : W) (ℓ : SmoothDual π) :
    letI := centralQuotientMeasurableSpace F n
    ∀ (μ : Measure Q) [μ.IsHaarMeasure],
      Integrable (characterCoefficientProduct cρ cπ hc Θ hval v ℓ) μ ↔
      IntegrableOn (fun g => regularCharacterExtension Θ g * star (ℓ.val (π g v)))
        (degreeWindow (determinantOrder F n) n 0) μG := by
  intro μ _
  let : MeasurableSpace Q := centralQuotientMeasurableSpace F n
  have : BorelSpace Q := centralQuotientBorelSpace F n
  have := LocalFieldTopology.generalLinear_secondCountableTopology F n
  let p := characterCoefficientProduct cρ cπ hc Θ hval v ℓ
  let q : G → Q := QuotientGroup.mk
  let D := degreeWindow (determinantOrder F n) n 0
  let μW := windowMeasure F n μG
  have : μW.IsHaarMeasure := windowMeasure_isHaarMeasure F n hn μG
  have hp : Measurable p := measurable_characterCoefficientProduct cρ cπ hc hπ Θ hval v ℓ
  have hq : MeasurePreserving q (μG.restrict D) μW :=
    ⟨(QuotientGroup.isQuotientMap_mk Z).continuous.measurable, rfl⟩
  have hpull : p ∘ q = fun g => regularCharacterExtension Θ g * star (ℓ.val (π g v)) :=
    funext (characterCoefficientProduct_mk cρ cπ hc Θ hval v ℓ)
  change Integrable p μ ↔ Integrable (fun g => _) (μG.restrict D)
  rw [← hpull, hq.integrable_comp hp.aestronglyMeasurable]
  constructor
  · intro h
    rw [Measure.isMulLeftInvariant_eq_smul μW μ]
    exact h.smul_measure (by simp)
  · intro h
    rw [Measure.isMulLeftInvariant_eq_smul μ μW]
    exact h.smul_measure (by simp)

/-- A supplied character density gives local integrability of the descended
product for every Haar measure on the Borel central quotient. -/
theorem locallyIntegrable_characterCoefficientProduct
    (cρ : UnitaryCentralCharacter ρ) (cπ : UnitaryCentralCharacter π)
    (hc : cρ.character = cπ.character) (hπ : IsSmooth π) (Θ : G → ℂ)
    (hΘ : IsCharacterFunction ρ hρ Θ)
    (hval : ∀ g, IsRegularSemisimple g → HasCharacterValue ρ hρ g (Θ g))
    (v : W) (ℓ : SmoothDual π) :
    letI := centralQuotientMeasurableSpace F n
    ∀ (μ : Measure Q) [μ.IsHaarMeasure],
      LocallyIntegrable (characterCoefficientProduct cρ cπ hc Θ hval v ℓ) μ := by
  intro μ _
  let : MeasurableSpace G := borel G
  have : BorelSpace G := ⟨rfl⟩
  let : MeasurableSpace Q := centralQuotientMeasurableSpace F n
  have : BorelSpace Q := centralQuotientBorelSpace F n
  have := LocalFieldTopology.generalLinear_secondCountableTopology F n
  let ν : Measure G := Measure.haar
  have : ν.IsHaarMeasure := inferInstanceAs Measure.haar.IsHaarMeasure
  obtain ⟨H, hH, -⟩ := LocalFieldTopology.generalLinear_compactOpen F n
    Set.univ Filter.univ_mem
  have hZ : IsClosed (Z : Set G) := by
    rw [Subgroup.coe_center, ← Set.centralizer_univ]
    exact Set.isClosed_centralizer _
  obtain ⟨a, ha, hatop, hmap⟩ :=
    HarishChandraSchwartz.exists_isQuotientCompatible ν Z μ H.toSubgroup H.isOpen
      (hH.inter_left hZ)
  let q : G →* Q := QuotientGroup.mk' Z
  let U := q '' (H : Set G)
  have hU : IsOpen U := QuotientGroup.isOpenMap_coe _ H.isOpen
  have hmeasure : MeasurePreserving q (ν.restrict H) (a • μ.restrict U) :=
    ⟨(QuotientGroup.isQuotientMap_mk Z).continuous.measurable, hmap⟩
  let p := characterCoefficientProduct cρ cπ hc Θ hval v ℓ
  have hp : Measurable p := measurable_characterCoefficientProduct cρ cπ hc hπ Θ hval v ℓ
  let b (g : G) := star (ℓ.val (π g v))
  have hb : Continuous b := (matrixCoefficient_isLocallyConstant π ℓ.val v (hπ v)).continuous.star
  have hlocal := (hΘ.regularCharacterExtension ν).1
  intro x
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
  let K := (g * ·) '' (H : Set G)
  let L := (q g * ·) '' U
  have hK : IsCompact K := hH.image (continuous_const.mul continuous_id)
  have hL : IsOpen L := (Homeomorph.mulLeft (q g)).isOpenMap _ hU
  have hgL : q g ∈ L := ⟨1, ⟨1, H.one_mem, q.map_one⟩, mul_one _⟩
  refine ⟨L, hL.mem_nhds hgL, ?_⟩
  have hG : MeasurePreserving (g * ·) (ν.restrict H) (ν.restrict K) :=
    (measurePreserving_mul_left ν g).restrict_image_emb
      (Homeomorph.mulLeft g).measurableEmbedding _
  have hQ : MeasurePreserving (q g * ·) (μ.restrict U) (μ.restrict L) :=
    (measurePreserving_mul_left μ (q g)).restrict_image_emb
      (Homeomorph.mulLeft (q g)).measurableEmbedding _
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hb.continuousOn
  have hKInt : Integrable (p ∘ q) (ν.restrict K) := by
    have hbound : ∀ᵐ y ∂ν.restrict K, ‖b y‖ ≤ C :=
      (ae_restrict_mem hK.measurableSet).mono hC
    have hprod := (hlocal.integrableOn_isCompact hK).smul_bdd C
      hb.aestronglyMeasurable hbound
    refine hprod.congr (Filter.Eventually.of_forall fun y => ?_)
    exact (characterCoefficientProduct_mk cρ cπ hc Θ hval v ℓ y).symm
  have hHInt : Integrable ((fun z => p (q g * z)) ∘ q) (ν.restrict H) := by
    have htranslate : (p ∘ q) ∘ (g * ·) = (fun z : Q => p (q g * z)) ∘ q := by
      funext y
      simp only [Function.comp_apply, map_mul]
    rw [← htranslate]
    exact hG.integrable_comp_of_integrable hKInt
  exact (hQ.integrable_comp hp.aestronglyMeasurable).mp
    ((integrable_smul_measure ha hatop).mp
      ((hmeasure.integrable_comp
        (hp.comp (measurable_const_mul (q g))).aestronglyMeasurable).mp hHInt))

end CharacterProduct

/-- For irreducible square-integrable representations with a common unitary central character,
the quotient product of the regular part of a supplied character density with a conjugate
coefficient has a finite norm integral for every Haar measure on the Borel central quotient. -/
def SquareIntegrableCoefficientProductAbsoluteConvergenceStatement.{u, uV, uW} : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (n : ℕ), 0 < n →
    haveI := LocalFieldTopology.generalLinear_t2Space F n
    haveI := LocalFieldTopology.generalLinear_locallyCompactSpace F n
    haveI := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F n
    let G := GeneralLinear n F
    let Q := G ⧸ Subgroup.center G
    letI := centralQuotientMeasurableSpace F n
    ∀ (μ : Measure Q) [μ.IsHaarMeasure]
      {V : Type uV} [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ G V)
      {W : Type uW} [AddCommGroup W] [Module ℂ W] (π : Representation ℂ G W)
      (hρ : IsSquareIntegrable ρ), IsSquareIntegrable π → ρ.IsIrreducible → π.IsIrreducible →
      ∀ (cρ : UnitaryCentralCharacter ρ) (cπ : UnitaryCentralCharacter π)
        (hc : cρ.character = cπ.character) (Θ : G → ℂ),
        IsCharacterFunction ρ hρ.isAdmissible Θ →
        ∀ (hval : ∀ g : G, IsRegularSemisimple g →
            HasCharacterValue ρ hρ.isAdmissible g (Θ g))
          (v : W) (ℓ : SmoothDual π),
          HasFiniteIntegral (characterCoefficientProduct cρ cπ hc Θ hval v ℓ) μ

end Langlands.BaseChange
