import Langlands.Shimura.PEL.HarrisKottwitzRegularAdelicClassIndex
import Langlands.Shimura.PEL.HarrisKottwitzRegularCentralizerMeasures
import Langlands.Shimura.PEL.HarrisKottwitzRegularGeometricAdelicTerm
import Langlands.Shimura.PEL.RightFrame.HarrisTaylorCMKottwitzNonregularVanishing
import Langlands.TraceFormula.RigidOrbitalIntegral
import Langlands.TraceFormula.TwistedOrbitalTermInvariance

/-! # Regrouping regular geometric terms by adelic class -/

noncomputable section

open NumberField MeasureTheory
open Langlands.BaseChange Langlands.Global Langlands.Global.AdelicFunctoriality Langlands.TraceFormula
open Langlands.Shimura.AlgebraInvolution Langlands.Shimura.KottwitzUnramified
open Langlands.Shimura.PEL.KottwitzPointCount
open scoped BigOperators

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Shimura.KottwitzGlobal

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

variable {E K A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field K] [NumberField K] [IsTotallyComplex K]
  [Algebra E K] [Algebra.IsQuadraticExtension E K] [Ring A] [Algebra K A] [Algebra E A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [Module.Finite ℚ A]
  {n : ℕ} (D : CentralSimpleUnitaryData E K A n)

local notation "σ" => D.rationalInvolution
local notation "H" => QuotientPoints σ
local notation "γr" γ:max => (σ).diagonalPoints ℝ γ
local notation "γf" γ:max => (σ).finiteAdelicDiagonal γ
local notation "q" γ:max => rationalPoint σ γ
local notation "Index" => Sigma (RegularAdelicClass D)
local notation "Lifts" => ∀ i : Index, RegularAdelicLift D i.1 i.2

private abbrev RegularRep {μH : Measure H} {f : (σ).Points ℝ → ℂ}
    {φ : (σ).FiniteAdelicPoints → ℂ} (S : GeometricSide σ μH f φ) :=
  {j : Fin S.count // IsRegularRational D (S.rep j)}

private def geometricAdelicIndex {μH : Measure H} {f : (σ).Points ℝ → ℂ}
    {φ : (σ).FiniteAdelicPoints → ℂ} (S : GeometricSide σ μH f φ)
    (j : RegularRep D S) : Index :=
  regularRationalAdelicIndex D (S.rep j) j.property

private def geometricIndexFibreOfConj
    (hD : D.IsDivision) {μH : Measure H} {f : (σ).Points ℝ → ℂ}
    {φ : (σ).FiniteAdelicPoints → ℂ} (S : GeometricSide σ μH f φ)
    (i : Index) (r : RegularAdelicLift D i.1 i.2) {j : Fin S.count}
    (hj : IsConj (S.rep j) r.val) :
    {k : RegularRep D S // geometricAdelicIndex D S k = i} := by
  have hg : (σ).IsGeometricallyConjugate i.1.representative.val (S.rep j) :=
    r.property.1.trans (((σ).diagonalPoints (AlgebraicClosure ℚ)).map_isConj hj.symm)
  have hreg := isRegularRational_of_geometricConjugacy D hD hg i.1.representative.property
  refine ⟨⟨j, hreg⟩, (regularRationalAdelicIndex_eq_iff D _ hreg _ _).mpr ?_⟩
  exact ⟨hg, (((σ).diagonalPoints ℝ).map_isConj hj).trans r.property.2.1,
    ((σ).finiteAdelicDiagonal.map_isConj hj).trans r.property.2.2⟩

/-- Given rational lifts and compatible normalized measures, group the regular
geometric sum by its stable and ordinary adelic index. The multiplicity is the
common relative Hasse cardinality in the rational stable class. -/
abbrev RegularGeometricRegroupingStatement [IsScalarTower E K A] [IsScalarTower ℚ K A] : Prop :=
  D.IsDivision →
  (∀ γ η, IsRegularRational D γ → (σ).IsGeometricallyConjugate γ η →
    relativeHasseMultiplicity D η = relativeHasseMultiplicity D γ) →
  ∀ (p : ℕ) [Fact p.Prime] (μH : Measure H) [μH.IsHaarMeasure] [μH.IsMulRightInvariant]
    (f : (σ).Points ℝ → ℂ) (φ : (σ).FiniteAdelicPoints → ℂ) (S : GeometricSide σ μH f φ)
    (p₀ : ℕ) [Fact p₀.Prime]
    (c : UnramifiedChart D.toSecondKindInvolution (rationalPrimePlace p₀) n)
    (w : FinitePlacesAbove K (rationalPrimePlace p₀)),
    HasRegularFiniteSupportAt D p₀ c w φ →
    ∀ (M : ∀ a : RegularRationalStableClass D, RegularStableCentralizerMeasures D a p)
      (r : Lifts) (m : ∀ i : Index, RegularGeometricOrbitalData D (M i.1) μH (r i).val),
      let term := fun i : Index => (relativeHasseMultiplicity D (M i.1).reference : ℂ) *
        (m i).measures.term (orbitTest σ f φ (r i).val)
      (Function.support term).Finite ∧ S.value = ∑ᶠ i, term i

variable [IsScalarTower E K A] [IsScalarTower ℚ K A]
  [IsCMField K] {L : Type} [Field L] [NumberField L] [IsCMField L]
  [Algebra.IsQuadraticExtension ℚ L] [Algebra L K] {τ₀ : L →+* ℂ}
  (C : HarrisSignatureCharts D.toSecondKindInvolution n (harrisCMSection E (algebraMap L K) τ₀))

set_option maxHeartbeats 1800000 in
omit [IsCMField K] in
include C in
private theorem card_geometricIndex_fibre
    (hD : D.IsDivision) {μH : Measure H} {f : (σ).Points ℝ → ℂ}
    {φ : (σ).FiniteAdelicPoints → ℂ} (S : GeometricSide σ μH f φ)
    (i : Index) (r : RegularAdelicLift D i.1 i.2) (hr : IsRegularRational D r.val)
    (hn : ∃ z : H, orbitTest σ f φ r.val (z⁻¹ * q r.val * z) ≠ 0) :
    Nat.card {j : RegularRep D S // geometricAdelicIndex D S j = i} =
      relativeHasseMultiplicity D r.val := by
  let F := {j : RegularRep D S // geometricAdelicIndex D S j = i}
  let R := RegularAdelicRationalClasses D i.1.representative.val
    (Quotient.out i.2).val.1 (Quotient.out i.2).val.2
  let e (j : F) : R :=
    Quotient.mk _ ⟨S.rep j.val, (regularRationalAdelicIndex_eq_iff D _ j.val.property _ _).mp
      j.property⟩
  have hinj : Function.Injective e := by
    intro j k h
    apply Subtype.ext
    apply Subtype.ext
    exact S.distinct j.val k.val (Quotient.exact h)
  have hsurj : Function.Surjective e := by
    intro x
    induction x using Quotient.inductionOn with
    | h x =>
      have hreal : IsConj (γr r.val) (γr x.val) := r.property.2.1.trans x.property.2.1.symm
      have hfinite : IsConj (γf r.val) (γf x.val) := r.property.2.2.trans x.property.2.2.symm
      obtain ⟨j, hj⟩ := S.covers x.val
        (exists_orbitTest_ne_zero_of_isConjAtRealAndFinite D hreal hfinite f φ hn)
      exact ⟨geometricIndexFibreOfConj D hD S i x hj, Quotient.sound hj⟩
  exact (Nat.card_congr (Equiv.ofBijective e ⟨hinj, hsurj⟩)).trans
    (regularAdelicLiftMultiplicity D C i.1 i.2 r hr)

set_option maxHeartbeats 1600000 in
include C in
private theorem geometricTerm_eq_normalized (hD : D.IsDivision)
    {p : ℕ} [Fact p.Prime] {a : RegularRationalStableClass D}
    (M : RegularStableCentralizerMeasures D a p)
    {μH : Measure H} [μH.IsHaarMeasure] [μH.IsMulRightInvariant]
    {f : (σ).Points ℝ → ℂ} {φ : (σ).FiniteAdelicPoints → ℂ}
    (S : GeometricSide σ μH f φ) (j : Fin S.count)
    (hg : (σ).IsGeometricallyConjugate a.representative.val (S.rep j)) :
    ∃ d : RegularGeometricOrbitalData D M μH (S.rep j),
      ((S.rationalQuotientMeasure j Set.univ).toReal : ℂ) *
          orbitalIntegral (q (S.rep j)) (S.quotientMeasure j) (orbitTest σ f φ (S.rep j)) =
        d.measures.term (orbitTest σ f φ (S.rep j)) := by
  obtain ⟨d⟩ := exists_regularGeometricOrbitalData D C hD M hg μH
  let : LocallyCompactSpace H := quotientPoints_locallyCompactSpace D C
  let : PolishSpace H := quotientPoints_polishSpace D C
  let : DiscreteTopology (rationalSubgroup σ) :=
    SetLike.isDiscrete_iff_discreteTopology.mp (isDiscrete_rationalSubgroup D C)
  let : d.measures.centralizer.IsMulRightInvariant := d.measures.rightInvariant
  let : IsFiniteMeasureOnCompacts d.measures.centralizer := d.measures.finiteOnCompacts
  let : d.measures.centralizer.IsOpenPosMeasure := d.measures.openPos
  exact ⟨d, (orbitalTerm_eq_of_isCompatible (rationalSubgroup σ) (q (S.rep j)) μH
    (S.centralizerMeasure j) d.measures.centralizer (S.compatible j) d.measures.orbital_compatible
    (S.rationalCompatible j) d.measures.rational_compatible).2.2 _⟩

set_option maxHeartbeats 2600000 in
include C in
theorem regularGeometricRegrouping : RegularGeometricRegroupingStatement D := by
  classical
  intro hD hmul p _ μH _ _ f φ S p₀ _ c w hsupport M r m term
  let : LocallyCompactSpace H := quotientPoints_locallyCompactSpace D C
  let : PolishSpace H := quotientPoints_polishSpace D C
  let J := RegularRep D S
  let idx := geometricAdelicIndex D S
  let supportIndex := (Finset.univ : Finset J).image idx
  let summand (i : Index) := (m i).measures.term (orbitTest σ f φ (r i).val)
  have hregM (a) : IsRegularRational D (M a).reference :=
    isRegularRational_of_geometricConjugacy D hD (M a).sameClass a.representative.property
  have hregR (i) : IsRegularRational D (r i).val :=
    isRegularRational_of_geometricConjugacy D hD (r i).property.1 i.1.representative.property
  have htest (i) (hi : summand i ≠ 0) :
      ∃ z : H, orbitTest σ f φ (r i).val (z⁻¹ * q (r i).val * z) ≠ 0 := by
    by_contra! hz
    apply hi
    change _ * orbitalIntegral (q (r i).val) (m i).measures.orbital _ = 0
    exact mul_eq_zero_of_right _
      (orbitalIntegral_eq_zero_of_forall (q (r i).val) _ hz (m i).measures.orbital)
  have hregister (j : J) :
      ((S.rationalQuotientMeasure j Set.univ).toReal : ℂ) *
          orbitalIntegral (q (S.rep j)) (S.quotientMeasure j) (orbitTest σ f φ (S.rep j)) =
        summand (idx j) := by
    let i := idx j
    have h := (regularRationalAdelicIndex_eq_iff D (S.rep j) j.property i.1 i.2).mp
      (show idx j = ⟨i.1, i.2⟩ from rfl)
    obtain ⟨d, hd⟩ := geometricTerm_eq_normalized D C hD (M i.1) S j h.1
    exact hd.trans (regularGeometricAdelicTerm D hD p i.1 (M i.1) (hregM i.1)
      μH f φ _ _ (h.2.1.trans (r i).property.2.1.symm)
      (h.2.2.trans (r i).property.2.2.symm) d (m i))
  have hfibre (i : Index) (hi : summand i ≠ 0) :
      ((Finset.univ : Finset J).filter (fun j => idx j = i)).card =
        relativeHasseMultiplicity D (M i.1).reference := by
    have hc := card_geometricIndex_fibre D C hD S i (r i) (hregR i) (htest i hi)
    have h := hmul (M i.1).reference (r i).val (hregM i.1)
      ((M i.1).sameClass.symm.trans (r i).property.1)
    have hc' : Fintype.card {j : J // idx j = i} =
        ((Finset.univ : Finset J).filter (fun j => idx j = i)).card :=
      Fintype.card_ofFinset _ (fun j => by
        change j ∈ Finset.univ.filter (fun k => idx k = i) ↔ idx j = i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and])
    rw [← hc', ← Nat.card_eq_fintype_card]
    exact hc.trans h
  have hsupp : Function.support term ⊆ (↑supportIndex : Set Index) := by
    intro i hi
    have hne : summand i ≠ 0 := fun h =>
      hi (show (relativeHasseMultiplicity D (M i.1).reference : ℂ) * summand i = 0 by rw [h, mul_zero])
    obtain ⟨j, hj⟩ := S.covers (r i).val (htest i hne)
    let k := geometricIndexFibreOfConj D hD S i (r i) hj
    exact Finset.mem_image.mpr ⟨k.val, Finset.mem_univ _, k.property⟩
  refine ⟨supportIndex.finite_toSet.subset hsupp, ?_⟩
  rw [GeometricSide.value_eq_sum_regular D c w S hsupport, ← Finset.sum_subtype_eq_sum_filter,
    Finset.subtype_univ, finsum_eq_sum_of_support_subset _ hsupp]
  calc
    _ = ∑ j : J, summand (idx j) := Finset.sum_congr rfl fun j _ => hregister j
    _ = ∑ i ∈ supportIndex, ∑ j ∈ Finset.univ.filter (fun j : J => idx j = i),
          summand (idx j) := by
      symm
      exact Finset.sum_fiberwise_of_maps_to
        (fun j hj => Finset.mem_image_of_mem idx hj) (fun j => summand (idx j))
    _ = ∑ i ∈ supportIndex, term i := by
      refine Finset.sum_congr rfl fun i _ => ?_
      have heq : ∑ j ∈ Finset.univ.filter (fun j : J => idx j = i), summand (idx j) =
          ∑ _j ∈ Finset.univ.filter (fun j : J => idx j = i), summand i := by
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [(Finset.mem_filter.mp hj).2]
      rw [heq, Finset.sum_const, nsmul_eq_mul]
      change _ = (relativeHasseMultiplicity D (M i.1).reference : ℂ) * summand i
      by_cases hi : summand i = 0
      · simp only [hi, mul_zero]
      · rw [hfibre i hi]

end Langlands.Shimura.KottwitzGlobal
