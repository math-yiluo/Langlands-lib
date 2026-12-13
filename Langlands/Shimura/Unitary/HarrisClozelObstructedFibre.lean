import Langlands.Shimura.Unitary.HarrisClozelObstructedOrbit
import Langlands.Shimura.Unitary.HarrisClozelDivisionFibreVanishing

/-! # Excluding obstructed rational fibres from the twisted geometric expansion -/

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 4096
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000

open MeasureTheory NumberField
open Langlands.BaseChange Langlands.QuotientIntegration Langlands.TraceFormula
open scoped CompactlySupported TensorProduct

namespace Langlands.Shimura.HarrisClozel

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

section Canonical

open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.JacquetLanglands
open Langlands.GroupScheme Langlands.ClassFieldTheory.Global
open Langlands.Shimura.AlgebraInvolution Langlands.Shimura.ClozelRealPlace
open scoped CategoryTheory.MonObj

attribute [local instance] complexGroup_borelSpace

variable {E F A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [Algebra.IsQuadraticExtension E F]
  [DivisionRing A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [FiniteDimensional F A] [Algebra.IsCentral F A]
  [Algebra E (Adeles F)] [IsScalarTower E F (Adeles F)]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)

set_option hygiene false in
local notation "Gd" => divisionGroup (E := F) (A := A)
set_option hygiene false in
local notation "AG" => AdelicGroupPoints F Gd
set_option hygiene false in
local notation "Nd" => normOneSubgroup F Gd
set_option hygiene false in
local notation "Γ" => rationalNormOneSubgroup F Gd
set_option hygiene false in
local notation "θN" =>
  MulEquiv.toMonoidHom (ContinuousMulEquiv.toMulEquiv (divisionNormOneInvolution D))
set_option hygiene false in
local notation "s" => D.involution.baseChange (Adeles E)
set_option hygiene false in
local notation "coord" => divisionAdelicTensorUnitsEquiv (E := E) (F := F) (A := A)

private local instance obstructedNormCentralizerFinite (δ : Aˣ)
    [Fact (IsRegular F A (D.involution.twistedNorm δ))] :
    FiniteDimensional E (D.involution.normCentralizer δ) :=
  regularNormCentralizer_finite D.toSecondKindInvolution δ
private local instance obstructedFixedFieldNumberField (δ : Aˣ)
    [Fact (IsRegular F A (D.involution.twistedNorm δ))] :
    NumberField (regularNormFixedField D.toSecondKindInvolution δ) :=
  NumberField.of_module_finite E _

open Classical in
/-- Keep the quotient measure for unitary norms. The zero measure records the omission
of other fibres from the total weight comparison. -/
def unitaryFibreMeasure (δ : Aˣ)
    (ν : Measure (LeftQuotient (divisionNormOneFibreCentralizer D δ))) :
    Measure (LeftQuotient (divisionNormOneFibreCentralizer D δ)) :=
  if D.involution.twistedNorm δ ∈ D.involution.unitary then ν else 0

omit [Algebra.IsCentral F A] in
theorem unitaryFibreMeasure_of_mem (δ : Aˣ)
    (ν : Measure (LeftQuotient (divisionNormOneFibreCentralizer D δ)))
    (ha : D.involution.twistedNorm δ ∈ D.involution.unitary) :
    unitaryFibreMeasure D δ ν = ν := ite_eq_left ha

theorem divisionFibreTotalWeight_unitaryFibreMeasure_of_notMem (δ : Aˣ)
    [Fact (IsRegular F A (D.involution.twistedNorm δ))]
    (ν : Measure (LeftQuotient (divisionNormOneFibreCentralizer D δ))) (f : Nd → ℂ)
    (ha : D.involution.twistedNorm δ ∉ D.involution.unitary) :
    divisionFibreTotalWeight D δ (unitaryFibreMeasure D δ ν) f = 0 := by
  have hz {H H' : Subgroup Nd} (e : H' = H) : transportOrbitQuotientMeasure e 0 = 0 := by
    subst H
    rfl
  rw [unitaryFibreMeasure, ite_eq_right ha, divisionFibreTotalWeight]
  apply finsum_eq_zero_of_forall_eq_zero
  intro q
  unfold divisionNormOneFibreClassWeight
  split
  · rw [divisionNormOneFibreOrbitalIntegral, hz, twistedOrbitalIntegral, integral_zero_measure]
  · rfl

variable
  (hdiv : D.IsDivision) (hG : IsConnectedReductive Gd) (S : Finset (Place F))
  (fLocal : (j : Place F) → PlaceGroupPoints F Gd j → ℂ)
  (U : (j : Place F) → Subgroup (PlaceGroupPoints F Gd j))
  (f : C_c(AG, ℂ)) (hf : IsAdelicFactorization F S fLocal U f)
  (μreal : Measure (ComplexGroup n)) [μreal.IsHaarMeasure]
  [(Measure.haar : Measure Nd).IsMulLeftInvariant] (t : ℂ)
  (r : ContributingTwistedClasses Γ θN (canonicalNormOneTest F Gd hG f))
  (hexp : SimpleTraceGeometricExpansion Γ θN (Measure.haar : Measure Nd)
    (canonicalNormOneTest F Gd hG f) t r.representative)
  (δ : Fin r.count → Aˣ) [∀ k, Fact (IsRegular F A (D.involution.twistedNorm (δ k)))]
  (hδ : ∀ k, (s).twistedNorm (coord (r.representative k : Nd).val) =
    (s).twistedNorm (baseChangeUnit (Adeles E) (δ k)))
  [∀ j, MeasurableSpace (LeftQuotient (twistedCentralizer θN (r.representative j : Nd)))]
  [∀ j, BorelSpace (LeftQuotient (twistedCentralizer θN (r.representative j : Nd)))]
  [∀ j, MeasurableSpace (LeftQuotient ((rationalNormOneSubgroup F Gd).subgroupOf
    (twistedCentralizer θN (r.representative j : Nd))))]
  [∀ j, BorelSpace (LeftQuotient ((rationalNormOneSubgroup F Gd).subgroupOf
    (twistedCentralizer θN (r.representative j : Nd))))]
  (μCj : ∀ j, Measure (twistedCentralizer θN (r.representative j : Nd)))
  [∀ j, (μCj j).IsMulRightInvariant] [∀ j, IsFiniteMeasureOnCompacts (μCj j)]
  [∀ j, (μCj j).IsOpenPosMeasure]
  (νC : ∀ j, Measure (LeftQuotient (twistedCentralizer θN (r.representative j : Nd))))
  (νD : ∀ j, Measure (LeftQuotient ((rationalNormOneSubgroup F Gd).subgroupOf
    (twistedCentralizer θN (r.representative j : Nd)))))
  (hνC : ∀ j, IsCompatible (twistedCentralizer θN (r.representative j : Nd))
    (Measure.haar : Measure Nd) (μCj j) (νC j))
  (hνD : ∀ j, IsCompatible ((rationalNormOneSubgroup F Gd).subgroupOf
    (twistedCentralizer θN (r.representative j : Nd))) (μCj j) Measure.count (νD j))
  (μC : ∀ k, Measure (divisionNormOneFibreCentralizer D (δ k)))
  [∀ k, (μC k).IsHaarMeasure] [∀ k, (μC k).Regular] [∀ k, (μC k).IsMulRightInvariant]
  (ν : ∀ k, Measure (LeftQuotient (divisionNormOneFibreCentralizer D (δ k))))
  (hν : ∀ k, IsCompatible (divisionNormOneFibreCentralizer D (δ k))
    (Measure.haar : Measure Nd) (μC k) (ν k))
  (νΓ : ∀ k, Measure (LeftQuotient
    ((rationalNormOneSubgroup F Gd).subgroupOf (divisionNormOneFibreCentralizer D (δ k)))))
  (hνΓ : ∀ k, IsCompatible
    ((rationalNormOneSubgroup F Gd).subgroupOf (divisionNormOneFibreCentralizer D (δ k)))
    (μC k) Measure.count (νΓ k))

include hdiv hf hexp hδ hνC hνD hν hνΓ

/-- The canonical twisted geometric expansion with sign invariance on unitary
fibres and real obstructions on the remaining rational fibres. -/
theorem canonicalExpansion_eq_sum_unitaryFibre_half_of_signInvariant
    (hsign : ∀ k, D.involution.twistedNorm (δ k) ∈ D.involution.unitary →
      HasRealSignInvariantFibreIntegrals D (δ k) (ν k) (canonicalNormOneTest F Gd hG f))
    (ho : ∀ k, D.involution.twistedNorm (δ k) ∉ D.involution.unitary →
      ∀ x : Nd, x ∈ Γ → (s).twistedNorm (coord x.val) =
          (s).twistedNorm (baseChangeUnit (Adeles E) (δ k)) →
        HasObstructedRealFactor D S fLocal x.val) :
    t = ∑ k ∈ divisionFibreRepresentatives D δ r.representative,
      ((νΓ k Set.univ).toReal : ℂ) *
        (divisionFibreTotalWeight D (δ k) (unitaryFibreMeasure D (δ k) (ν k))
          (canonicalNormOneTest F Gd hG f) / 2) := by
  classical
  let φ := canonicalNormOneTest F Gd hG f
  obtain ⟨-, -, ht⟩ := hexp μCj νC νD hνC hνD
  rw [ht]
  change ∑ j, twistedOrbitalTerm Γ θN (r.representative j : Nd) (νC j) (νD j) φ = _
  rw [sum_eq_sum_divisionFibreRepresentatives D δ r.representative hδ]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases ha : D.involution.twistedNorm (δ k) ∈ D.involution.unitary
  · rw [unitaryFibreMeasure_of_mem D _ _ ha, divisionFibreTotalWeight]
    obtain ⟨w, hw, hs⟩ := hsign k ha
    obtain ⟨T, hT, heq⟩ := exists_sum_fibre_twistedOrbitalTerm_eq_half D (δ k) Measure.haar
      (μC k) (ν k) (hν k) φ hdiv hG w hw hs r.representative r.distinct r.covers μCj νC νD
      hνC hνD (νΓ k) (hνΓ k)
    rw [heq, finsum_eq_sum_of_support_subset _ (fun q hq => (hT q).mpr hq)]
  · rw [divisionFibreTotalWeight_unitaryFibreMeasure_of_notMem D _ _ _ ha, zero_div, mul_zero]
    apply Finset.sum_eq_zero
    intro j hj
    obtain ⟨q, hx, hc⟩ := (mem_divisionFibreIndices D (δ k) r.representative j).mp hj
    have hC := divisionNormOne_twistedCentralizer_eq_fibreCentralizer D (δ k) _ hx
    obtain ⟨-, h⟩ := twistedOrbitalTerm_eq_of_twistedCentralizer_eq Γ θN
      (divisionNormOneInvolution D).continuous hc hC Measure.haar (μCj j) (hνC j) (hνD j)
      (μC k) (hν k) (hνΓ k)
    have hxr : rationalNormOne F Gd q ∈ Γ := ⟨q, rfl⟩
    have hz := divisionNormOneFibreOrbitalIntegral_eq_zero_of_obstructedRealFactor D S fLocal U
      f hf (δ k) hG (μC k) (ν k) (hν k) _ hxr hx (ho k ha _ hxr hx)
    exact (h φ).trans ((congrArg (_ * ·) hz).trans (mul_zero _))

/-- The canonical twisted geometric expansion with real sign data only on unitary
fibres and an obstructed real factor at every rational point of each remaining fibre. -/
theorem canonicalExpansion_eq_sum_unitaryFibre_half
    (hsign : ∀ k, D.involution.twistedNorm (δ k) ∈ D.involution.unitary →
      ∃ (w : NumberField.InfinitePlace
        (regularNormFixedField D.toSecondKindInvolution (δ k)))
      (v : NumberField.InfinitePlace F)
      (e : PlaceGroupPoints F (divisionGroup (E := F) (A := A)) (.inl v) ≃ₜ* ComplexGroup n)
      (τ : AlgebraInvolution ℝ (MatrixAlgebra n)),
      w.IsReal ∧ IsDivisionPlaceChart D v e τ ∧
      v.comap (algebraMap E F) = infinitePlaceBelow (K := E) w ∧ (.inl v : Place F) ∈ S ∧
      HasEllipticTwistedOrbitalIntegrals τ μreal (fLocal (.inl v) ∘ e.symm) ∧
      ∀ x : Nd, x ∈ Γ → (s).twistedNorm (coord x.val) =
          (s).twistedNorm (baseChangeUnit (Adeles E) (δ k)) →
        ComplexPlaceTwistedData τ μreal (e (atPlace F Gd (.inl v) x.val)))
    (ho : ∀ k, D.involution.twistedNorm (δ k) ∉ D.involution.unitary →
      ∀ x : Nd, x ∈ Γ → (s).twistedNorm (coord x.val) =
          (s).twistedNorm (baseChangeUnit (Adeles E) (δ k)) →
        HasObstructedRealFactor D S fLocal x.val) :
    t = ∑ k ∈ divisionFibreRepresentatives D δ r.representative,
      ((νΓ k Set.univ).toReal : ℂ) *
        (divisionFibreTotalWeight D (δ k) (unitaryFibreMeasure D (δ k) (ν k))
          (canonicalNormOneTest F Gd hG f) / 2) := by
  refine canonicalExpansion_eq_sum_unitaryFibre_half_of_signInvariant D hdiv hG S fLocal U f hf
    t r hexp δ hδ μCj νC νD hνC hνD μC ν hν νΓ hνΓ (fun k ha => ?_) ho
  let φ := canonicalNormOneTest F Gd hG f
  obtain ⟨w, v, e, τ, hw, he, hv, hi, hφ, hdata⟩ := hsign k ha
  have hs := divisionNormOneFibreOrbitalIntegral_signUnit_mul_of_rational D (δ k)
    Measure.haar (μC k) (ν k) (hν k) φ hdiv hG w hw fun x hxr hx =>
      divisionNormOneFibreOrbitalIntegral_signUnit_mul_canonical D (δ k) w v e τ hdiv hG he hv
        S hi fLocal U f hf μreal hφ (μC k) (ν k) (hν k) x hx
        (divisionFibreSignData_of_rational D (δ k) w he hdiv hG hv μreal f (μC k) x hxr hx
          (hdata x hxr hx).1 (hdata x hxr hx).2)
  exact ⟨w, hw, hs⟩

end Canonical

end Langlands.Shimura.HarrisClozel
