import Langlands.Shimura.PEL.HarrisKottwitzRegularOrbitMeasures
import Langlands.Shimura.PEL.HarrisKottwitzGeometricInvariance
import Langlands.Shimura.PEL.RightFrame.HarrisTaylorCMKottwitzRegularLiftOrbitalComparison

/-! # Conjugacy invariance of regular geometric terms -/

noncomputable section

open NumberField MeasureTheory Topology
open Langlands.BaseChange Langlands.Global Langlands.QuotientIntegration Langlands.TraceFormula
open Langlands.Shimura.AlgebraInvolution Langlands.Shimura.KottwitzReal
open Langlands.Shimura.PEL.KottwitzPointCount

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1500000

namespace Langlands.Shimura.KottwitzGlobal

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace finiteAdelicBorel

private local instance {B : Type} [Ring B] [Algebra ℚ B] (τ : AlgebraInvolution ℚ B) :
    BorelSpace τ.FiniteAdelicPoints := ⟨rfl⟩

variable {E K A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field K] [NumberField K] [IsTotallyComplex K]
  [Algebra E K] [Algebra.IsQuadraticExtension E K] [Ring A]
  [Algebra E A] [Algebra K A] [Algebra ℚ A] [IsScalarTower ℚ E A]
  [Module.Finite ℚ A] {n : ℕ} (D : CentralSimpleUnitaryData E K A n)

local notation "s" => D.rationalInvolution
local notation "τ" x:max => (s).similitudeCentralizerInvolution x
local notation "H" => QuotientPoints s
local notation "Gℝ" => (s).Points ℝ
local notation "Gf" => (s).FiniteAdelicPoints
local notation "atReal" => (s).diagonalPoints ℝ
local notation "atFinite" => (s).finiteAdelicDiagonal

omit [Module.Finite ℚ A] in
private theorem exists_sliceConjugator {γ η : (s).similitudes}
    (hr : IsConj (atReal γ) (atReal η)) (hf : IsConj (atFinite γ) (atFinite η)) :
    ∃ z : H, z.1.val⁻¹ * atReal γ * z.1.val = atReal η ∧ z.2⁻¹ * atFinite γ * z.2 = atFinite η := by
  obtain ⟨r, hr⟩ := isConj_iff.mp hr
  obtain ⟨f, hf⟩ := isConj_iff.mp hf
  let x := normalized s r
  let t := scalarPoint s (scale s r)
  have ht : t * x.val = r := scalarPoint_mul_normalized s r
  have hc : Commute (x.val * atReal γ * x.val⁻¹) t :=
    Subgroup.mem_center_iff.mp (scalarCentral s (scale s r)).property _
  refine ⟨(x⁻¹, f⁻¹), ?_, by simpa only [inv_inv] using hf⟩
  change x.val⁻¹⁻¹ * atReal γ * x.val⁻¹ = atReal η
  rw [inv_inv, ← hr, ← ht, mul_inv_rev]
  symm
  calc
    _ = t * (x.val * atReal γ * x.val⁻¹) * t⁻¹ := by simp only [mul_assoc]
    _ = _ := by rw [← hc.eq, mul_assoc, mul_inv_cancel, mul_one]

omit [Module.Finite ℚ A] in
private theorem rationalPoint_conj_of_components {γ η : (s).similitudes} (z : H)
    (hr : z.1.val⁻¹ * atReal γ * z.1.val = atReal η)
    (hf : z.2⁻¹ * atFinite γ * z.2 = atFinite η) :
    twistedConj (MonoidHom.id H) z (rationalPoint s γ) = rationalPoint s η := by
  refine Prod.ext ?_ hf
  change z.1⁻¹ * normalizedHom s (atReal γ) * z.1 = normalizedHom s (atReal η)
  have hz : normalizedHom s z.1.val = z.1 := by
    simpa using normalized_scalarPoint_mul_normOne s 1 z.1
  simpa only [_root_.map_mul, _root_.map_inv, hz] using congrArg (normalizedHom s) hr

omit [Module.Finite ℚ A] in
private theorem orbitTest_eq_of_realConj {γ η : (s).similitudes}
    (hr : IsConj (atReal γ) (atReal η)) (fInf : Gℝ → ℂ) (φ : Gf → ℂ) :
    orbitTest s fInf φ γ = orbitTest s fInf φ η := by
  obtain ⟨z, hz⟩ := isConj_iff.mp hr
  have hm : multiplier s (atReal η) = multiplier s (atReal γ) := by
    rw [← hz, _root_.map_mul, _root_.map_mul, _root_.map_inv, mul_right_comm, mul_inv_cancel, one_mul]
  have h : scale s (atReal η) = scale s (atReal γ) := by
    apply Units.ext
    change Real.sqrt |(multiplier s (atReal η) : ℝ)| = Real.sqrt |(multiplier s (atReal γ) : ℝ)|
    rw [hm]
  funext w
  unfold orbitTest
  rw [h]

omit [Module.Finite ℚ A] in
/-- An orbit meeting the test function is preserved under ordinary
conjugacy at the real and finite adelic components. -/
theorem exists_ne_zero_orbitTest_of_real_finite_conj (fInf : Gℝ → ℂ) (φ : Gf → ℂ)
    {γ η : (s).similitudes} (hr : IsConj (atReal γ) (atReal η))
    (hf : IsConj (atFinite γ) (atFinite η))
    (h : ∃ z : H, orbitTest s fInf φ γ (z⁻¹ * rationalPoint s γ * z) ≠ 0) :
    ∃ z : H, orbitTest s fInf φ η (z⁻¹ * rationalPoint s η * z) ≠ 0 := by
  obtain ⟨z, hzr, hzf⟩ := exists_sliceConjugator D hr hf
  obtain ⟨x, hx⟩ := h
  refine ⟨z⁻¹ * x, ?_⟩
  rw [← orbitTest_eq_of_realConj D hr fInf φ, ← rationalPoint_conj_of_components D z hzr hzf]
  change orbitTest s fInf φ γ
    ((z⁻¹ * x)⁻¹ * (z⁻¹ * rationalPoint s γ * z) * (z⁻¹ * x)) ≠ 0
  convert hx using 2
  group

omit [Module.Finite ℚ A] in
private theorem regularLiftAdelicEquiv_eq_conj (hD : D.IsDivision) {ρ γ η : (s).similitudes}
    (hρ : IsRegularRational D ρ)
    (eγ : RegularCentralizerTransport D ρ γ) (eη : RegularCentralizerTransport D ρ η)
    (z : H) (hr : z.1.val⁻¹ * atReal γ * z.1.val = atReal η)
    (hf : z.2⁻¹ * atFinite γ * z.2 = atFinite η) (x : (τ ρ).SlicePoints) :
    (RegularCentralizerTransport.adelicEquiv D eη x).val =
      z⁻¹ * (RegularCentralizerTransport.adelicEquiv D eγ x).val * z := by
  apply Prod.ext
  · apply Subtype.ext
    change ((s).similitudeCentralizerPointsEquiv η ℝ (eη.pointsContinuousEquiv ℝ x.1.val)).val =
      z.1.val⁻¹ * ((s).similitudeCentralizerPointsEquiv γ ℝ
        (eγ.pointsContinuousEquiv ℝ x.1.val)).val * z.1.val
    exact regularLiftCentralizer_eq_conj hD hρ eγ eη z.1.val⁻¹
      (by rwa [inv_inv]) x.1.val |>.trans (by rw [inv_inv])
  · change ((s).similitudeCentralizerPointsEquiv η (FiniteAdeles ℚ)
        (eη.pointsContinuousEquiv (FiniteAdeles ℚ) x.2)).val =
      z.2⁻¹ * ((s).similitudeCentralizerPointsEquiv γ (FiniteAdeles ℚ)
        (eγ.pointsContinuousEquiv (FiniteAdeles ℚ) x.2)).val * z.2
    exact regularLiftCentralizer_eq_conj hD hρ eγ eη z.2⁻¹
      (by rwa [inv_inv]) x.2 |>.trans (by rw [inv_inv])

/-- Compatible measures transported from the same regular reference centralizer
give the same geometric term throughout an ordinary adelic class. -/
theorem RegularGeometricOrbitalData.term_eq_of_real_finite_conj
    (hD : D.IsDivision) {p : ℕ} [Fact p.Prime] {a : RegularRationalStableClass D}
    {M : RegularStableCentralizerMeasures D a p} {μH : Measure H} [μH.IsMulLeftInvariant]
    {γ η : (s).similitudes} (mγ : RegularGeometricOrbitalData D M μH γ)
    (mη : RegularGeometricOrbitalData D M μH η)
    (hr : IsConj (atReal γ) (atReal η)) (hf : IsConj (atFinite γ) (atFinite η))
    (fInf : Gℝ → ℂ) (φ : Gf → ℂ) :
    mγ.measures.term (orbitTest s fInf φ γ) = mη.measures.term (orbitTest s fInf φ η) := by
  let : IsSimpleRing A := D.simple
  let : T2Space H := (s).slicePoints_t2Space
  let : LocallyCompactSpace H := (s).slicePoints_locallyCompactSpace
  let : PolishSpace H := quotientPoints_polishSpace_of_slice s
  have hρ := isRegularRational_of_geometricConjugacy D hD M.sameClass a.representative.property
  obtain ⟨z, hzr, hzf⟩ := exists_sliceConjugator D hr hf
  have hδ := rationalPoint_conj_of_components D z hzr hzf
  let c := centralizerConjOfEq z (rationalPoint s γ) (rationalPoint s η) hδ
  let q := centralizerQuotientConjOfEq z (rationalPoint s γ) (rationalPoint s η) hδ
  have hc : (mη.transport.adelicEquiv : (τ M.reference).SlicePoints → centralizer s η) =
      c ∘ mγ.transport.adelicEquiv := by
    funext x
    exact Subtype.ext (regularLiftAdelicEquiv_eq_conj D hD hρ mγ.transport mη.transport z hzr hzf x)
  have hcmeas : Measurable (c : centralizer s γ → centralizer s η) := c.continuous.measurable
  have hγmeas : Measurable (mγ.transport.adelicEquiv :
      (τ M.reference).SlicePoints → centralizer s γ) := mγ.transport.adelicEquiv.continuous.measurable
  have hμ : mη.measures.centralizer = mγ.measures.centralizer.map c := by
    rw [mη.centralizer_eq, mγ.centralizer_eq, hc, Measure.map_map hcmeas hγmeas]
  let : mγ.measures.centralizer.IsMulRightInvariant := mγ.measures.rightInvariant
  let : mη.measures.centralizer.IsMulRightInvariant := mη.measures.rightInvariant
  let : IsFiniteMeasureOnCompacts mη.measures.centralizer := mη.measures.finiteOnCompacts
  let : mη.measures.centralizer.IsOpenPosMeasure := mη.measures.openPos
  have transfer {μ₁ μ₂ : Measure (centralizer s η)} [μ₁.IsMulRightInvariant]
      [μ₂.IsMulRightInvariant] (h : μ₁ = μ₂)
      (hm : IsCompatible (centralizer s η) μH μ₂ (mγ.measures.orbital.map q)) :
      IsCompatible (centralizer s η) μH μ₁ (mγ.measures.orbital.map q) := by
    subst μ₂
    exact hm
  have hq : IsCompatible (centralizer s η) μH mη.measures.centralizer (mγ.measures.orbital.map q) := by
    let : (mγ.measures.centralizer.map c).IsMulRightInvariant :=
      isMulRightInvariant_map c mγ.measures.centralizer
    exact transfer hμ
      (isCompatible_centralizerQuotientConjOfEq _ _ _ hδ μH _ _ mγ.measures.orbital_compatible)
  have heq : mη.measures.orbital = mγ.measures.orbital.map q :=
    mη.measures.orbital_compatible.unique (isClosed_twistedCentralizer_id _) hq
  change ((mγ.measures.rational Set.univ).toReal : ℂ) *
      orbitalIntegral (rationalPoint s γ) mγ.measures.orbital (orbitTest s fInf φ γ) = _
  rw [TwistedGeometricMeasures.term, mγ.covolume_eq_reference D, mη.covolume_eq_reference D,
    ← orbitTest_eq_of_realConj D hr fInf φ, heq]
  exact congrArg (((M.rational Set.univ).toReal : ℂ) * ·)
    (orbitalIntegral_centralizerQuotientConjOfEq _ _ _ hδ mγ.measures.orbital _).symm

/-- The term of a geometric representative agrees with a term at any
rationally conjugate point computed using compatible geometric measures. -/
theorem GeometricSide.term_eq_of_rational_conj
    {μH : Measure H} [μH.IsMulLeftInvariant] {fInf : Gℝ → ℂ} {φ : Gf → ℂ}
    (S : GeometricSide s μH fInf φ) (i : Fin S.count) {γ : (s).similitudes}
    (h : IsConj (S.rep i) γ)
    (m : TwistedGeometricMeasures (rationalSubgroup s) (MonoidHom.id H) (rationalPoint s γ) μH) :
    S.term i = m.term (orbitTest s fInf φ γ) := by
  let : IsSimpleRing A := D.simple
  let : T2Space H := (s).slicePoints_t2Space
  let : LocallyCompactSpace H := (s).slicePoints_locallyCompactSpace
  let : PolishSpace H := quotientPoints_polishSpace_of_slice s
  let : DiscreteTopology (rationalSubgroup s) := discreteTopology_rationalSubgroup_of_slice s
  let : m.centralizer.IsMulRightInvariant := m.rightInvariant
  let : IsFiniteMeasureOnCompacts m.centralizer := m.finiteOnCompacts
  let : m.centralizer.IsOpenPosMeasure := m.openPos
  obtain ⟨z, hz⟩ := isConj_iff.mp h
  have hδ : IsTwistedConjugate (rationalSubgroup s) (MonoidHom.id H)
      (rationalPoint s (S.rep i)) (rationalPoint s γ) := by
    refine ⟨rationalPoint s z⁻¹, ⟨z⁻¹, rfl⟩, ?_⟩
    simpa only [_root_.map_mul, _root_.map_inv, inv_inv, MonoidHom.id_apply] using
      congrArg (rationalPoint s) hz
  rw [← orbitTest_eq_of_realConj D ((atReal).map_isConj h) fInf φ]
  exact (orbitalTerm_eq_of_isConjugate (rationalSubgroup s) hδ μH
    (S.centralizerMeasure i) (S.compatible i) (S.rationalCompatible i)
    m.centralizer m.orbital_compatible m.rational_compatible).2.2 _

end Langlands.Shimura.KottwitzGlobal
