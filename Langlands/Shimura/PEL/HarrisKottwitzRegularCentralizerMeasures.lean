import Langlands.JacquetLanglands.RegularDivisionParameters
import Langlands.Shimura.PEL.HarrisKottwitzProductHaar
import Langlands.Shimura.PEL.HarrisKottwitzRegularGeometricSide

/-! # Transporting centralizer measures for regular Harris classes -/

noncomputable section

open NumberField MeasureTheory Topology
open Langlands.BaseChange Langlands.Global Langlands.QuotientIntegration Langlands.TraceFormula
open Langlands.Shimura.AlgebraInvolution Langlands.Shimura.KottwitzReal
open Langlands.Shimura.PEL.KottwitzPointCount

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

namespace Langlands.Shimura.KottwitzGlobal

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace
attribute [local instance] finiteAdelicBorel

private local instance {B : Type} [Ring B] [Algebra ℚ B] (s : AlgebraInvolution ℚ B) :
    BorelSpace s.FiniteAdelicPoints := ⟨rfl⟩

variable {E K A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field K] [NumberField K] [IsTotallyComplex K]
  [Algebra E K] [Algebra.IsQuadraticExtension E K] [Ring A]
  [Algebra E A] [Algebra K A] [IsScalarTower E K A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A] [Module.Finite ℚ A]
  {n : ℕ} (D : CentralSimpleUnitaryData E K A n)

local notation "σ" => D.rationalInvolution
local notation "τ" γ:max => (σ).similitudeCentralizerInvolution γ
local notation "B" γ:max => (σ).similitudeCentralizerAlgebra γ
local notation "H" => QuotientPoints σ

omit [IsScalarTower E K A] [IsScalarTower ℚ K A] [Module.Finite ℚ A] in
/-- In the division case a regular rational similitude has a commutative
centralizer algebra. -/
theorem regularCentralizer_mul_comm (hdiv : D.IsDivision) {γ : (σ).similitudes}
    (hγ : IsRegularRational D γ) (x y : B γ) : x * y = y * x := by
  let := D.divisionRingOfIsDivision hdiv
  let := D.finite
  let := D.central
  let a := (σ).underlyingUnit γ
  have hx : Commute x.val (a : A) :=
    ((σ).mem_similitudeCentralizerAlgebra_iff γ x.val |>.mp x.property).symm
  have hy : Commute (a : A) y.val :=
    (σ).mem_similitudeCentralizerAlgebra_iff γ y.val |>.mp y.property
  obtain ⟨c, hc⟩ := Langlands.JacquetLanglands.exists_sum_pow_of_commute_regular_division K A hγ hx
  apply Subtype.ext
  change Commute x.val y.val
  rw [hc]
  exact Commute.sum_left _ _ _ fun i _ => (hy.pow_left (i : ℕ)).smul_left (c i)

omit [IsScalarTower E K A] [IsScalarTower ℚ K A] [Module.Finite ℚ A] in
/-- Regularity is preserved by geometric conjugacy of rational similitudes
in the division case. -/
theorem isRegularRational_of_geometricConjugacy (hdiv : D.IsDivision)
    {γ η : (σ).similitudes} (h : (σ).IsGeometricallyConjugate γ η)
    (hγ : IsRegularRational D γ) : IsRegularRational D η := by
  let := D.divisionRingOfIsDivision hdiv
  let := D.finite
  let := D.central
  obtain ⟨d, hd, _⟩ := D.exists_conj_commute_of_isGeometricallyConjugate hdiv h
  have hpoly :
      Langlands.CentralSimple.reducedCharpoly K A ((σ).underlyingUnit η : A) =
        Langlands.CentralSimple.reducedCharpoly K A ((σ).underlyingUnit γ : A) := by
    rw [hd]
    simpa only [inv_inv] using
      Langlands.JacquetLanglands.reducedCharpoly_unit_conj K A d⁻¹ ((σ).underlyingUnit γ)
  change (Langlands.CentralSimple.reducedCharpoly K A ((σ).underlyingUnit η : A)).Separable
  rw [hpoly]
  exact hγ

omit [IsScalarTower E K A] [IsScalarTower ℚ K A] [Module.Finite ℚ A] in
/-- A geometric conjugacy between regular rational similitudes induces an
involution-preserving rational isomorphism of their centralizer algebras. -/
theorem nonempty_regularCentralizerTransport (hdiv : D.IsDivision)
    {γ η : (σ).similitudes} (h : (σ).IsGeometricallyConjugate γ η)
    (hγ : IsRegularRational D γ) :
    Nonempty (RegularCentralizerTransport D γ η) := by
  obtain ⟨d, hd, hc⟩ := D.exists_conj_commute_of_isGeometricallyConjugate hdiv h
  refine ⟨⟨d, hd, fun b => ?_⟩⟩
  let m := (σ).centralizerGramUnit γ d hc
  have hm := (σ).centralizerGramUnit_fixed γ d hc
  have ht : (τ γ).hermitianTwist m hm b = (τ γ) b := by
    change (↑m⁻¹ : B γ) * (τ γ) b * (m : B γ) = _
    rw [mul_assoc, regularCentralizer_mul_comm D hdiv hγ ((τ γ) b) (m : B γ), ← mul_assoc,
      Units.inv_mul, one_mul]
  have he := similitudeCentralizerConj_involution σ γ η d hd hc b
  change (σ).similitudeCentralizerConj γ η d hd ((τ γ).hermitianTwist m hm b) = _ at he
  simpa only [ht] using he

omit [IsScalarTower E K A] [IsScalarTower ℚ K A] [Module.Finite ℚ A] in
/-- A regular rational point is geometrically conjugate to the representative
of its rational stable class. -/
theorem exists_regularRationalStableClass {γ : (σ).similitudes} (hγ : IsRegularRational D γ) :
    ∃ a : RegularRationalStableClass D, (σ).IsGeometricallyConjugate a.representative.val γ := by
  let a : RegularRationalStableClass D := Quotient.mk _ ⟨γ, hγ⟩
  exact ⟨a, Quotient.exact (Quotient.out_eq a)⟩

variable [IsCMField K] {L : Type} [Field L] [NumberField L] [IsCMField L]
  [Algebra.IsQuadraticExtension ℚ L] [Algebra L K] {τ₀ : L →+* ℂ}
  (C : HarrisSignatureCharts D.toSecondKindInvolution n (harrisCMSection E (algebraMap L K) τ₀))

include C in
/-- The product Haar measure of a regular reference torus and its rational
quotient measure give compatible geometric measures at a rational lift. -/
theorem exists_regularGeometricOrbitalData (hdiv : D.IsDivision)
    {p : ℕ} [Fact p.Prime] {a : RegularRationalStableClass D}
    (M : RegularStableCentralizerMeasures D a p)
    {γ : (σ).similitudes} (hγ : (σ).IsGeometricallyConjugate a.representative.val γ)
    (μH : Measure H) [μH.IsHaarMeasure] [μH.IsMulRightInvariant] :
    Nonempty (RegularGeometricOrbitalData D M μH γ) := by
  let : IsSimpleRing A := D.simple
  let : LocallyCompactSpace H := quotientPoints_locallyCompactSpace D C
  let : PolishSpace H := quotientPoints_polishSpace D C
  let : DiscreteTopology (rationalSubgroup σ) :=
    SetLike.isDiscrete_iff_discreteTopology.mp (isDiscrete_rationalSubgroup D C)
  let : CompactSpace (LeftQuotient (rationalSubgroup σ)) :=
    compactSpace_rationalQuotient D C hdiv
  obtain ⟨e⟩ := nonempty_regularCentralizerTransport D hdiv
    (M.sameClass.symm.trans hγ)
    (isRegularRational_of_geometricConjugacy D hdiv M.sameClass a.representative.property)
  let Z := centralizer σ γ
  let Λ := rationalCentralizer σ γ
  let f := e.adelicEquiv
  have hZ : IsClosed (Z : Set H) := isClosed_twistedCentralizer_id _
  let : LocallyCompactSpace Z := hZ.locallyCompactSpace
  let : PolishSpace Z := hZ.polishSpace
  let : SecondCountableTopology (τ M.reference).SlicePoints := f.toHomeomorph.secondCountableTopology
  let : SecondCountableTopology ((τ M.reference).realSlice × (τ M.reference).FiniteAdelicPoints) :=
    inferInstanceAs (SecondCountableTopology (τ M.reference).SlicePoints)
  let : SecondCountableTopology (τ M.reference).realSlice := secondCountableTopology_normOne _
  let : SecondCountableTopology (τ M.reference).FiniteAdelicPoints :=
    (isEmbedding_prodMkRight (1 : (τ M.reference).realSlice)).secondCountableTopology
  let : M.real.IsHaarMeasure := M.realHaar
  let : M.finite.product.IsHaarMeasure := M.finite.haar
  let μ := sliceProductMeasure (τ M.reference) M.real M.finite.product
  let : μ.IsHaarMeasure :=
    (isSliceProductHaar_sliceProductMeasure (τ M.reference) M.real M.finite.product).haar
  let μZ : Measure Z := μ.map f
  let : μZ.IsHaarMeasure := f.isHaarMeasure_map μ
  let r : rationalSubgroup σ := ⟨rationalPoint σ γ, ⟨γ, rfl⟩⟩
  let : DiscreteTopology Λ := discreteTopology_subgroupOf (rationalSubgroup σ) Z
  let : (Measure.haar : Measure Z).IsMulRightInvariant := compactDiscreteQuotientHaarRightInvariant Z Λ
    (SetLike.isDiscrete_iff_discreteTopology.mpr inferInstance)
    (compactSpace_rationalCentralizer_of_compact (rationalSubgroup σ) r)
  let : μZ.IsMulRightInvariant := by
    rw [Measure.isMulLeftInvariant_eq_smul μZ (Measure.haar : Measure Z)]
    infer_instance
  obtain ⟨ν, hν⟩ := compatibleMeasureExists Z hZ μH μZ
  let b := (σ).similitudeCentralizerConj M.reference γ e.conjugator e.conjugates
  let g := similitudeAdelicSliceEquiv (τ M.reference) (τ γ) b e.intertwines
  have hf : (τ M.reference).rationalSliceSubgroup.map f.toMonoidHom = Λ := by
    change (τ M.reference).rationalSliceSubgroup.map
      ((centralizerSliceProductEquiv σ γ).toMonoidHom.comp g.toMonoidHom) = Λ
    rw [← Subgroup.map_map, similitudeAdelicSliceEquiv_map_rational,
      centralizerSliceProductEquiv_map_rational]
  let q := LeftCosetSpace.congrHomeomorph (τ M.reference).rationalSliceSubgroup Λ f hf
  have hq : IsCompatible Λ μZ Measure.count (M.rational.map q) :=
    isCompatible_map_count f hf μ M.rational M.rationalCompatible
  exact ⟨⟨e, ⟨μZ, inferInstance, inferInstance, inferInstance, ν, M.rational.map q, hν, hq⟩, rfl⟩⟩

include C in
/-- Keep a geometric family's rational representatives and give each regular
representative the measures transported from its stable class. -/
theorem exists_geometricSide_of_regularCentralizerMeasures (hdiv : D.IsDivision)
    {p : ℕ} [Fact p.Prime]
    (M : ∀ a : RegularRationalStableClass D, RegularStableCentralizerMeasures D a p)
    {μH : Measure H} [μH.IsHaarMeasure] [μH.IsMulRightInvariant]
    {fInf : (σ).Points ℝ → ℂ} {φ : (σ).FiniteAdelicPoints → ℂ}
    (Γ : GeometricSide σ μH fInf φ) :
    ∃ S : GeometricSide σ μH fInf φ,
      ∀ i, IsRegularRational D (S.rep i) →
        ∃ a : RegularRationalStableClass D,
          (σ).IsGeometricallyConjugate a.representative.val (S.rep i) ∧
          ∃ e : RegularCentralizerTransport D (M a).reference (S.rep i),
            S.centralizerMeasure i =
              (sliceProductMeasure (τ (M a).reference) (M a).real (M a).finite.product).map
                e.adelicEquiv := by
  classical
  have hd (i : Fin Γ.count) :
      ∃ d : TwistedGeometricMeasures (rationalSubgroup σ) (MonoidHom.id H)
          (rationalPoint σ (Γ.rep i)) μH,
        IsRegularRational D (Γ.rep i) →
          ∃ a : RegularRationalStableClass D,
            (σ).IsGeometricallyConjugate a.representative.val (Γ.rep i) ∧
            ∃ e : RegularCentralizerTransport D (M a).reference (Γ.rep i),
              d.centralizer =
                (sliceProductMeasure (τ (M a).reference) (M a).real (M a).finite.product).map
                  e.adelicEquiv := by
    by_cases hr : IsRegularRational D (Γ.rep i)
    · obtain ⟨a, ha⟩ := exists_regularRationalStableClass D hr
      obtain ⟨J⟩ := exists_regularGeometricOrbitalData D C hdiv (M a) ha μH
      exact ⟨J.measures, fun _ => ⟨a, ha, J.transport, J.centralizer_eq⟩⟩
    · exact ⟨Γ.termMeasures i, fun h => (hr h).elim⟩
  choose d hd using hd
  exact ⟨{
    count := Γ.count
    rep := Γ.rep
    distinct := Γ.distinct
    covers := Γ.covers
    centralizerMeasure := fun i => (d i).centralizer
    rightInvariant := fun i => (d i).rightInvariant
    finiteOnCompacts := fun i => (d i).finiteOnCompacts
    openPos := fun i => (d i).openPos
    quotientMeasure := fun i => (d i).orbital
    rationalQuotientMeasure := fun i => (d i).rational
    compatible := fun i => (d i).orbital_compatible
    rationalCompatible := fun i => (d i).rational_compatible }, hd⟩

end Langlands.Shimura.KottwitzGlobal
