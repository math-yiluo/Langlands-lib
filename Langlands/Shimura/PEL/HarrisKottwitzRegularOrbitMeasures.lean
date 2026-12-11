import Langlands.Shimura.PEL.HarrisKottwitzRegularCentralizerMeasures
import Langlands.Shimura.Unitary.KottwitzSplitChartTangentHaar
import Langlands.Global.SimilitudeRationalSlice

/-! # Compatible measures for regular geometric terms -/

noncomputable section

open NumberField MeasureTheory Topology
open Langlands.BaseChange Langlands.Global Langlands.QuotientIntegration Langlands.TraceFormula
open Langlands.Shimura.AlgebraInvolution Langlands.Shimura.KottwitzReal
open Langlands.Shimura.PEL.KottwitzPointCount
open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

namespace Langlands.Shimura.KottwitzGlobal

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace finiteAdelicBorel

private local instance {B : Type} [Ring B] [Algebra ℚ B] (s : AlgebraInvolution ℚ B) :
    BorelSpace s.FiniteAdelicPoints := ⟨rfl⟩

variable {A : Type} [Ring A] [Algebra ℚ A] [Module.Finite ℚ A]

/-- The topology of the split-centre quotient is the topology of the adelic slice. -/
theorem quotientPoints_polishSpace_of_slice (s : AlgebraInvolution ℚ A) :
    PolishSpace (QuotientPoints s) := by
  let : T2Space (QuotientPoints s) := s.slicePoints_t2Space
  let : LocallyCompactSpace (QuotientPoints s) := s.slicePoints_locallyCompactSpace
  let : SecondCountableTopology (FiniteAdeles ℚ) := finiteAdeles_secondCountableTopology ℚ
  let : SecondCountableTopology s.FiniteAdelicPoints :=
    KottwitzLocal.points_secondCountableTopology s (FiniteAdeles ℚ)
  let : SecondCountableTopology (normOne s) := secondCountableTopology_normOne s
  let : SecondCountableTopology (QuotientPoints s) :=
    inferInstanceAs (SecondCountableTopology (normOne s × s.FiniteAdelicPoints))
  exact polishSpace_of_locallyCompact_group (QuotientPoints s)

/-- The rational subgroup of the split-centre quotient is the discrete
rational diagonal in the adelic slice. -/
theorem discreteTopology_rationalSubgroup_of_slice [Nontrivial A] (s : AlgebraInvolution ℚ A) :
    DiscreteTopology (rationalSubgroup s) :=
  SetLike.isDiscrete_iff_discreteTopology.mp s.isDiscrete_rationalSliceSubgroup

variable {E K : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field K] [NumberField K] [IsTotallyComplex K]
  [Algebra E K] [Algebra.IsQuadraticExtension E K] [Algebra E A] [Algebra K A]
  [IsScalarTower E K A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
  {n : ℕ} (D : CentralSimpleUnitaryData E K A n)

local notation "s" => D.rationalInvolution
local notation "τ" γ:max => (s).similitudeCentralizerInvolution γ
local notation "B" γ:max => (s).similitudeCentralizerAlgebra γ
local notation "H" => QuotientPoints s

omit [Module.Finite ℚ A] [IsScalarTower E K A] [IsScalarTower ℚ K A] in
/-- Transport of regular centralizer slices identifies their rational diagonals. -/
theorem RegularCentralizerTransport.adelicEquiv_map_rational {γ η : (s).similitudes}
    (e : RegularCentralizerTransport D γ η) :
    (τ γ).rationalSliceSubgroup.map e.adelicEquiv.toMonoidHom = rationalCentralizer s η := by
  let b := (s).similitudeCentralizerConj γ η e.conjugator e.conjugates
  let g := similitudeAdelicSliceEquiv (τ γ) (τ η) b e.intertwines
  change (τ γ).rationalSliceSubgroup.map
    ((centralizerSliceProductEquiv s η).toMonoidHom.comp g.toMonoidHom) = _
  rw [← Subgroup.map_map, similitudeAdelicSliceEquiv_map_rational,
    centralizerSliceProductEquiv_map_rational]

omit [Module.Finite ℚ A] [IsScalarTower E K A] [IsScalarTower ℚ K A] in
private theorem slicePoints_mul_comm (hdiv : D.IsDivision) {γ : (s).similitudes}
    (hγ : IsRegularRational D γ) (x y : (τ γ).SlicePoints) :
    x * y = y * x := by
  let : CommRing (B γ) := { (inferInstance : Ring (B γ)) with
    mul_comm := regularCentralizer_mul_comm D hdiv hγ }
  refine Prod.ext (Subtype.ext (Subtype.ext ?_)) (Subtype.ext ?_)
  · exact Prod.ext (mul_comm (_ : (ℝ ⊗[ℚ] B γ)ˣ) _) (mul_comm (_ : ℝˣ) _)
  · exact Prod.ext (mul_comm (_ : (FiniteAdeles ℚ ⊗[ℚ] B γ)ˣ) _)
      (mul_comm (_ : (FiniteAdeles ℚ)ˣ) _)

omit [IsScalarTower E K A] in
/-- Transporting a regular reference Haar measure gives compatible orbital and
rational quotient measures at any rational lift in the stable class. -/
def regularGeometricOrbitalData_of_stableClass (hdiv : D.IsDivision)
    {p : ℕ} [Fact p.Prime] {a : RegularRationalStableClass D}
    (M : RegularStableCentralizerMeasures D a p)
    {γ : (s).similitudes} (hγ : (s).IsGeometricallyConjugate a.representative.val γ)
    (μH : Measure H) [μH.IsHaarMeasure] [μH.IsMulRightInvariant] :
    RegularGeometricOrbitalData D M μH γ := by
  let : IsSimpleRing A := D.simple
  let : LocallyCompactSpace H := (s).slicePoints_locallyCompactSpace
  let : PolishSpace H := quotientPoints_polishSpace_of_slice s
  have hr := isRegularRational_of_geometricConjugacy D hdiv M.sameClass a.representative.property
  let e := Classical.choice
    (nonempty_regularCentralizerTransport D hdiv (M.sameClass.symm.trans hγ) hr)
  let Z := centralizer s γ
  let Λ := rationalCentralizer s γ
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
  let : CommGroup Z := { (inferInstance : Group Z) with
    mul_comm := fun x y => f.symm.injective (by
      rw [_root_.map_mul, _root_.map_mul, slicePoints_mul_comm D hdiv hr]) }
  have horb := compatibleMeasureExists Z hZ μH μZ
  let q := LeftCosetSpace.congrHomeomorph (τ M.reference).rationalSliceSubgroup Λ f
    e.adelicEquiv_map_rational
  have hq : IsCompatible Λ μZ Measure.count (M.rational.map q) :=
    isCompatible_map_count f e.adelicEquiv_map_rational μ M.rational M.rationalCompatible
  exact ⟨e, ⟨μZ, inferInstance, inferInstance, inferInstance, horb.choose, M.rational.map q,
    horb.choose_spec, hq⟩, rfl⟩

omit [IsScalarTower E K A] in
/-- The covolume of any geometric measures with the transported reference Haar
is the covolume of the reference rational torus. -/
theorem RegularGeometricOrbitalData.covolume_eq_reference
    {p : ℕ} [Fact p.Prime] {a : RegularRationalStableClass D} {M : RegularStableCentralizerMeasures D a p}
    {μH : Measure H} {γ : (s).similitudes} (m : RegularGeometricOrbitalData D M μH γ) :
    m.measures.rational Set.univ = M.rational Set.univ := by
  let : IsSimpleRing A := D.simple
  let : LocallyCompactSpace H := (s).slicePoints_locallyCompactSpace
  let : PolishSpace H := quotientPoints_polishSpace_of_slice s
  let : DiscreteTopology (rationalSubgroup s) := discreteTopology_rationalSubgroup_of_slice s
  let Z := centralizer s γ
  let Λ := rationalCentralizer s γ
  let : LocallyCompactSpace Z := (isClosed_twistedCentralizer_id (rationalPoint s γ)).locallyCompactSpace
  let : PolishSpace Z := (isClosed_twistedCentralizer_id (rationalPoint s γ)).polishSpace
  let : DiscreteTopology Λ := discreteTopology_subgroupOf (rationalSubgroup s) Z
  let : IsFiniteMeasureOnCompacts (Measure.count : Measure Λ) :=
    ⟨fun _ hK => Measure.count_apply_lt_top.mpr hK.finite_of_discrete⟩
  let : (Measure.count : Measure Λ).IsOpenPosMeasure :=
    ⟨fun _ _ hU => Measure.count_ne_zero hU⟩
  let f := m.transport.adelicEquiv
  let q := LeftCosetSpace.congrHomeomorph (τ M.reference).rationalSliceSubgroup Λ f
    m.transport.adelicEquiv_map_rational
  let μ := sliceProductMeasure (τ M.reference) M.real M.finite.product
  have hq : IsCompatible Λ m.measures.centralizer Measure.count (M.rational.map q) := by
    rw [m.centralizer_eq]
    exact isCompatible_map_count f m.transport.adelicEquiv_map_rational μ M.rational M.rationalCompatible
  rw [m.measures.rational_compatible.unique Subgroup.isClosed_of_discreteTopology hq,
    Measure.map_apply q.continuous.measurable MeasurableSet.univ, Set.preimage_univ]

end Langlands.Shimura.KottwitzGlobal
