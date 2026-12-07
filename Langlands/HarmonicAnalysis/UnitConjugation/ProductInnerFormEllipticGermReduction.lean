import Langlands.HarmonicAnalysis.UnitConjugation.ProductEllipticGermTensor
import Langlands.HarmonicAnalysis.UnitConjugation.ProductEllipticOrbitalMeasure
import Langlands.HarmonicAnalysis.UnitConjugation.ProductInnerFormEllipticGermStatement

/-! # Reduction of the product elliptic germ identity to one factor -/

noncomputable section

namespace Langlands.HarmonicAnalysis.UnitConjugation

open Filter MeasureTheory MeasureTheory.Measure QuotientIntegration CentralSimple _root_.Topology
open scoped NNReal ENNReal Topology

universe u

attribute [local instance high] BaseChange.leftQuotientMeasurableSpace
attribute [local instance] BaseChange.leftQuotient_borelSpace

local instance subgroupBorel {G : Type*} [Group G] [TopologicalSpace G]
    [MeasurableSpace G] [BorelSpace G] (H : Subgroup G) : BorelSpace H :=
  Subtype.borelSpace (· ∈ H)

private theorem product_ray_measures {ι : Type u} [Fintype ι]
    {K T A : ι → Type u} [∀ i, Field (K i)] [∀ i, Ring (T i)] [∀ i, Ring (A i)]
    [∀ i, Algebra (K i) (T i)] [∀ i, Algebra (K i) (A i)]
    [∀ i, TopologicalSpace (T i)] [∀ i, TopologicalSpace (A i)]
    [∀ i, IsTopologicalRing (A i)] [∀ i, ContinuousConstSMul (K i) (A i)]
    [∀ i, T2Space (A i)] [∀ i, LocallyCompactSpace (A i)ˣ]
    [∀ i, SecondCountableTopology (T i)ˣ] [∀ i, SecondCountableTopology (A i)ˣ]
    [∀ i, MeasurableSpace (T i)ˣ] [∀ i, BorelSpace (T i)ˣ]
    [∀ i, MeasurableSpace (A i)ˣ] [∀ i, BorelSpace (A i)ˣ]
    [MeasurableSpace (∀ i, T i)ˣ] [BorelSpace (∀ i, T i)ˣ]
    [MeasurableSpace (∀ i, A i)ˣ] [BorelSpace (∀ i, A i)ˣ]
    (j : ∀ i, T i →ₐ[K i] A i) (hj : ∀ i, Continuous (j i))
    (a : ∀ i, T i) (s : ∀ i, (K i)ˣ)
    (hclosed : ∀ i, IsClosedEmbedding (orbitalPoint (j i (s i • a i))))
    (μ : ∀ i, Measure (A i)ˣ) [∀ i, (μ i).IsHaarMeasure] [∀ i, (μ i).IsMulRightInvariant]
    (μG : Measure (∀ i, A i)ˣ) (hG : μG.map MulEquiv.piUnits = Measure.pi μ)
    (τ : ∀ i, Measure (T i)ˣ) (μT : Measure (∀ i, T i)ˣ) (c : ℝ≥0) (hc : c ≠ 0)
    (hT : μT = c • (Measure.pi τ).map ContinuousMulEquiv.piUnits.symm)
    (μC : ∀ i, Measure (conjugationCentralizer (j i (a i))))
    (hμC : ∀ i, (μC i).IsHaarMeasure) (hμCr : ∀ i, (μC i).IsMulRightInvariant)
    (ν : ∀ i, Measure (LeftQuotient (conjugationCentralizer (j i (a i)))))
    (hν : ∀ i, IsCompatible (conjugationCentralizer (j i (a i))) (μ i) (μC i) (ν i))
    (hmap : ∀ i, (μC i).map Subtype.val = (τ i).map (Units.map (j i).toMonoidHom))
    (hconv : ∀ i, OrbitalIntegralConverges (j i (a i)) (ν i)) :
    let J : (∀ i, T i) →+* ∀ i, A i :=
      RingHom.pi fun i => (j i).toRingHom.comp (Pi.evalRingHom T i)
    let x := J (fun i => s i • a i)
    let H := conjugationCentralizer x
    ∃ (μH : Measure H) (_ : μH.IsHaarMeasure) (_ : μH.IsMulRightInvariant)
      (νH : Measure (LeftQuotient H)), IsCompatible H μG μH νH ∧
      μH.map Subtype.val = μT.map (Units.map J.toMonoidHom) ∧
      ∃ h : OrbitalIntegralConverges x νH, ∀ f : ∀ i, SchwartzBruhat (A i),
        c • orbitalDistribution x νH h (SchwartzBruhat.piTensor f) =
          ∏ i, orbitalDistribution (j i (a i)) (ν i) (hconv i) (scalarDilation (s i)⁻¹ (f i)) := by
  intro J x H
  let : ∀ i, (μC i).IsHaarMeasure := hμC
  let : ∀ i, (μC i).IsMulRightInvariant := hμCr
  have hscale (i : ι) : s i • j i (a i) = x i := by
    change s i • j i (a i) = j i (s i • a i)
    exact (map_smul (j i).toLinearMap (↑(s i) : K i) (a i)).symm
  have hex (i : ι) := by
    have hi := exists_compatible_ellipticOrbitalMeasure_units_smul
      (j i (a i)) (s i) (μ i) (μC i) (ν i) (hν i) (hconv i)
    dsimp only at hi
    rw [hscale i] at hi
    exact hi
  choose μ' hμ' hμ'r ν' hν' hmap' hconv' hdist' using hex
  obtain ⟨μH, hμH, hμHr, νH, hνH, hmapH, hH, hdist⟩ :=
    exists_compatible_productOrbitalMeasure x hclosed μ μG hG μ' hμ' hμ'r ν' hν' hconv' c hc
  have hfactorMap (i : ι) : (μ' i).map Subtype.val =
      (τ i).map (Units.map (j i).toMonoidHom) := (hmap' i).trans (hmap i)
  let (i : ι) : SigmaFinite ((τ i).map (Units.map (j i).toMonoidHom)) := by
    rw [← hfactorMap i]
    have hclosedC := isClosed_conjugationCentralizer (x i)
    let : (μ' i).IsHaarMeasure := hμ' i
    let : LocallyCompactSpace (conjugationCentralizer (x i)) := hclosedC.locallyCompactSpace
    let : SecondCountableTopology (conjugationCentralizer (x i)) :=
      IsEmbedding.subtypeVal.secondCountableTopology
    exact hclosedC.isClosedEmbedding_subtypeVal.measurableEmbedding.sigmaFinite_map
  have hJ : Continuous (J : (∀ i, T i) → ∀ i, A i) :=
    continuous_pi fun i => (hj i).comp (continuous_apply i)
  have hJm : Measurable (Units.map J.toMonoidHom) := (Units.continuous_map hJ).measurable
  refine ⟨μH, hμH, hμHr, νH, hνH, ?_, hH, ?_⟩
  · rw [hmapH, hT, Measure.map_smul _ hJm.aemeasurable,
      map_piUnits_product_measure (fun i => (j i).toRingHom)
        (fun i => Units.continuous_map (hj i)) τ]
    simp_rw [hfactorMap]
  · intro f
    rw [hdist]
    exact Finset.prod_congr rfl fun i _ => hdist' i (f i)

private def testValue {X : Type u} [TopologicalSpace X] (x : X) :
    SchwartzBruhat X →ₗ[ℂ] ℂ :=
  (LinearMap.proj x).comp (schwartzBruhatSubmodule X).subtype

private theorem apply_piTensor_sum {ι : Type u} [Fintype ι] {X : ι → Type u}
    [∀ i, TopologicalSpace (X i)]
    (L : SchwartzBruhat (∀ i, X i) →ₗ[ℂ] ℂ) (E : ∀ i, SchwartzBruhat (X i) →ₗ[ℂ] ℂ)
    (h : ∀ v : ∀ i, SchwartzBruhat (X i), L (SchwartzBruhat.piTensor v) = ∏ i, E i (v i))
    (d : (∀ i, SchwartzBruhat (X i)) →₀ ℂ) :
    L (d.sum fun v z => z • SchwartzBruhat.piTensor v) =
      ∑ v ∈ d.support, d v * ∏ i, E i (v i) := by
  simp only [Finsupp.sum, _root_.map_sum, map_smul, smul_eq_mul, h]

/-- The finite-product elliptic germ identity follows from the one-factor identity. -/
def ProductInnerFormEllipticGermReductionStatement : Prop :=
  InnerFormEllipticGermIdentityStatement.{u} → ProductInnerFormEllipticGermIdentityStatement.{u}

set_option maxHeartbeats 600000 in
/-- The one-factor elliptic germ identity implies the finite-product identity. -/
theorem productInnerFormEllipticGermIdentity_of_single :
    ProductInnerFormEllipticGermReductionStatement.{u} := by
  classical
  intro hsingle
  unfold ProductInnerFormEllipticGermIdentityStatement
  intro ι _ K _ _ _ _ _ A B
    _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  dsimp only
  intro n m D _ _ hsplit hdivision hdegree T _ _ _ _ _ _ _ hTdeg
    iA iB ψ _ _ μT _ μA μB hμA hμB fA fB hmatching
  let jA : (∀ i, T i) →+* ∀ i, A i :=
    RingHom.pi fun i => (iA i).toRingHom.comp (Pi.evalRingHom T i)
  let jB : (∀ i, T i) →+* ∀ i, B i :=
    RingHom.pi fun i => (iB i).toRingHom.comp (Pi.evalRingHom T i)
  let : ∀ i, IsTopologicalRing (A i) := fun i => IsModuleTopology.isTopologicalRing (K i) (A i)
  let : ∀ i, IsTopologicalRing (B i) := fun i => IsModuleTopology.isTopologicalRing (K i) (B i)
  let : ∀ i, T2Space (K i) := fun i => LocalFieldTopology.t2Space (K i)
  let : ∀ i, NontriviallyNormedField (K i) := fun i => LocalGalois.localNormedField (K i)
  let : ∀ i, IsTopologicalRing (T i) := fun i => IsModuleTopology.isTopologicalRing (K i) (T i)
  let : ∀ i, T2Space (T i) := fun i => t2Space_of_finiteDimensional (K i) (T i)
  let : ∀ i, LocallyCompactSpace (T i) := fun i =>
    locallyCompactSpace_of_finiteDimensional (K i) (T i)
  let : ∀ i, MeasurableSpace (T i)ˣ := fun i => borel _
  let : ∀ i, BorelSpace (T i)ˣ := fun _ => ⟨rfl⟩
  let : ∀ i, ContinuousSMul (K i) (T i) := fun i => IsModuleTopology.toContinuousSMul (K i) (T i)
  let : ∀ i, ContinuousSMul (K i) (A i) := fun i => IsModuleTopology.toContinuousSMul (K i) (A i)
  let : ∀ i, ContinuousSMul (K i) (B i) := fun i => IsModuleTopology.toContinuousSMul (K i) (B i)
  have heA (i : ι) := BaseChange.finiteAlgebra_isOpenEmbedding_unitsVal (F := K i) (A := A i)
  have heB (i : ι) := BaseChange.finiteAlgebra_isOpenEmbedding_unitsVal (F := K i) (A := B i)
  have heT (i : ι) := BaseChange.finiteAlgebra_isOpenEmbedding_unitsVal (F := K i) (A := T i)
  let : ∀ i, LocallyCompactSpace (A i)ˣ := fun i => (heA i).locallyCompactSpace
  let : ∀ i, LocallyCompactSpace (B i)ˣ := fun i => (heB i).locallyCompactSpace
  let : ∀ i, LocallyCompactSpace (T i)ˣ := fun i => (heT i).locallyCompactSpace
  let : ∀ i, SecondCountableTopology (A i)ˣ := fun i =>
    let := secondCountableTopology_of_finiteDimensional (K i) (A i)
    (heA i).isEmbedding.secondCountableTopology
  let : ∀ i, SecondCountableTopology (B i)ˣ := fun i =>
    let := secondCountableTopology_of_finiteDimensional (K i) (B i)
    (heB i).isEmbedding.secondCountableTopology
  let : ∀ i, SecondCountableTopology (T i)ˣ := fun i =>
    let := secondCountableTopology_of_finiteDimensional (K i) (T i)
    (heT i).isEmbedding.secondCountableTopology
  let τ (i : ι) : Measure (T i)ˣ := Measure.haar
  let : ∀ i, (τ i).IsHaarMeasure := fun _ => inferInstanceAs Measure.haar.IsHaarMeasure
  let eT := ContinuousMulEquiv.piUnits (M := T)
  let : LocallyCompactSpace (∀ i, T i)ˣ := eT.toHomeomorph.isOpenEmbedding.locallyCompactSpace
  let : SecondCountableTopology (∀ i, T i)ˣ := eT.toHomeomorph.isEmbedding.secondCountableTopology
  let τP := (Measure.pi τ).map eT.symm
  let : τP.IsHaarMeasure := eT.symm.isHaarMeasure_map (Measure.pi τ)
  let c := Measure.haarScalarFactor μT τP
  have hc : c ≠ 0 := (Measure.haarScalarFactor_pos_of_isHaarMeasure μT τP).ne'
  have hT : μT = c • τP := Measure.isMulLeftInvariant_eq_smul μT τP
  have hdA (i : ι) : Module.finrank (K i) (A i) = Module.finrank (K i) (T i) ^ 2 := by
    obtain ⟨e⟩ := hsplit i
    rw [e.toLinearEquiv.finrank_eq, hTdeg i]
    simp [Module.finrank_matrix, pow_two]
  have hdB (i : ι) : Module.finrank (K i) (B i) = Module.finrank (K i) (T i) ^ 2 := by
    rw [finrank_eq_reducedDegree_mul_self, hdegree i, hTdeg i, pow_two]
  choose a ha using (fun i => exists_generator_of_finite_separable (F := K i) (T := T i))
  choose t ht using (fun i => exists_unit_norm_lt_one (F := K i))
  let r (k : ι → ℕ) (i : ι) := t i ^ (2 * k i) • a i
  have hrGen (k : ι → ℕ) (i : ι) : Algebra.adjoin (K i) {r k i} = ⊤ :=
    (adjoin_singleton_units_smul (t i ^ (2 * k i)) (a i)).trans (ha i)
  have hr : Tendsto r atTop (𝓝 0) := by
    apply tendsto_pi_nhds.mpr
    intro i
    have hi : Tendsto (fun k : ι → ℕ => k i) atTop atTop :=
      tendsto_atTop.mpr fun b =>
        (eventually_ge_atTop (fun _ : ι => b)).mono fun _ hk => hk i
    exact (tendsto_units_even_pow_smul_zero (t i) (ht i) (a i)).comp hi
  have htail := hr.eventually hmatching
  obtain ⟨N, hN⟩ := eventually_atTop.mp htail
  let gA (i : ι) := reducedTraceUnitHaar (K i) (A i) (ψ i)
  let gB (i : ι) := reducedTraceUnitHaar (K i) (B i) (ψ i)
  let : ∀ i, (gA i).IsHaarMeasure := fun i => reducedTraceUnitHaar_isHaarMeasure (K i) (A i) (ψ i)
  let : ∀ i, (gB i).IsHaarMeasure := fun i => reducedTraceUnitHaar_isHaarMeasure (K i) (B i) (ψ i)
  let : ∀ i, (gA i).IsMulRightInvariant := fun i =>
    reducedTraceUnitHaar_isMulRightInvariant (K i) (A i) (ψ i)
  let : ∀ i, (gB i).IsMulRightInvariant := fun i =>
    reducedTraceUnitHaar_isMulRightInvariant (K i) (B i) (ψ i)
  choose μCA hCA hCAr νA hνA hmapA hconvA using
    (fun i => exists_compatible_ellipticOrbitalMeasure (hdA i) (iA i) (a i) (ha i) (ψ i) (τ i))
  choose μCB hCB hCBr νB hνB hmapB hconvB using
    (fun i => exists_compatible_ellipticOrbitalMeasure (hdB i) (iB i) (a i) (ha i) (ψ i) (τ i))
  let PA (i : ι) (k : ℕ) : SchwartzBruhat (A i) →ₗ[ℂ] ℂ :=
    (orbitalDistribution (iA i (a i)) (νA i) (hconvA i)).comp
      (scalarDilation ((t i)⁻¹ ^ (2 * k))).toLinearMap
  let PB (i : ι) (k : ℕ) : SchwartzBruhat (B i) →ₗ[ℂ] ℂ :=
    (orbitalDistribution (iB i (a i)) (νB i) (hconvB i)).comp
      (scalarDilation ((t i)⁻¹ ^ (2 * k))).toLinearMap
  let EA (i : ι) := testValue (0 : A i)
  let EB (i : ι) := testValue (0 : B i)
  let sign (i : ι) := (-1 : ℂ) ^ ((n i : ℤ) - m i)
  have hfactor (i : ι) (x : SchwartzBruhat (A i)) (y : SchwartzBruhat (B i))
      (h : ∀ᶠ k in atTop, PA i k x = PB i k y) : EA i x = sign i * EB i y := by
    let : (μCA i).IsHaarMeasure := hCA i
    let : (μCB i).IsHaarMeasure := hCB i
    let : (μCA i).IsMulRightInvariant := hCAr i
    let : (μCB i).IsMulRightInvariant := hCBr i
    exact hsingle (K i) (A i) (B i) (n i) (m i) (D i) (hsplit i) (hdivision i) (hdegree i)
      (T i) (hTdeg i) (iA i) (iB i) (a i) (a i) (ha i) (ha i) (t i) (ht i) (ψ i) (τ i)
      (μCA i) (μCB i) (νA i) (νB i) (hνA i) (hνB i) (hmapA i) (hmapB i)
      (hconvA i) (hconvB i) x y h
  obtain ⟨dA, hfA⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp
    (show fA ∈ Submodule.span ℂ (Set.range SchwartzBruhat.piTensor) by
      rw [SchwartzBruhat.span_piTensor]; exact Submodule.mem_top)
  obtain ⟨dB, hfB⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp
    (show fB ∈ Submodule.span ℂ (Set.range SchwartzBruhat.piTensor) by
      rw [SchwartzBruhat.span_piTensor]; exact Submodule.mem_top)
  have hprod (k : ι → ℕ) (hk : ∀ i, N i ≤ k i) :
      (∑ v ∈ dA.support, dA v * ∏ i, PA i (k i) (v i)) =
        ∑ v ∈ dB.support, dB v * ∏ i, PB i (k i) (v i) := by
    let s (i : ι) := t i ^ (2 * k i)
    obtain ⟨μHA, hμHA, hμHAr, νHA, hνHA, hmapHA, hHA, hdistA⟩ :=
      product_ray_measures iA (fun i => IsModuleTopology.continuous_of_linearMap (iA i).toLinearMap)
        a s (fun i => isClosedEmbedding_orbitalPoint_algHom (iA i) (r k i))
        gA μA hμA τ μT c hc hT μCA hCA hCAr νA hνA hmapA hconvA
    obtain ⟨μHB, hμHB, hμHBr, νHB, hνHB, hmapHB, hHB, hdistB⟩ :=
      product_ray_measures iB (fun i => IsModuleTopology.continuous_of_linearMap (iB i).toLinearMap)
        a s (fun i => isClosedEmbedding_orbitalPoint_algHom (iB i) (r k i))
        gB μB hμB τ μT c hc hT μCB hCB hCBr νB hνB hmapB hconvB
    let := hμHA
    let := hμHB
    let := hμHAr
    let := hμHBr
    have hm := hN k hk (hrGen k) μHA μHB νHA νHB hνHA hνHB hmapHA hmapHB hHA hHB
    let LA := c • orbitalDistribution (jA (r k)) νHA hHA
    let LB := c • orbitalDistribution (jB (r k)) νHB hHB
    have hLA (v : ∀ i, SchwartzBruhat (A i)) :
        LA (SchwartzBruhat.piTensor v) = ∏ i, PA i (k i) (v i) := by
      simpa only [LA, PA, LinearMap.smul_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
        s, inv_pow] using hdistA v
    have hLB (v : ∀ i, SchwartzBruhat (B i)) :
        LB (SchwartzBruhat.piTensor v) = ∏ i, PB i (k i) (v i) := by
      simpa only [LB, PB, LinearMap.smul_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
        s, inv_pow] using hdistB v
    rw [← apply_piTensor_sum LA (fun i => PA i (k i)) hLA dA, hfA,
      ← apply_piTensor_sum LB (fun i => PB i (k i)) hLB dB, hfB]
    exact congrArg (c • ·) hm
  have h := sum_prod_functionals_eq_of_rectangular_tail dA.support dB.support dA dB id id
    PA PB EA EB sign hfactor N hprod
  simp only [id_eq] at h
  rw [← apply_piTensor_sum (testValue 0) EA (fun _ => rfl) dA, hfA,
    ← apply_piTensor_sum (testValue 0) EB (fun _ => rfl) dB, hfB] at h
  exact h

end Langlands.HarmonicAnalysis.UnitConjugation
