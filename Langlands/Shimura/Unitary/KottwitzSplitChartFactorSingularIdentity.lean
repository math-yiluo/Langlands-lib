import Langlands.Shimura.Unitary.KottwitzSplitChartFactorGermValue
import Langlands.Shimura.Unitary.KottwitzSplitSelfDualFactorMeasures
import Langlands.Shimura.Unitary.HarrisClozelUnitaryGramClassWeights
import Langlands.HarmonicAnalysis.UnitConjugation.ProductInnerFormEllipticGermProof
import Langlands.HarmonicAnalysis.UnitConjugation.PowerShiftTestTransferProof
import Langlands.Representation.RankinSelberg.FieldTransport.Group
import Langlands.BaseChange.UnramifiedBaseChangeAdjoint

/-! # The singular orbital identity on one upper factor of a split chart

This module proves `UpperFactorSingularIdentityStatement` (module
`KottwitzSplitChartFactorSingularStatement`): at an upper factor `w` of a split unramified chart,
for `y ∈ GL_{r+1}(K_w)` semisimple and `z ∈ GL_{r+1}(K_w ⊗ L)` with cyclic norm `y`, and
centralizer measures normalized by the self-dual measures of the trace forms,
`O_y(f) = (-1)^{len(C_y) - len(C'_z)} · TO_z(φ)` for the factor test functions `f` and `φ`.

* `singularIdentity_of_selfDual` proves the identity for continuous cyclic coordinates `C` on
  `K_w ⊗ L`, any concordant pair `(φ, f)` and ambient Haar measures. The self-dual normalization
  gives one scale `l` with `my = l • (self-dual unit measure of C_y)` and
  `mz = l • (self-dual unit measure of C'_z)`. Near the identity both orbital integrals descend
  to orbital integrals on the commutant `O[y]` and on the fixed algebra `S[z]` of the field
  factor (`HasOrdinarySliceIntegralDescent`, `HasFieldSliceIntegralDescent`), the descended
  functions have matching orbital integrals at matched slice points
  (`exists_sliceOrbitalMatching`), and the germ value `germ_value_selfDual` compares their
  values at zero, which are the two orbital integrals at `y` and `z`.
* `upperFactorSingularIdentity` applies it to the cyclic coordinates
  `splitChartCyclicFactor`, the spherical Haar measure on `GL_{r+1}(K_w)`, `upperFactorHaar`,
  and the concordant pair of `SplitFactorData.concord`. -/

noncomputable section

open NumberField IsDedekindDomain MeasureTheory Topology
open scoped TensorProduct Langlands.Global.AdelicFunctoriality.FiniteExtension NNReal ENNReal

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u v w uU

namespace Langlands.Shimura.KottwitzLocal

open KottwitzUnramified KottwitzDual Langlands.Global Langlands.Global.AdelicFunctoriality
open Langlands.BaseChange Langlands.HarmonicAnalysis Langlands.JacquetLanglands Langlands.Unramified
open Langlands.QuotientIntegration Langlands.TraceFormula Langlands.HarmonicAnalysis.UnitConjugation
open Langlands.CentralSimple

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

local instance subgroupBorelSpace₈ {G : Type*} [Group G] [TopologicalSpace G]
    [MeasurableSpace G] [BorelSpace G] (J : Subgroup G) : BorelSpace J :=
  Subtype.borelSpace (· ∈ J)

variable {E : Type u} {K : Type v} {A : Type w}
variable [Field E] [NumberField E] [IsTotallyReal E]
variable [Field K] [NumberField K] [IsTotallyComplex K]
variable [Algebra E K] [Algebra.IsQuadraticExtension E K]
variable [Ring A] [Algebra K A] [Algebra E A] [IsScalarTower E K A]
variable [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A] [Module.Finite ℚ A]
variable {σ : SecondKindInvolution E K A} {r p : ℕ} [Fact p.Prime]
variable {c : UnramifiedChart σ (rationalPrimePlace p) (r + 1)} {θ : ℂ →+* PadicAlgCl p}
variable {nfun : (K →+* ℂ) → ℕ} {j : ℕ}

attribute [local instance] padicFieldCharZero splitGeometricBaseAlgebra extensionAlgebraInst
  extensionScalarTowerInst factorAlgebra factorFieldAlgebra factorField_isScalarTower
  heckeFieldTopology heckeFieldValuativeRel heckeFieldLocalField
  factorTopology factor_isModuleTopology factor_isTopologicalRing
  splitPlaceFieldBaseAlgebraM splitPlaceField_finiteDimensionalM splitPlaceField_isSeparableM
  splitPlaceField_isModuleTopologyM

attribute [local instance] heckeGeneralLinearTopology heckeGeneralLinearTopologicalGroup
  heckeGeneralLinearT2 heckeGeneralLinearMeasurable heckeGeneralLinearBorel
  productGeneralLinearMeasurable productGeneralLinearBorel

variable {D : TestDatum.{u, v, w, uU} c θ nfun j}
variable {q : FinitePlacesAbove K (rationalPrimePlace p)}
variable {e : q.1.adicCompletion K →ₐ[BaseField p] PadicAlgCl p}

local notation "F" => PadicField.Carrier (splitPlaceField q)
local notation "L" => PadicField.Carrier (factorField D q e)
local notation "R" =>
  HeightOneSpectrum.adicCompletion K (Subtype.val q) ⊗[BaseField p] D.extension.field.Carrier
local notation "G" => GeneralLinear (r + 1) L
local notation "H" => GeneralLinear (r + 1) R
local notation "MF" => Matrix (Fin (r + 1)) (Fin (r + 1)) F
local notation "O[" y "]" => adjointFixedAlgebra (twistedAdjointAlgEquiv (1 : F ≃ₐ[F] F) y)

/-- A Haar measure on a weakly locally compact group is not a scalar multiple `l • μ` with
`l = 0` or `l = ∞`. -/
theorem ne_zero_ne_top_of_isHaarMeasure_eq_smul {X : Type*} [Group X] [TopologicalSpace X]
    [WeaklyLocallyCompactSpace X] [MeasurableSpace X] {ν μ : Measure X} [ν.IsHaarMeasure]
    {l : ℝ≥0∞} (h : ν = l • μ) : l ≠ 0 ∧ l ≠ ⊤ := by
  obtain ⟨S, hS, hS1⟩ := exists_compact_mem_nhds (1 : X)
  have h1 : ν S < ⊤ := hS.measure_lt_top
  have h2 : 0 < ν S := Measure.measure_pos_of_mem_nhds ν hS1
  rw [h, Measure.smul_apply, smul_eq_mul] at h1 h2
  refine ⟨fun hl => ?_, fun hl => ?_⟩
  · rw [hl, zero_mul] at h2
    exact lt_irrefl _ h2
  · rw [hl] at h1 h2
    rcases eq_or_ne (μ S) 0 with h0 | h0
    · rw [h0, mul_zero] at h2
      exact lt_irrefl _ h2
    · rw [ENNReal.top_mul h0] at h1
      exact lt_irrefl _ h1

namespace SplitChartCyclicFactor

variable (C : SplitChartCyclicFactor D q e)

local notation "S[" z "]" => fieldFixedAlgebra C z
local notation "J[" z "]" => fieldUnitEmbedding C z
local notation "I[" y "]" => commutantUnitEmbedding (n := r + 1) (q := q) y

/-- The fixed algebra on the field factor is a topological ring. -/
local instance fieldFixedAlgebra_isTopologicalRing₈ (z : H) : IsTopologicalRing (S[z]) :=
  inferInstanceAs (IsTopologicalRing (S[z]).toSubring)

/-- The commutant of a matrix over `K_w` is a topological ring. -/
local instance commutant_isTopologicalRing₈ (y : GeneralLinear (r + 1) F) :
    IsTopologicalRing (O[y]) :=
  inferInstanceAs (IsTopologicalRing (O[y]).toSubring)

include C in
set_option maxHeartbeats 3200000 in
set_option synthInstance.maxHeartbeats 400000 in
/-- **The singular identity on one factor, for self-dual centralizer measures.** For
continuous cyclic coordinates `C` on `K_w ⊗ L`, semisimple `y ∈ GL_{r+1}(K_w)`, `z` with cyclic
norm `y`, a concordant pair `(φ, f)` for ambient Haar measures `μH`, `μG`, centralizer measures
normalized by the self-dual measures of the trace forms (`FactorSelfDualMeasures`) and
compatible quotient measures, the orbital integral of `f` at `y` is
`(-1)^{len(C_y) - len(C'_z)}` times the twisted orbital integral of `φ` at `z`. -/
theorem singularIdentity_of_selfDual
    (ψ : UnitaryAdditiveCharacter (BaseField p)) (y : GeneralLinear (r + 1) F) (z : H)
    (hy : IsSemisimpleMatrix y.val)
    (hz : cyclicNorm (factorFrobeniusOver D q) (localDegree p θ nfun * j) z =
      baseChange F R (r + 1) y)
    (μG : Measure (GeneralLinear (r + 1) F)) [μG.IsHaarMeasure] [μG.IsInvInvariant]
    [μG.IsMulRightInvariant] [μG.Regular]
    (μH : Measure H) [μH.IsHaarMeasure] [μH.IsMulRightInvariant] [μH.Regular]
    (f : SchwartzBruhat (GeneralLinear (r + 1) F)) (φ : SchwartzBruhat H)
    (hconc : AreConcordant (factorFrobeniusOver D q) (localDegree p θ nfun * j) μG μH ⇑φ ⇑f)
    (my : Measure (glCentralizer y)) [my.IsHaarMeasure] [my.IsMulRightInvariant]
    (mz : Measure (sigmaCentralizer (factorFrobeniusOver D q) (r + 1) z)) [mz.IsHaarMeasure]
    [mz.IsMulRightInvariant]
    (ny : Measure (LeftQuotient (glCentralizer y)))
    (nz : Measure (LeftQuotient (sigmaCentralizer (factorFrobeniusOver D q) (r + 1) z)))
    (hny : IsCompatible (glCentralizer y) μG my ny)
    (hnz : IsCompatible (sigmaCentralizer (factorFrobeniusOver D q) (r + 1) z) μH mz nz)
    (hself : FactorSelfDualMeasures D ψ q y z my mz) :
    orbitalIntegral y ny ⇑f =
      (-1 : ℂ) ^ (((Module.length (factorCommutant q y) (factorCommutant q y)).toNat : ℤ) -
        (Module.length (factorTwistedCommutant D q z) (factorTwistedCommutant D q z)).toNat) *
      sigmaOrbitalIntegral (factorFrobeniusOver D q) (r + 1) z nz ⇑φ := by
  classical
  letI := factorCommutantAlgebra (q := q) y
  letI := factorTwistedCommutantAlgebra (D := D) (q := q) z
  letI : MeasurableSpace G := borel G
  haveI : BorelSpace G := ⟨rfl⟩
  letI : MeasurableSpace (O[y])ˣ := borel _
  haveI : BorelSpace (O[y])ˣ := ⟨rfl⟩
  letI : MeasurableSpace (S[z])ˣ := borel _
  haveI : BorelSpace (S[z])ˣ := ⟨rfl⟩
  letI : MeasurableSpace (factorCommutant q y) := borel _
  letI : MeasurableSpace (factorCommutant q y)ˣ := borel _
  haveI : BorelSpace (factorCommutant q y)ˣ := ⟨rfl⟩
  letI : MeasurableSpace (factorTwistedCommutant D q z) := borel _
  letI : MeasurableSpace (factorTwistedCommutant D q z)ˣ := borel _
  haveI : BorelSpace (factorTwistedCommutant D q z)ˣ := ⟨rfl⟩
  letI : IsTopologicalRing (factorCommutant q y) :=
    inferInstanceAs (IsTopologicalRing (factorCommutant q y).toSubring)
  letI : IsTopologicalRing (factorTwistedCommutant D q z) :=
    inferInstanceAs (IsTopologicalRing (factorTwistedCommutant D q z).toSubring)
  -- module topologies over `K_w`
  have : IsModuleTopology F L := PadicField.padicTowerModuleTopology p _ _
  have : Module.Finite F L := C.isCyclicAlgebra.1
  have : Module.Finite F R := factor_moduleFinite D q
  have : IsModuleTopology F MF := inferInstanceAs (IsModuleTopology F (Fin (r + 1) → Fin (r + 1) → F))
  have : IsModuleTopology F (O[y]) :=
    UnitConjugation.isModuleTopology_submodule (Subalgebra.toSubmodule (O[y]))
  have : Module.Finite F (O[y]) :=
    FiniteDimensional.finiteDimensional_submodule (Subalgebra.toSubmodule (O[y]))
  have : IsModuleTopology F (factorCommutant q y) :=
    UnitConjugation.isModuleTopology_submodule
      (Subalgebra.toSubmodule (Subalgebra.centralizer F {y.val}))
  have : FiniteDimensional F (factorCommutant q y) :=
    Module.Finite.equiv (factorCommutantFixedEquiv y).symm.toLinearEquiv
  have : IsModuleTopology F (Matrix (Fin (r + 1)) (Fin (r + 1)) L) :=
    inferInstanceAs (IsModuleTopology F (Fin (r + 1) → Fin (r + 1) → L))
  have : IsModuleTopology F (S[z]) :=
    UnitConjugation.isModuleTopology_submodule (Subalgebra.toSubmodule (S[z]))
  have : Module.Finite F (S[z]) :=
    FiniteDimensional.finiteDimensional_submodule (Subalgebra.toSubmodule (S[z]))
  have : IsModuleTopology F (Matrix (Fin (r + 1)) (Fin (r + 1)) R) :=
    inferInstanceAs (IsModuleTopology F (Fin (r + 1) → Fin (r + 1) → R))
  have : IsModuleTopology F (factorTwistedCommutant D q z) :=
    UnitConjugation.isModuleTopology_submodule
      (Subalgebra.toSubmodule (factorTwistedCommutantOver D q z))
  have : FiniteDimensional F (factorTwistedCommutant D q z) :=
    Module.Finite.equiv (C.factorTwistedCommutantFieldEquiv z).symm.toLinearEquiv
  have : ContinuousSMul F (S[z]) := IsModuleTopology.toContinuousSMul F (S[z])
  have : ContinuousSMul F (factorTwistedCommutant D q z) :=
    IsModuleTopology.toContinuousSMul F (factorTwistedCommutant D q z)
  haveI : LocallyCompactSpace (factorCommutant q y)ˣ :=
    GodementJacquet.SimpleAlgebra.locallyCompactSpace_units F
  haveI : LocallyCompactSpace (factorTwistedCommutant D q z)ˣ :=
    GodementJacquet.SimpleAlgebra.locallyCompactSpace_units F
  letI : LocallyCompactSpace (factorCommutant q y) :=
    have := isModuleTopology_factorCommutant q y
    have := finiteDimensional_factorCommutant q y
    have := baseField_locallyCompactSpace p
    (locallyCompact_t2_of_isModuleTopology (BaseField p) (factorCommutant q y)).1
  letI : LocallyCompactSpace (factorTwistedCommutant D q z) :=
    have := isModuleTopology_factorTwistedCommutant D q z
    have := finiteDimensional_factorTwistedCommutant D q z
    have := baseField_locallyCompactSpace p
    (locallyCompact_t2_of_isModuleTopology (BaseField p) (factorTwistedCommutant D q z)).1
  -- the identifications of the centralizers with the unit groups
  have hθA : Continuous (factorCommutantFixedEquiv y).toRingEquiv.toMonoidHom :=
    continuous_induced_rng.2 continuous_subtype_val
  have hθA' : Continuous (factorCommutantFixedEquiv y).symm.toRingEquiv.toMonoidHom :=
    continuous_induced_rng.2 continuous_subtype_val
  have hθB : Continuous (C.factorTwistedCommutantFieldEquiv z).toRingEquiv.toMonoidHom :=
    IsModuleTopology.continuous_of_linearMap (C.factorTwistedCommutantFieldEquiv z).toLinearMap
  have hθB' : Continuous (C.factorTwistedCommutantFieldEquiv z).symm.toRingEquiv.toMonoidHom :=
    IsModuleTopology.continuous_of_linearMap
      (C.factorTwistedCommutantFieldEquiv z).symm.toLinearMap
  let ΦA : glCentralizer y ≃ₜ* (factorCommutant q y)ˣ :=
    { toMulEquiv := factorCentralizerUnitsEquiv q y
      continuous_toFun := continuous_factorCentralizerUnitsEquiv q y
      continuous_invFun := continuous_factorCentralizerUnitsEquiv_symm q y }
  let ΘA : (factorCommutant q y)ˣ ≃ₜ* (O[y])ˣ :=
    { toMulEquiv := Units.mapEquiv (factorCommutantFixedEquiv y).toRingEquiv.toMulEquiv
      continuous_toFun := Continuous.units_map _ hθA
      continuous_invFun := Continuous.units_map _ hθA' }
  let ΦB : sigmaCentralizer (factorFrobeniusOver D q) (r + 1) z ≃ₜ*
      (factorTwistedCommutant D q z)ˣ :=
    { toMulEquiv := factorTwistedCentralizerUnitsEquiv D q z
      continuous_toFun := continuous_factorTwistedCentralizerUnitsEquiv D q z
      continuous_invFun := continuous_factorTwistedCentralizerUnitsEquiv_symm D q z }
  let ΘB : (factorTwistedCommutant D q z)ˣ ≃ₜ* (S[z])ˣ :=
    { toMulEquiv := Units.mapEquiv (C.factorTwistedCommutantFieldEquiv z).toRingEquiv.toMulEquiv
      continuous_toFun := Continuous.units_map _ hθB
      continuous_invFun := Continuous.units_map _ hθB' }
  -- the common scale `l` of the self-dual normalization
  obtain ⟨l, hlA, hlB⟩ := hself
  have hlA' : my.map ΦA = l • unitHaarOfAdditive (factorCommutant q y)
      (pairingSelfDualMeasure ψ (factorCommutantTraceForm q y)) := hlA
  have hlB' : mz.map ΦB = l • unitHaarOfAdditive (factorTwistedCommutant D q z)
      (pairingSelfDualMeasure ψ (factorTwistedCommutantTraceForm D q z)) := hlB
  obtain ⟨hl0, hltop⟩ := ne_zero_ne_top_of_isHaarMeasure_eq_smul hlA'
  lift l to ℝ≥0 using hltop
  have hl0' : l ≠ 0 := by exact_mod_cast hl0
  rw [Measure.coe_nnreal_smul] at hlA' hlB'
  have hmapA : my.map (ΦA.trans ΘA) = l • factorCommutantUnitHaar ψ y := by
    rw [show ⇑(ΦA.trans ΘA) = ΘA ∘ ΦA from rfl,
      ← Measure.map_map (map_continuous ΘA).measurable (map_continuous ΦA).measurable, hlA',
      Measure.map_smul _ (map_continuous ΘA).measurable.aemeasurable]
    rfl
  have hmapB : mz.map (ΦB.trans ΘB) = l • C.factorTwistedCommutantUnitHaar ψ z := by
    rw [show ⇑(ΦB.trans ΘB) = ΘB ∘ ΦB from rfl,
      ← Measure.map_map (map_continuous ΘB).measurable (map_continuous ΦB).measurable, hlB',
      Measure.map_smul _ (map_continuous ΘB).measurable.aemeasurable]
    rfl
  have hμA : factorCommutantUnitHaar ψ y = l⁻¹ • my.map (ΦA.trans ΘA) := by
    rw [hmapA, smul_smul, inv_mul_cancel₀ hl0', one_smul]
  have hμB : C.factorTwistedCommutantUnitHaar ψ z = l⁻¹ • mz.map (ΦB.trans ΘB) := by
    rw [hmapB, smul_smul, inv_mul_cancel₀ hl0', one_smul]
  haveI : (my.map (ΦA.trans ΘA)).IsMulRightInvariant :=
    isMulRightInvariant_map_mulEquiv my (ΦA.trans ΘA).toMulEquiv
      (map_continuous (ΦA.trans ΘA)).measurable
  haveI : (mz.map (ΦB.trans ΘB)).IsMulRightInvariant :=
    isMulRightInvariant_map_mulEquiv mz (ΦB.trans ΘB).toMulEquiv
      (map_continuous (ΦB.trans ΘB)).measurable
  haveI : (factorCommutantUnitHaar ψ y).IsHaarMeasure := by
    rw [hμA]
    exact Measure.IsHaarMeasure.nnreal_smul _ (inv_ne_zero hl0')
  haveI : (factorCommutantUnitHaar ψ y).IsMulRightInvariant := by
    rw [hμA]
    infer_instance
  haveI : (C.factorTwistedCommutantUnitHaar ψ z).IsHaarMeasure := by
    rw [hμB]
    exact Measure.IsHaarMeasure.nnreal_smul _ (inv_ne_zero hl0')
  haveI : (C.factorTwistedCommutantUnitHaar ψ z).IsMulRightInvariant := by
    rw [hμB]
    infer_instance
  -- the slice descents and the matching of slice orbital integrals
  have hN : HasSemisimpleCyclicNorm C.frobenius C.degree (C.orderedProduct z) :=
    C.hasSemisimpleCyclicNorm_of_isNormAssociated ⟨1, by rw [inv_one, one_mul, mul_one, hz]⟩ hy
  obtain ⟨VA, hVAo, h0A, -, VB, hVBo, h0B, -, bA, bB, hDA, hDB, hm⟩ :=
    C.exists_sliceOrbitalMatching z y hy hN μG μH f φ hconc (factorCommutantUnitHaar ψ y)
      (C.factorTwistedCommutantUnitHaar ψ z)
  have hy' : Module.End.IsSemisimple (Matrix.toLinAlgEquiv' y.val) := by
    have e : Matrix.toLinAlgEquiv' y.val = y.val.toLin' :=
      LinearMap.ext fun v => by rw [Matrix.toLinAlgEquiv'_apply, Matrix.toLin'_apply]
    rw [e]
    exact hy
  have key := C.germ_value_selfDual productInnerFormEllipticGermIdentity powerShiftTestTransfer
    ψ z y hz hy' VA (hVAo.mem_nhds h0A) VB (hVBo.mem_nhds h0B) bA bB hm
  -- the value at `y`
  have hjA : Measurable (Units.map (O[y]).val.toMonoidHom) :=
    (Continuous.units_map _ continuous_subtype_val).measurable
  have hfunA : (Subtype.val : glCentralizer y → GeneralLinear (r + 1) F) =
      Units.map (O[y]).val.toMonoidHom ∘ (ΦA.trans ΘA) :=
    funext fun g => Units.ext (factorCentralizerUnitsEquiv_val q y g).symm
  have hμH : (l⁻¹ • my).map Subtype.val =
      (factorCommutantUnitHaar ψ y).map (Units.map (O[y]).val.toMonoidHom) := by
    rw [Measure.map_smul _ continuous_subtype_val.measurable.aemeasurable, hfunA,
      ← Measure.map_map hjA (map_continuous (ΦA.trans ΘA)).measurable, hmapA,
      Measure.map_smul _ hjA.aemeasurable, smul_smul, inv_mul_cancel₀ hl0', one_smul]
  have hnyc := HarrisClozel.isCompatible_smul_subgroup hny (inv_ne_zero hl0')
  rw [inv_inv] at hnyc
  have hA : orbitalIntegral y (l • ny) ⇑f = bA 0 := by
    letI : NontriviallyNormedField F := LocalGalois.localNormedField _
    exact hDA.orbitalIntegral_eq h0A (l⁻¹ • my) hμH (l • ny) hnyc
  -- the value at `z`
  have hjB : Measurable J[z] := (Continuous.units_map _ continuous_subtype_val).measurable
  have hfunB : (fun x => ((C.fieldCentralizerEquiv z) x).val) = J[z] ∘ (ΦB.trans ΘB) :=
    funext fun g => (C.fieldUnitEmbedding_factorTwistedCommutantFieldEquiv z g).symm
  have hμJ : (l⁻¹ • mz).map (fun x => ((C.fieldCentralizerEquiv z) x).val) =
      (C.factorTwistedCommutantUnitHaar ψ z).map J[z] := by
    rw [hfunB, Measure.map_smul _ (hjB.comp (map_continuous (ΦB.trans ΘB)).measurable).aemeasurable,
      ← Measure.map_map hjB (map_continuous (ΦB.trans ΘB)).measurable, hmapB,
      Measure.map_smul _ hjB.aemeasurable, smul_smul, inv_mul_cancel₀ hl0', one_smul]
  have hnzc := HarrisClozel.isCompatible_smul_subgroup hnz (inv_ne_zero hl0')
  rw [inv_inv] at hnzc
  have hB := HasFieldSliceIntegralDescent.twistedOrbitalIntegral_eq C z hN hDB h0B (l⁻¹ • mz)
    (l • nz) hnzc hμJ
  -- cancel the scale
  have hsA : orbitalIntegral y (l • ny) ⇑f = (l : ℂ) * orbitalIntegral y ny ⇑f := by
    change ∫ t, _ ∂(l • ny) = _
    rw [integral_smul_nnreal_measure, NNReal.smul_def, Complex.real_smul]
    rfl
  have hsB : twistedOrbitalIntegral (entrywiseAut (factorFrobeniusOver D q) (r + 1)) z
      (l • nz) ⇑φ = (l : ℂ) * sigmaOrbitalIntegral (factorFrobeniusOver D q) (r + 1) z nz ⇑φ := by
    change ∫ t, _ ∂(l • nz) = _
    rw [integral_smul_nnreal_measure, NNReal.smul_def, Complex.real_smul]
    rfl
  have hl : (l : ℂ) ≠ 0 := by exact_mod_cast hl0'
  apply mul_left_cancel₀ hl
  rw [← hsA, hA, key, ← hB, hsB]
  ring

end SplitChartCyclicFactor

section Statement

attribute [local instance] matchingFactorGeneralLinearLocallyCompact matchingFactorGeneralLinearT2
  matchingFactorGeneralLinearSecondCountable
set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 1600000 in
/-- **The singular orbital identity on one upper factor, for self-dual measures.** The factor
test functions and their base change are concordant (`SplitFactorData.concord`), so
`singularIdentity_of_selfDual` applies with the normalized spherical Haar measure on
`GL_{r+1}(K_w)` and `upperFactorHaar` on `GL_{r+1}(K_w ⊗ L)`. -/
theorem upperFactorSingularIdentity : UpperFactorSingularIdentityStatement.{u, v, w, uU} := by
  intro E K A _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ σ r p _ c θ nfun j D hsplit Fd w b hb y z hy hz ψ
    my _ _ mz _ _ ny nz hny hnz hself
  have := (splitPlaceField w.1).canonicalGeneralLinearLocallyCompactSpace (r + 1)
  haveI : (sphericalHaar (splitPlaceField w.1) r).IsInvInvariant :=
    Langlands.Unramified.sphericalHaar_isInvInvariant _ r
  haveI : (sphericalHaar (splitPlaceField w.1) r).IsMulRightInvariant := by
    rw [sphericalHaar_eq_generalLinearHaar]
    exact RankinSelberg.generalLinearHaarRightInvariant _ _
  haveI : (sphericalHaar (splitPlaceField w.1) r).Regular :=
    RankinSelberg.normalizedCompactOpenHaar_regular _ _
  haveI : (upperFactorHaar D Fd w).Regular :=
    Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure _
  have hφlc : IsLocallyConstant (upperFactorFunction D hsplit Fd w) := by
    have h : upperFactorFunction D hsplit Fd w = ∏ s, fun x => factorTestFunction D hsplit Fd w s
        (cyclicProductGLCoordinates (n := r + 1) (Fd w).cc (Fd w).hc (Fd w).hc' x s) := by
      funext x
      rw [Finset.prod_apply]
      rfl
    rw [h]
    exact Finset.prod_induction _ IsLocallyConstant (fun _ _ hu hv => hu.mul hv)
      IsLocallyConstant.one fun s _ =>
        (factorTestFunction D hsplit Fd w s).val.locallyConstant.comp_continuous
          ((continuous_apply s).comp
            (cyclicProductGLCoordinates (n := r + 1) (Fd w).cc (Fd w).hc (Fd w).hc').continuous)
  let φ : SchwartzBruhat (GeneralLinear (r + 1)
      (w.1.1.adicCompletion K ⊗[BaseField p] D.extension.field.Carrier)) :=
    ⟨upperFactorFunction D hsplit Fd w, hφlc, hasCompactSupport_upperFactorFunction D hsplit Fd w⟩
  exact (splitChartCyclicFactor D w.1
    (placeLabelAlgHom D.geometric (Nat.succ_pos r) w.1)).singularIdentity_of_selfDual
    ψ y z hy hz (sphericalHaar (splitPlaceField w.1) r) (upperFactorHaar D Fd w)
    (b (List.ofFn (factorTestFunction D hsplit Fd w)).prod).val φ
    ((Fd w).concord r b hb (factorTestFunction D hsplit Fd w)) my mz ny nz hny hnz hself

end Statement

end Langlands.Shimura.KottwitzLocal
