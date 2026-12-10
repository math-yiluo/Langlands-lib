import Langlands.Shimura.Unitary.KottwitzSplitChartFactorCommutantMeasures
import Langlands.Shimura.Unitary.KottwitzSplitChartSliceGerm
import Langlands.BaseChange.TwistedCharacter.CommutantTorusSlices
import Langlands.BaseChange.TwistedCharacter.CyclicFixedAlgebraTraces
import Langlands.Algebra.MatrixRingLength
import Langlands.Representation.GodementJacquet.SimpleAlgebra.IdempotentInduction

/-! # The germ value for self-dual measures on one factor of a split chart

Let `C` be continuous cyclic coordinates on the factor `R = K_w ⊗[ℚ_p] L` of a split chart,
with field factor `L'`. Let `y ∈ GL_{r+1}(K_w)` be semisimple and let `z ∈ GL_{r+1}(R)` have
cyclic norm `y`. Give the commutant `O[y]` of `y` and the fixed algebra `S[z]` of the ordered
product of `z` the unit Haar measures of the self-dual measures of `factorCommutantTraceForm`
and `factorTwistedCommutantTraceForm` for a character `ψ` of `ℚ_p`
(`factorCommutantUnitHaar`, `factorTwistedCommutantUnitHaar`). If Schwartz–Bruhat functions
`b_A` on `O[y]` and `b_B` on `S[z]` have equal orbital integrals at matched slice points near
the identity, then `b_A(0) = (-1)^{len(C_y) - len(C'_z)} b_B(0)`, where `C_y` and `C'_z` are the
commutant and the twisted commutant with their lengths as modules over themselves
(`germ_value_selfDual`).

The proof decomposes `O[y] ≅ ∏ M_{d_i}(K_i)` (`exists_centralizer_matrixProduct`) and
`S[z] ≅ ∏ B_i` into the paired factors of the twisted fixed algebra, with
`B_i ≅ M_{m_i}(D_i)` of reduced degree `d_i`. The two measures become products of
reduced-trace unit Haar measures for the same characters (`factorCommutant_selfDual_eq_pi`,
`factorTwistedCommutant_selfDual_eq_pi`, with the constants of `commutantTrace_eq_sum` and
`twistedFixedTrace_eq_sum`), common subfields `T_i` of degree `d_i` and the torus element and
conjugator of `exists_torus_norm_element` and `exists_conj_commonSubfield` give the data of
`germ_value_of_sliceOrbitalMatching`, and the lengths are `∑ d_i` and `∑ m_i`
(`length_toNat_eq_sum`). -/

noncomputable section

open NumberField IsDedekindDomain MeasureTheory Topology
open scoped TensorProduct Langlands.Global.AdelicFunctoriality.FiniteExtension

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

local instance subgroupBorelSpace₇ {G : Type*} [Group G] [TopologicalSpace G]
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

section CommutantMeasure

attribute [local instance] factorCommutantAlgebra

/-- The unit Haar measure of the self-dual measure of `factorCommutantTraceForm` for `ψ`
(`unitHaarOfAdditive`), carried to the units of `O[y]`. The commutant and its units carry
their Borel σ-algebras, as in `FactorSelfDualMeasures`. -/
def factorCommutantUnitHaar (ψ : UnitaryAdditiveCharacter (BaseField p))
    (y : GeneralLinear (r + 1) F) [MeasurableSpace (O[y])ˣ] : Measure (O[y])ˣ :=
  letI : MeasurableSpace (factorCommutant q y) := borel _
  letI : MeasurableSpace (factorCommutant q y)ˣ := borel _
  letI : IsTopologicalRing (factorCommutant q y) :=
    inferInstanceAs (IsTopologicalRing (factorCommutant q y).toSubring)
  letI : LocallyCompactSpace (factorCommutant q y) :=
    have := isModuleTopology_factorCommutant q y
    have := finiteDimensional_factorCommutant q y
    have := baseField_locallyCompactSpace p
    (locallyCompact_t2_of_isModuleTopology (BaseField p) (factorCommutant q y)).1
  (unitHaarOfAdditive (factorCommutant q y)
      (pairingSelfDualMeasure ψ (factorCommutantTraceForm q y))).map
    (Units.map (factorCommutantFixedEquiv y).toRingEquiv.toMonoidHom)

end CommutantMeasure

namespace SplitChartCyclicFactor

variable (C : SplitChartCyclicFactor D q e)

local notation "S[" z "]" => fieldFixedAlgebra C z
local notation "J[" z "]" => fieldUnitEmbedding C z
local notation "I[" y "]" => commutantUnitEmbedding (n := r + 1) (q := q) y

/-- The fixed algebra on the field factor is a topological ring. -/
local instance fieldFixedAlgebra_isTopologicalRing₃ (z : H) : IsTopologicalRing (S[z]) :=
  inferInstanceAs (IsTopologicalRing (S[z]).toSubring)

/-- The commutant of a matrix over `K_w` is a topological ring. -/
local instance commutant_isTopologicalRing₃ (y : GeneralLinear (r + 1) F) :
    IsTopologicalRing (O[y]) :=
  inferInstanceAs (IsTopologicalRing (O[y]).toSubring)

section TwistedCommutantMeasure

attribute [local instance] factorTwistedCommutantAlgebra

/-- The unit Haar measure of the self-dual measure of `factorTwistedCommutantTraceForm` for
`ψ` (`unitHaarOfAdditive`), carried to the units of the field fixed algebra `S[z]` by the zeroth
cyclic coordinate. The twisted commutant and its units carry their Borel σ-algebras, as in
`FactorSelfDualMeasures`. -/
def factorTwistedCommutantUnitHaar (ψ : UnitaryAdditiveCharacter (BaseField p)) (z : H)
    [MeasurableSpace (S[z])ˣ] : Measure (S[z])ˣ :=
  letI : MeasurableSpace (factorTwistedCommutant D q z) := borel _
  letI : MeasurableSpace (factorTwistedCommutant D q z)ˣ := borel _
  letI : IsTopologicalRing (factorTwistedCommutant D q z) :=
    inferInstanceAs (IsTopologicalRing (factorTwistedCommutant D q z).toSubring)
  letI : LocallyCompactSpace (factorTwistedCommutant D q z) :=
    have := isModuleTopology_factorTwistedCommutant D q z
    have := finiteDimensional_factorTwistedCommutant D q z
    have := baseField_locallyCompactSpace p
    (locallyCompact_t2_of_isModuleTopology (BaseField p) (factorTwistedCommutant D q z)).1
  (unitHaarOfAdditive (factorTwistedCommutant D q z)
      (pairingSelfDualMeasure ψ (factorTwistedCommutantTraceForm D q z))).map
    (Units.map (C.factorTwistedCommutantFieldEquiv z).toRingEquiv.toMonoidHom)

end TwistedCommutantMeasure

set_option maxHeartbeats 3200000 in
set_option synthInstance.maxHeartbeats 400000 in
/-- **The germ value for self-dual measures, in factor coordinates.** Given the decomposition
`e_A : C_y ≅ ∏ M_{d_i}(K_i)` of the commutant of `y` and a norm conjugator `a` of the ordered
product of `z`, matched slice orbital integrals for the self-dual unit Haar measures give
`b_A(0) = (-1)^{len(C_y) - len(C'_z)} b_B(0)`. -/
theorem germ_value_selfDual_of_factors
    (hGerm : ProductInnerFormEllipticGermIdentityStatement.{v})
    (hShift : PowerShiftTestTransferStatement.{v})
    (ψ : UnitaryAdditiveCharacter (BaseField p))
    (z : H) (y : GeneralLinear (r + 1) F) (a : G)
    (ha : a⁻¹ * cyclicNorm C.frobenius C.degree (C.orderedProduct z) * a =
      baseChange F L (r + 1) y)
    (hy : Module.End.IsSemisimple (Matrix.toLinAlgEquiv' y.val))
    {ι : Type v} [Fintype ι] [DecidableEq ι] {Kf : ι → Type v} [∀ i, Field (Kf i)]
    [∀ i, Algebra F (Kf i)] [∀ i, FiniteDimensional F (Kf i)] [∀ i, TopologicalSpace (Kf i)]
    [∀ i, ValuativeRel (Kf i)] [∀ i, IsModuleTopology F (Kf i)]
    [∀ i, IsNonarchimedeanLocalField (Kf i)] {d : ι → ℕ} [∀ i, NeZero (d i)]
    (eAC : Subalgebra.centralizer F {y.val} ≃ₐ[F] Langlands.Algebra.MatrixProduct Kf d)
    [MeasurableSpace (O[y])ˣ] [BorelSpace (O[y])ˣ]
    [MeasurableSpace (S[z])ˣ] [BorelSpace (S[z])ˣ]
    [MeasurableSpace G] [BorelSpace G]
    (VA : Set (O[y])) (hVA : VA ∈ 𝓝 0) (VB : Set (S[z])) (hVB : VB ∈ 𝓝 0)
    (bA : SchwartzBruhat (O[y])) (bB : SchwartzBruhat (S[z]))
    (hm : ∀ (uA : (O[y])ˣ) (uB : (S[z])ˣ), uA.val - 1 ∈ VA → uB.val - 1 ∈ VB →
      ∀ g : G, g⁻¹ * cyclicNorm C.frobenius C.degree (J[z] uB * C.orderedProduct z) * g =
          baseChange F L (r + 1) (I[y] uA * y) →
        JacquetLanglands.IsRegularSemisimple (I[y] uA * y) →
        ∀ (μCA : Measure (conjugationCentralizer (uA.val - 1))) [μCA.IsHaarMeasure]
          [μCA.IsMulRightInvariant]
          (μCB : Measure (conjugationCentralizer (uB.val - 1))) [μCB.IsHaarMeasure]
          [μCB.IsMulRightInvariant]
          (νA : Measure (LeftQuotient (conjugationCentralizer (uA.val - 1))))
          (νB : Measure (LeftQuotient (conjugationCentralizer (uB.val - 1)))),
          IsCompatible _ (factorCommutantUnitHaar ψ y) μCA νA →
          IsCompatible _ (C.factorTwistedCommutantUnitHaar ψ z) μCB νB →
          μCB.map (fun t => g⁻¹ * J[z] t.val * g) =
            μCA.map (fun t => baseChange F L (r + 1) (I[y] t.val)) →
          OrbitalIntegralConverges (uA.val - 1) νA → OrbitalIntegralConverges (uB.val - 1) νB →
          ∫ t, orbitalIntegrand (uA.val - 1) bA t ∂νA =
            ∫ t, orbitalIntegrand (uB.val - 1) bB t ∂νB) :
    bA 0 = (-1 : ℂ) ^ (((Module.length (factorCommutant q y) (factorCommutant q y)).toNat : ℤ) -
        (Module.length (factorTwistedCommutant D q z) (factorTwistedCommutant D q z)).toNat) *
      bB 0 := by
  classical
  letI := factorCommutantAlgebra (q := q) y
  letI := factorTwistedCommutantAlgebra (D := D) (q := q) z
  -- the field factor and the degree
  let : IsModuleTopology F L := PadicField.padicTowerModuleTopology p _ _
  let : Module.Finite F L := C.isCyclicAlgebra.1
  have hd : 0 < C.degree := by
    rw [← C.isCyclicAlgebra.2.1]
    exact Module.finrank_pos
  -- the fields `K_i`
  have : ∀ i, IsTopologicalRing (Kf i) := fun i => IsModuleTopology.isTopologicalRing F (Kf i)
  have : ∀ i, CharZero (Kf i) := fun i =>
    charZero_of_injective_algebraMap (algebraMap F (Kf i)).injective
  have : ∀ i, Algebra.IsSeparable F (Kf i) := fun i =>
    Algebra.IsAlgebraic.isSeparable_of_perfectField
  -- the commutant side: `A_i = M_{d_i}(K_i)`
  let eA : O[y] ≃ₐ[F] Langlands.Algebra.MatrixProduct Kf d := (commutantFixedCentralizerEquiv y).trans eAC
  letI : ∀ i, MeasurableSpace (Matrix (Fin (d i)) (Fin (d i)) (Kf i)) := fun i => borel _
  haveI : ∀ i, BorelSpace (Matrix (Fin (d i)) (Fin (d i)) (Kf i)) := fun i => ⟨rfl⟩
  letI : ∀ i, MeasurableSpace (Matrix (Fin (d i)) (Fin (d i)) (Kf i))ˣ := fun i => borel _
  haveI : ∀ i, BorelSpace (Matrix (Fin (d i)) (Fin (d i)) (Kf i))ˣ := fun i => ⟨rfl⟩
  letI : MeasurableSpace (Langlands.Algebra.MatrixProduct Kf d)ˣ := borel _
  haveI : BorelSpace (Langlands.Algebra.MatrixProduct Kf d)ˣ := ⟨rfl⟩
  have : ∀ i, IsModuleTopology (Kf i) (Matrix (Fin (d i)) (Fin (d i)) (Kf i)) := fun i =>
    inferInstanceAs (IsModuleTopology (Kf i) (Fin (d i) → Fin (d i) → Kf i))
  have : ∀ i, IsModuleTopology F (Matrix (Fin (d i)) (Fin (d i)) (Kf i)) := fun i =>
    inferInstanceAs (IsModuleTopology F (Fin (d i) → Fin (d i) → Kf i))
  have : ∀ i, LocallyCompactSpace (Matrix (Fin (d i)) (Fin (d i)) (Kf i)) := fun i =>
    inferInstanceAs (LocallyCompactSpace (Fin (d i) → Fin (d i) → Kf i))
  have : ∀ i, T2Space (Matrix (Fin (d i)) (Fin (d i)) (Kf i)) := fun i =>
    inferInstanceAs (T2Space (Fin (d i) → Fin (d i) → Kf i))
  -- the twisted side: the paired factors `B_i`
  letI : ∀ i, TopologicalSpace ((TwistedFixedFactor C.isCyclicAlgebra (C.orderedProduct z) y a ha hy eAC) i) := fun i => moduleTopology (Kf i) ((TwistedFixedFactor C.isCyclicAlgebra (C.orderedProduct z) y a ha hy eAC) i)
  haveI : ∀ i, IsModuleTopology (Kf i) ((TwistedFixedFactor C.isCyclicAlgebra (C.orderedProduct z) y a ha hy eAC) i) := fun i => ⟨rfl⟩
  have : ∀ i, IsTopologicalRing ((TwistedFixedFactor C.isCyclicAlgebra (C.orderedProduct z) y a ha hy eAC) i) := fun i => IsModuleTopology.isTopologicalRing (Kf i) ((TwistedFixedFactor C.isCyclicAlgebra (C.orderedProduct z) y a ha hy eAC) i)
  have hBtop : ∀ i, IsModuleTopology F ((TwistedFixedFactor C.isCyclicAlgebra (C.orderedProduct z) y a ha hy eAC) i) := fun i =>
    isModuleTopology_of_isScalarTower F (Kf i) ((TwistedFixedFactor C.isCyclicAlgebra (C.orderedProduct z) y a ha hy eAC) i)
  have : ∀ i, LocallyCompactSpace ((TwistedFixedFactor C.isCyclicAlgebra (C.orderedProduct z) y a ha hy eAC) i) := fun i =>
    (locallyCompact_t2_of_isModuleTopology (Kf i) ((TwistedFixedFactor C.isCyclicAlgebra (C.orderedProduct z) y a ha hy eAC) i)).1
  have : ∀ i, T2Space ((TwistedFixedFactor C.isCyclicAlgebra (C.orderedProduct z) y a ha hy eAC) i) := fun i => (locallyCompact_t2_of_isModuleTopology (Kf i) ((TwistedFixedFactor C.isCyclicAlgebra (C.orderedProduct z) y a ha hy eAC) i)).2
  letI : ∀ i, MeasurableSpace ((TwistedFixedFactor C.isCyclicAlgebra (C.orderedProduct z) y a ha hy eAC) i) := fun i => borel _
  haveI : ∀ i, BorelSpace ((TwistedFixedFactor C.isCyclicAlgebra (C.orderedProduct z) y a ha hy eAC) i) := fun i => ⟨rfl⟩
  letI : ∀ i, MeasurableSpace ((TwistedFixedFactor C.isCyclicAlgebra (C.orderedProduct z) y a ha hy eAC) i)ˣ := fun i => borel _
  haveI : ∀ i, BorelSpace ((TwistedFixedFactor C.isCyclicAlgebra (C.orderedProduct z) y a ha hy eAC) i)ˣ := fun i => ⟨rfl⟩
  letI : MeasurableSpace (∀ i, (TwistedFixedFactor C.isCyclicAlgebra (C.orderedProduct z) y a ha hy eAC) i)ˣ := borel _
  haveI : BorelSpace (∀ i, (TwistedFixedFactor C.isCyclicAlgebra (C.orderedProduct z) y a ha hy eAC) i)ˣ := ⟨rfl⟩
  let eB : S[z] ≃ₐ[F] ∀ i, (TwistedFixedFactor C.isCyclicAlgebra (C.orderedProduct z) y a ha hy eAC) i :=
    (ULift.algEquiv : ULift.{v} (S[z]) ≃ₐ[F] S[z]).symm.trans
      (Langlands.Algebra.pairedFactorAlgEquiv (liftedFixedCenterEquiv C.isCyclicAlgebra (C.orderedProduct z) y a
        ha hy eAC))
  -- continuity of the coordinate isomorphisms
  have : IsModuleTopology F (Matrix (Fin (r + 1)) (Fin (r + 1)) F) :=
    inferInstanceAs (IsModuleTopology F (Fin (r + 1) → Fin (r + 1) → F))
  have : IsModuleTopology F (O[y]) :=
    UnitConjugation.isModuleTopology_submodule (Subalgebra.toSubmodule (O[y]))
  have : IsModuleTopology F (Matrix (Fin (r + 1)) (Fin (r + 1)) L) :=
    inferInstanceAs (IsModuleTopology F (Fin (r + 1) → Fin (r + 1) → L))
  have : IsModuleTopology F (S[z]) :=
    UnitConjugation.isModuleTopology_submodule (Subalgebra.toSubmodule (S[z]))
  have : ContinuousAdd (O[y]) := IsModuleTopology.toContinuousAdd F (O[y])
  have : ContinuousSMul F (O[y]) := IsModuleTopology.toContinuousSMul F (O[y])
  have : ContinuousAdd (S[z]) := IsModuleTopology.toContinuousAdd F (S[z])
  have : ContinuousSMul F (S[z]) := IsModuleTopology.toContinuousSMul F (S[z])
  have : ContinuousAdd (Langlands.Algebra.MatrixProduct Kf d) := IsModuleTopology.toContinuousAdd F _
  have : ContinuousSMul F (Langlands.Algebra.MatrixProduct Kf d) := IsModuleTopology.toContinuousSMul F _
  have : ∀ i, ContinuousSMul F ((TwistedFixedFactor C.isCyclicAlgebra (C.orderedProduct z) y a ha hy eAC) i) := fun i =>
    IsModuleTopology.toContinuousSMul F _
  have hBpi : IsModuleTopology F (∀ i, (TwistedFixedFactor C.isCyclicAlgebra (C.orderedProduct z) y a ha hy eAC) i) :=
    @IsModuleTopology.instPi F _ _ ι _ (fun i => (TwistedFixedFactor C.isCyclicAlgebra (C.orderedProduct z) y a ha hy eAC) i) _ (fun i => Algebra.toModule) _
      hBtop
  have : ContinuousAdd (∀ i, (TwistedFixedFactor C.isCyclicAlgebra (C.orderedProduct z) y a ha hy eAC) i) := IsModuleTopology.toContinuousAdd F _
  have : ContinuousSMul F (∀ i, (TwistedFixedFactor C.isCyclicAlgebra (C.orderedProduct z) y a ha hy eAC) i) := IsModuleTopology.toContinuousSMul F _
  have heA : Continuous eA.toRingEquiv := IsModuleTopology.continuous_of_linearMap eA.toLinearMap
  have heA' : Continuous eA.toRingEquiv.symm :=
    IsModuleTopology.continuous_of_linearMap eA.symm.toLinearMap
  have heB : Continuous eB.toRingEquiv := IsModuleTopology.continuous_of_linearMap eB.toLinearMap
  have heB' : Continuous eB.toRingEquiv.symm :=
    IsModuleTopology.continuous_of_linearMap eB.symm.toLinearMap
  -- the trace constants and the characters
  let cA : ∀ i, (Kf i)ˣ := fun i =>
    Units.mk0 (commutantFactorConstant y eAC i) (commutantFactorConstant_ne_zero y eAC i)
  let ψi : ∀ i, UnitaryAdditiveCharacter (Kf i) := fun i =>
    (ψ.tracePullback : UnitaryAdditiveCharacter F).tracePullback.scale (cA i)
  have : ∀ i, SigmaFinite
      (reducedTraceUnitHaar (Kf i) (Matrix (Fin (d i)) (Fin (d i)) (Kf i)) (ψi i)) := fun i =>
    sigmaFinite_reducedTraceUnitHaar (Kf i) _ (ψi i)
  have : ∀ i, SigmaFinite (reducedTraceUnitHaar (Kf i) ((TwistedFixedFactor C.isCyclicAlgebra (C.orderedProduct z) y a ha hy eAC) i) (ψi i)) := fun i =>
    sigmaFinite_reducedTraceUnitHaar (Kf i) _ (ψi i)
  have hA : ∀ Y : O[y], (Y : MF).trace = ∑ i, Algebra.trace F (Kf i)
      ((cA i : Kf i) * reducedTraceLinear (Kf i) (Matrix (Fin (d i)) (Fin (d i)) (Kf i))
        (eA Y i)) := fun Y => by
    refine Eq.trans ?_ (commutantTrace_eq_sum y eAC (eA Y))
    rw [commutantTrace_apply]
    change _ = ((eAC.symm (eAC (commutantFixedCentralizerEquiv y Y)) :
      Subalgebra.centralizer F {y.val}) : MF).trace
    rw [AlgEquiv.symm_apply_apply]
    rfl
  have hB : ∀ Y : S[z], (Module.finrank F L : F)⁻¹ *
      Algebra.trace F L (Y : Matrix (Fin (r + 1)) (Fin (r + 1)) L).trace =
      ∑ i, Algebra.trace F (Kf i) ((cA i : Kf i) * reducedTraceLinear (Kf i) ((TwistedFixedFactor C.isCyclicAlgebra (C.orderedProduct z) y a ha hy eAC) i) (eB Y i)) :=
    fun Y => (twistedFixedTrace_pairedFactorAlgEquiv C.isCyclicAlgebra (C.orderedProduct z) y a
      ha hy eAC Y).symm.trans
      (twistedFixedTrace_eq_sum C.isCyclicAlgebra (C.orderedProduct z) y a ha hy eAC (eB Y))
  -- the measures in product coordinates
  letI : MeasurableSpace (factorCommutant q y) := borel _
  letI : MeasurableSpace (factorCommutant q y)ˣ := borel _
  haveI : BorelSpace (factorCommutant q y) := ⟨rfl⟩
  haveI : BorelSpace (factorCommutant q y)ˣ := ⟨rfl⟩
  letI : IsTopologicalRing (factorCommutant q y) :=
    inferInstanceAs (IsTopologicalRing (factorCommutant q y).toSubring)
  letI : LocallyCompactSpace (factorCommutant q y) :=
    have := isModuleTopology_factorCommutant q y
    have := finiteDimensional_factorCommutant q y
    have := baseField_locallyCompactSpace p
    (locallyCompact_t2_of_isModuleTopology (BaseField p) (factorCommutant q y)).1
  letI : MeasurableSpace (factorTwistedCommutant D q z) := borel _
  letI : MeasurableSpace (factorTwistedCommutant D q z)ˣ := borel _
  haveI : BorelSpace (factorTwistedCommutant D q z) := ⟨rfl⟩
  haveI : BorelSpace (factorTwistedCommutant D q z)ˣ := ⟨rfl⟩
  letI : IsTopologicalRing (factorTwistedCommutant D q z) :=
    inferInstanceAs (IsTopologicalRing (factorTwistedCommutant D q z).toSubring)
  letI : LocallyCompactSpace (factorTwistedCommutant D q z) :=
    have := isModuleTopology_factorTwistedCommutant D q z
    have := finiteDimensional_factorTwistedCommutant D q z
    have := baseField_locallyCompactSpace p
    (locallyCompact_t2_of_isModuleTopology (BaseField p) (factorTwistedCommutant D q z)).1
  have hμA := factorCommutant_selfDual_eq_pi ψ y eA cA hA
  have hμB := C.factorTwistedCommutant_selfDual_eq_pi ψ z eB cA hB
  -- the common subfields `T_i`
  choose Tf instT algT hT hιM hιB using fun i =>
    exists_common_subfield_twistedFixedFactor C.isCyclicAlgebra (C.orderedProduct z) y a ha hy
      eAC i
  let ιM : ∀ i, Tf i →ₐ[Kf i] Matrix (Fin (d i)) (Fin (d i)) (Kf i) := fun i => (hιM i).some
  let ιB : ∀ i, Tf i →ₐ[Kf i] (TwistedFixedFactor C.isCyclicAlgebra (C.orderedProduct z) y a ha hy eAC) i := fun i => (hιB i).some
  letI : ∀ i, Algebra F (Tf i) := fun i =>
    ((algebraMap (Kf i) (Tf i)).comp (algebraMap F (Kf i))).toAlgebra
  haveI : ∀ i, IsScalarTower F (Kf i) (Tf i) := fun i =>
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : ∀ i, FiniteDimensional (Kf i) (Tf i) := fun i =>
    Module.finite_of_finrank_pos (by rw [hT i]; exact NeZero.pos _)
  haveI : ∀ i, FiniteDimensional F (Tf i) := fun i => Module.Finite.trans (Kf i) (Tf i)
  letI : ∀ i, TopologicalSpace (Tf i) := fun i => moduleTopology (Kf i) (Tf i)
  haveI : ∀ i, IsModuleTopology (Kf i) (Tf i) := fun i => ⟨rfl⟩
  have : ∀ i, IsTopologicalRing (Tf i) := fun i => IsModuleTopology.isTopologicalRing (Kf i) (Tf i)
  have : ∀ i, IsModuleTopology F (Tf i) := fun i =>
    isModuleTopology_of_isScalarTower F (Kf i) (Tf i)
  letI : MeasurableSpace (∀ i, Tf i)ˣ := borel _
  haveI : BorelSpace (∀ i, Tf i)ˣ := ⟨rfl⟩
  haveI : LocallyCompactSpace (∀ i, Tf i)ˣ :=
    GodementJacquet.SimpleAlgebra.locallyCompactSpace_units F (B := ∀ i, Tf i)
  obtain ⟨κ, hκ1, hκ2⟩ := exists_torus_norm_element C.isCyclicAlgebra (C.orderedProduct z) y a
    ha hy eAC ιM ιB
  obtain ⟨-, g, hg⟩ := exists_conj_commonSubfield C.isCyclicAlgebra (C.orderedProduct z) y a ha
    hy eAC hT ιM ιB
  -- regularity and convergence at power-shifted slice points
  obtain ⟨N, hN, _f, hNf⟩ := hShift ι Kf (fun i => Matrix (Fin (d i)) (Fin (d i)) (Kf i))
    (fun _ => C.degree) (fun _ => hd) 0
  have hy' : Module.End.IsSemisimple y.val.toLin' := hy
  have hreg := eventually_isRegularSemisimple_powerShift y hy' eAC hT ιM κ hκ1 C.degree hN
    (fun Y hY => (hNf Y hY).2)
  have hconvA : ∀ᶠ a in 𝓝 (0 : ∀ i, Tf i), (∀ i, Algebra.adjoin (Kf i) {a i} = ⊤) →
      ∀ uA : (O[y])ˣ,
        eA.toRingEquiv (uA.val - 1) =
          powerShift (fun _ : ι => C.degree) (piTorusEmbedding ιM a) →
      ∀ (μCA : Measure (conjugationCentralizer (uA.val - 1))) [μCA.IsHaarMeasure]
        [μCA.IsMulRightInvariant]
        (νA : Measure (LeftQuotient (conjugationCentralizer (uA.val - 1)))),
        IsCompatible _ (factorCommutantUnitHaar ψ y) μCA νA →
          OrbitalIntegralConverges (uA.val - 1) νA :=
    Filter.Eventually.of_forall fun a _ uA hu μCA _ _ νA hc => by
      have := hc.regular
      exact orbitalIntegralConverges_of_powerShift y eAC ιM C.degree a uA hu νA
  -- Wedderburn decomposition of the paired factors
  have : ∀ i, IsArtinianRing ((TwistedFixedFactor C.isCyclicAlgebra (C.orderedProduct z) y a ha hy eAC) i) := fun i => IsArtinianRing.of_finite (Kf i) ((TwistedFixedFactor C.isCyclicAlgebra (C.orderedProduct z) y a ha hy eAC) i)
  choose nb hnb Df instD algD hBD using fun i =>
    IsSimpleRing.exists_algEquiv_matrix_divisionRing (Kf i) ((TwistedFixedFactor C.isCyclicAlgebra (C.orderedProduct z) y a ha hy eAC) i)
  have hdeg : ∀ i, reducedDegree (Kf i) ((TwistedFixedFactor C.isCyclicAlgebra (C.orderedProduct z) y a ha hy eAC) i) = d i := fun i =>
    reducedDegree_twistedFixedFactor C.isCyclicAlgebra (C.orderedProduct z) y a ha hy eAC i
  have key := C.germ_value_of_sliceOrbitalMatching hGerm hShift z y ι Kf
    (fun i => Matrix (Fin (d i)) (Fin (d i)) (Kf i)) (TwistedFixedFactor C.isCyclicAlgebra (C.orderedProduct z) y a ha hy eAC) d nb Df (fun i => ⟨AlgEquiv.refl⟩)
    hBD hdeg Tf hT ιM ιB ψi Measure.haar eA.toRingEquiv heA heA' eB.toRingEquiv heB heB'
    (factorCommutantUnitHaar ψ y) (C.factorTwistedCommutantUnitHaar ψ z) hμA hμB hd
    VA hVA VB hVB bA bB hm κ
    (by
      change ((eAC.symm ((Langlands.Algebra.commonSubfieldToMatrix ιM :
        (∀ i, Tf i) →ₐ[F] Langlands.Algebra.MatrixProduct Kf d) κ) :
        Subalgebra.centralizer F {y.val}) : MF) = y.val
      rw [hκ1]
      rfl)
    (by
      change ((Langlands.Algebra.commonSubfieldToAlgebra (liftedFixedCenterEquiv C.isCyclicAlgebra
        (C.orderedProduct z) y a ha hy eAC) ιB κ).down : Matrix (Fin (r + 1)) (Fin (r + 1)) L) = _
      rw [hκ2]
      rfl)
    g (fun t => hg t) hreg hconvA
  -- the lengths
  have hlenA : (Module.length (factorCommutant q y) (factorCommutant q y)).toNat = ∑ i, d i :=
    Langlands.Algebra.length_toNat_eq_sum ((factorCommutantFixedEquiv y).trans eA).toRingEquiv
      d Kf fun i => ⟨RingEquiv.refl _⟩
  have hlenB : (Module.length (factorTwistedCommutant D q z)
      (factorTwistedCommutant D q z)).toNat = ∑ i, nb i :=
    Langlands.Algebra.length_toNat_eq_sum
      ((C.factorTwistedCommutantFieldEquiv z).trans eB).toRingEquiv nb Df
      fun i => ⟨(hBD i).some.toRingEquiv⟩
  rw [key, hlenA, hlenB]
  congr 1
  have h1 : (-1 : ℂ) ≠ 0 := neg_ne_zero.mpr one_ne_zero
  simp only [zpow_sub₀ h1, zpow_natCast, Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum]

set_option maxHeartbeats 3200000 in
/-- **The germ value for self-dual measures.** Let `y ∈ GL_{r+1}(K_w)` be semisimple and let
`z ∈ GL_{r+1}(R)` have cyclic norm `y`. If Schwartz–Bruhat functions `b_A` on `O[y]` and `b_B` on
`S[z]` have equal orbital integrals, for the self-dual unit Haar measures, at matched slice points
near the identity, then `b_A(0) = (-1)^{len(C_y) - len(C'_z)} b_B(0)`. -/
theorem germ_value_selfDual
    (hGerm : ProductInnerFormEllipticGermIdentityStatement.{v})
    (hShift : PowerShiftTestTransferStatement.{v})
    (ψ : UnitaryAdditiveCharacter (BaseField p))
    (z : H) (y : GeneralLinear (r + 1) F)
    (hz : cyclicNorm (factorFrobeniusOver D q) (localDegree p θ nfun * j) z =
      baseChange F R (r + 1) y)
    (hy : Module.End.IsSemisimple (Matrix.toLinAlgEquiv' y.val))
    [MeasurableSpace (O[y])ˣ] [BorelSpace (O[y])ˣ]
    [MeasurableSpace (S[z])ˣ] [BorelSpace (S[z])ˣ]
    [MeasurableSpace G] [BorelSpace G]
    (VA : Set (O[y])) (hVA : VA ∈ 𝓝 0) (VB : Set (S[z])) (hVB : VB ∈ 𝓝 0)
    (bA : SchwartzBruhat (O[y])) (bB : SchwartzBruhat (S[z]))
    (hm : ∀ (uA : (O[y])ˣ) (uB : (S[z])ˣ), uA.val - 1 ∈ VA → uB.val - 1 ∈ VB →
      ∀ g : G, g⁻¹ * cyclicNorm C.frobenius C.degree (J[z] uB * C.orderedProduct z) * g =
          baseChange F L (r + 1) (I[y] uA * y) →
        JacquetLanglands.IsRegularSemisimple (I[y] uA * y) →
        ∀ (μCA : Measure (conjugationCentralizer (uA.val - 1))) [μCA.IsHaarMeasure]
          [μCA.IsMulRightInvariant]
          (μCB : Measure (conjugationCentralizer (uB.val - 1))) [μCB.IsHaarMeasure]
          [μCB.IsMulRightInvariant]
          (νA : Measure (LeftQuotient (conjugationCentralizer (uA.val - 1))))
          (νB : Measure (LeftQuotient (conjugationCentralizer (uB.val - 1)))),
          IsCompatible _ (factorCommutantUnitHaar ψ y) μCA νA →
          IsCompatible _ (C.factorTwistedCommutantUnitHaar ψ z) μCB νB →
          μCB.map (fun t => g⁻¹ * J[z] t.val * g) =
            μCA.map (fun t => baseChange F L (r + 1) (I[y] t.val)) →
          OrbitalIntegralConverges (uA.val - 1) νA → OrbitalIntegralConverges (uB.val - 1) νB →
          ∫ t, orbitalIntegrand (uA.val - 1) bA t ∂νA =
            ∫ t, orbitalIntegrand (uB.val - 1) bB t ∂νB) :
    bA 0 = (-1 : ℂ) ^ (((Module.length (factorCommutant q y) (factorCommutant q y)).toNat : ℤ) -
        (Module.length (factorTwistedCommutant D q z) (factorTwistedCommutant D q z)).toNat) *
      bB 0 := by
  obtain ⟨a, ha⟩ := (C.isNormAssociated_orderedProduct_iff z y).mpr
    ⟨1, by rw [inv_one, one_mul, mul_one, hz]⟩
  obtain ⟨ι, _, _, Kf, d, _, _, _, _, _, hKtop, hKloc, hd, ⟨eAC⟩⟩ :=
    exists_centralizer_matrixProduct y.val hy
  exact C.germ_value_selfDual_of_factors hGerm hShift ψ z y a ha hy eAC VA hVA VB hVB bA bB hm


end SplitChartCyclicFactor

end Langlands.Shimura.KottwitzLocal
