import Langlands.Shimura.Unitary.KottwitzSplitChartRegularIdentity
import Langlands.Shimura.Unitary.KottwitzSplitTwistedCentralizerChart
import Langlands.HarmonicAnalysis.UnitConjugation.IdentityDerivativeChartVolume
import Langlands.HarmonicAnalysis.UnitConjugation.SelfDualPairingTransport
import Langlands.Algebra.BaseChangeCentralizerUnits
import Langlands.BaseChange.TwistedCharacter.MatrixSemisimplicity
import Mathlib.RingTheory.Length

/-! # The singular orbital identity on one factor of a split chart, for self-dual measures -/

noncomputable section

open NumberField IsDedekindDomain Topology MeasureTheory
open scoped TensorProduct Langlands.Global.AdelicFunctoriality.FiniteExtension

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u v w uU uF

namespace Langlands.Shimura.KottwitzLocal

open KottwitzUnramified KottwitzDual Langlands.Global Langlands.Global.AdelicFunctoriality
open Langlands.BaseChange Langlands.TraceFormula Langlands.Unramified Langlands.Correspondence
open Langlands.QuotientIntegration Langlands.HarmonicAnalysis Langlands.HarmonicAnalysis.UnitConjugation

attribute [local instance high] Langlands.BaseChange.leftQuotientMeasurableSpace
attribute [local instance] Langlands.BaseChange.leftQuotient_borelSpace

section FactorSingular

variable {E : Type u} {K : Type v} {A : Type w}
variable [Field E] [NumberField E] [IsTotallyReal E]
variable [Field K] [NumberField K] [IsTotallyComplex K]
variable [Algebra E K] [Algebra.IsQuadraticExtension E K]
variable [Ring A] [Algebra K A] [Algebra E A] [IsScalarTower E K A]
variable [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A] [Module.Finite ℚ A]
variable {σ : SecondKindInvolution E K A} {r p : ℕ} [Fact p.Prime]
variable {c : UnramifiedChart σ (rationalPrimePlace p) (r + 1)} {θ : ℂ →+* PadicAlgCl p}
variable {nfun : (K →+* ℂ) → ℕ} {j : ℕ}

attribute [local instance] padicFieldCharZero

attribute [local instance] splitGeometricBaseAlgebra extensionAlgebraInst extensionScalarTowerInst
  factorAlgebra factorFieldAlgebra factorField_isScalarTower

attribute [local instance] heckeFieldTopology heckeFieldValuativeRel heckeFieldLocalField
  heckeGeneralLinearTopology heckeGeneralLinearTopologicalGroup heckeGeneralLinearT2
  heckeGeneralLinearMeasurable heckeGeneralLinearBorel

attribute [local instance] productGeneralLinearMeasurable productGeneralLinearBorel

attribute [local instance] factorTopology factor_isModuleTopology factor_isTopologicalRing
  baseField_properSpace

/-- `ℚ_p` acts on the canonical copy of `K_w` through the completion map. -/
local instance splitPlaceFieldBaseAlgebra (w : FinitePlacesAbove K (rationalPrimePlace p)) :
    Algebra (BaseField p) (splitPlaceField w).Carrier :=
  (FiniteExtension.completionMap (rationalPrimePlace p) w.1).toAlgebra

variable (D : TestDatum.{u, v, w, uU} c θ nfun j)

local notation "L" => D.extension.field.Carrier

/-- The commutant of a matrix of `GL_{r+1}(K_w)`, as a `ℚ_p`-algebra. -/
abbrev factorCommutant (w : FinitePlacesAbove K (rationalPrimePlace p))
    (y : GeneralLinear (r + 1) (splitPlaceField w).Carrier) :
    Subalgebra (BaseField p) (Matrix (Fin (r + 1)) (Fin (r + 1)) (splitPlaceField w).Carrier) :=
  Subalgebra.centralizer (BaseField p) {y.val}

/-- The trace form `(X, Y) ↦ Tr_{K_w/ℚ_p}(tr(X Y))` on `M_{r+1}(K_w)`. -/
def factorMatrixTraceForm (w : FinitePlacesAbove K (rationalPrimePlace p)) :
    LinearMap.BilinForm (BaseField p)
      (Matrix (Fin (r + 1)) (Fin (r + 1)) (splitPlaceField w).Carrier) :=
  LinearMap.mk₂ (BaseField p)
    (fun X Y => Algebra.trace (BaseField p) (splitPlaceField w).Carrier (Matrix.trace (X * Y)))
    (fun X₁ X₂ Y => by rw [add_mul, Matrix.trace_add, map_add])
    (fun s X Y => by rw [smul_mul_assoc, Matrix.trace_smul, map_smul])
    (fun X Y₁ Y₂ => by rw [mul_add, Matrix.trace_add, map_add])
    (fun s X Y => by rw [mul_smul_comm, Matrix.trace_smul, map_smul])

/-- The trace form restricted to the commutant. -/
def factorCommutantTraceForm (w : FinitePlacesAbove K (rationalPrimePlace p))
    (y : GeneralLinear (r + 1) (splitPlaceField w).Carrier) :
    LinearMap.BilinForm (BaseField p) (factorCommutant w y) :=
  (factorMatrixTraceForm w).compl₁₂ (factorCommutant w y).val.toLinearMap
    (factorCommutant w y).val.toLinearMap

/-- The entrywise Frobenius on `M_{r+1}(K_w ⊗ L)`, as a `ℚ_p`-algebra automorphism. -/
abbrev factorMatrixFrobenius (w : FinitePlacesAbove K (rationalPrimePlace p)) :
    Matrix (Fin (r + 1)) (Fin (r + 1)) (w.1.adicCompletion K ⊗[BaseField p] L) ≃ₐ[BaseField p]
      Matrix (Fin (r + 1)) (Fin (r + 1)) (w.1.adicCompletion K ⊗[BaseField p] L) :=
  ((factorFrobenius D w).restrictScalars (BaseField p)).mapMatrix

/-- The twisted commutant `{X | z Φ(X) = X z}` of a matrix of `GL_{r+1}(K_w ⊗ L)`. -/
abbrev factorTwistedCommutant (w : FinitePlacesAbove K (rationalPrimePlace p))
    (z : GeneralLinear (r + 1) (w.1.adicCompletion K ⊗[BaseField p] L)) :
    Subalgebra (BaseField p)
      (Matrix (Fin (r + 1)) (Fin (r + 1)) (w.1.adicCompletion K ⊗[BaseField p] L)) :=
  twistedCentralizerSubalgebra (factorMatrixFrobenius D w) z.val

/-- The trace form `(X, Y) ↦ Tr_{(K_w ⊗ L)/ℚ_p}(tr(X Y))` on `M_{r+1}(K_w ⊗ L)`. -/
def factorTensorTraceForm (w : FinitePlacesAbove K (rationalPrimePlace p)) :
    LinearMap.BilinForm (BaseField p)
      (Matrix (Fin (r + 1)) (Fin (r + 1)) (w.1.adicCompletion K ⊗[BaseField p] L)) :=
  LinearMap.mk₂ (BaseField p)
    (fun X Y => Algebra.trace (BaseField p) (w.1.adicCompletion K ⊗[BaseField p] L)
      (Matrix.trace (X * Y)))
    (fun X₁ X₂ Y => by rw [add_mul, Matrix.trace_add, map_add])
    (fun s X Y => by rw [smul_mul_assoc, Matrix.trace_smul, map_smul])
    (fun X Y₁ Y₂ => by rw [mul_add, Matrix.trace_add, map_add])
    (fun s X Y => by rw [mul_smul_comm, Matrix.trace_smul, map_smul])

/-- The trace form `(X, Y) ↦ [L : ℚ_p]⁻¹ Tr_{(K_w ⊗ L)/ℚ_p}(tr(X Y))` on the twisted commutant.
The factor `[L : ℚ_p]⁻¹` makes it the descent to `ℚ_p` of the `L`-valued form
`(Tr_{K_w/ℚ_p} ⊗ id_L)(tr(X Y))`, whose values on the twisted commutant are fixed by
Frobenius. -/
def factorTwistedCommutantTraceForm (w : FinitePlacesAbove K (rationalPrimePlace p))
    (z : GeneralLinear (r + 1) (w.1.adicCompletion K ⊗[BaseField p] L)) :
    LinearMap.BilinForm (BaseField p) (factorTwistedCommutant D w z) :=
  (((localDegree p θ nfun * j : ℕ) : BaseField p)⁻¹ • factorTensorTraceForm D w).compl₁₂
    (factorTwistedCommutant D w z).val.toLinearMap (factorTwistedCommutant D w z).val.toLinearMap

/-- The centralizer of `y` in `GL_{r+1}(K_w)` as the unit group of its commutant. -/
def factorCentralizerUnitsEquiv (w : FinitePlacesAbove K (rationalPrimePlace p))
    (y : GeneralLinear (r + 1) (splitPlaceField w).Carrier) :
    glCentralizer y ≃* (factorCommutant w y)ˣ :=
  (MulEquiv.subgroupCongr (glCentralizer_eq_centralizer y)).trans
    (Langlands.CentralSimple.elementCentralizerUnits (F := BaseField p) y).symm

/-- The entrywise Frobenius on `GL_{r+1}(K_w ⊗ L)` is the unit map of `factorMatrixFrobenius`. -/
theorem entrywiseAut_factorFrobeniusOver (w : FinitePlacesAbove K (rationalPrimePlace p)) :
    (entrywiseAut (factorFrobeniusOver D w) (r + 1)).toMonoidHom =
      Units.map (factorMatrixFrobenius D w).toAlgHom.toRingHom.toMonoidHom := by
  ext g k l
  rfl

/-- The Frobenius twisted centralizer of `z` in `GL_{r+1}(K_w ⊗ L)` as the unit group of its
twisted commutant. -/
def factorTwistedCentralizerUnitsEquiv (w : FinitePlacesAbove K (rationalPrimePlace p))
    (z : GeneralLinear (r + 1) (w.1.adicCompletion K ⊗[BaseField p] L)) :
    sigmaCentralizer (factorFrobeniusOver D w) (r + 1) z ≃* (factorTwistedCommutant D w z)ˣ :=
  (MulEquiv.subgroupCongr (by
    change twistedCentralizer (entrywiseAut (factorFrobeniusOver D w) (r + 1)).toMonoidHom z = _
    rw [entrywiseAut_factorFrobeniusOver])).trans
    (twistedCentralizerUnitsEquiv (factorMatrixFrobenius D w) z)

/-- The commutant has the `ℚ_p`-module topology. -/
theorem isModuleTopology_factorCommutant (w : FinitePlacesAbove K (rationalPrimePlace p))
    (y : GeneralLinear (r + 1) (splitPlaceField w).Carrier) :
    IsModuleTopology (BaseField p) (factorCommutant w y) := by
  have := isModuleTopology_splitPlaceField (K := K) (p := p) w
  have : IsModuleTopology (BaseField p)
      (Matrix (Fin (r + 1)) (Fin (r + 1)) (splitPlaceField w).Carrier) :=
    inferInstanceAs (IsModuleTopology (BaseField p)
      (Fin (r + 1) → Fin (r + 1) → (splitPlaceField w).Carrier))
  exact Langlands.HarmonicAnalysis.UnitConjugation.isModuleTopology_submodule
    (Subalgebra.toSubmodule (factorCommutant w y))

/-- The commutant is finite-dimensional over `ℚ_p`. -/
theorem finiteDimensional_factorCommutant (w : FinitePlacesAbove K (rationalPrimePlace p))
    (y : GeneralLinear (r + 1) (splitPlaceField w).Carrier) :
    FiniteDimensional (BaseField p) (factorCommutant w y) := by
  have : Module.Finite (BaseField p) (splitPlaceField w).Carrier :=
    inferInstanceAs (Module.Finite (BaseField p) (w.1.adicCompletion K))
  exact FiniteDimensional.finiteDimensional_submodule
    (Subalgebra.toSubmodule (factorCommutant w y))

/-- The twisted commutant has the `ℚ_p`-module topology. -/
theorem isModuleTopology_factorTwistedCommutant (w : FinitePlacesAbove K (rationalPrimePlace p))
    (z : GeneralLinear (r + 1) (w.1.adicCompletion K ⊗[BaseField p] L)) :
    IsModuleTopology (BaseField p) (factorTwistedCommutant D w z) := by
  have := isModuleTopology_factor D w
  have : IsModuleTopology (BaseField p)
      (Matrix (Fin (r + 1)) (Fin (r + 1)) (w.1.adicCompletion K ⊗[BaseField p] L)) :=
    inferInstanceAs (IsModuleTopology (BaseField p)
      (Fin (r + 1) → Fin (r + 1) → w.1.adicCompletion K ⊗[BaseField p] L))
  exact Langlands.HarmonicAnalysis.UnitConjugation.isModuleTopology_submodule
    (Subalgebra.toSubmodule (factorTwistedCommutant D w z))

/-- The twisted commutant is finite-dimensional over `ℚ_p`. -/
theorem finiteDimensional_factorTwistedCommutant
    (w : FinitePlacesAbove K (rationalPrimePlace p))
    (z : GeneralLinear (r + 1) (w.1.adicCompletion K ⊗[BaseField p] L)) :
    FiniteDimensional (BaseField p) (factorTwistedCommutant D w z) := by
  have := D.isCyclicAlgebra_extensionFrobeniusEquiv.1
  have : Module.Finite (BaseField p) (w.1.adicCompletion K ⊗[BaseField p] L) :=
    Module.Finite.tensorProduct _ _ _
  have : Module.Finite (BaseField p)
      (Matrix (Fin (r + 1)) (Fin (r + 1)) (w.1.adicCompletion K ⊗[BaseField p] L)) :=
    Module.Finite.matrix
  exact FiniteDimensional.finiteDimensional_submodule
    (Subalgebra.toSubmodule (factorTwistedCommutant D w z))

/-- The centralizer measures `my` on the centralizer of `y` and `mz` on the Frobenius twisted
centralizer of `z` are one multiple `l` of the unit Haar measures (`unitHaarOfAdditive`) of the
self-dual measures, for the character `ψ` of `ℚ_p`, of `factorCommutantTraceForm` and
`factorTwistedCommutantTraceForm`. The commutants and their unit groups carry their Borel
σ-algebras. -/
def FactorSelfDualMeasures (ψ : UnitaryAdditiveCharacter (BaseField p))
    (w : FinitePlacesAbove K (rationalPrimePlace p))
    (y : GeneralLinear (r + 1) (splitPlaceField w).Carrier)
    (z : GeneralLinear (r + 1) (w.1.adicCompletion K ⊗[BaseField p] L))
    (my : Measure (glCentralizer y))
    (mz : Measure (sigmaCentralizer (factorFrobeniusOver D w) (r + 1) z)) : Prop :=
  letI : MeasurableSpace (factorCommutant w y) := borel _
  letI : MeasurableSpace (factorCommutant w y)ˣ := borel _
  letI : MeasurableSpace (factorTwistedCommutant D w z) := borel _
  letI : MeasurableSpace (factorTwistedCommutant D w z)ˣ := borel _
  letI : IsTopologicalRing (factorCommutant w y) :=
    inferInstanceAs (IsTopologicalRing (factorCommutant w y).toSubring)
  letI : LocallyCompactSpace (factorCommutant w y) :=
    have := isModuleTopology_factorCommutant w y
    have := finiteDimensional_factorCommutant w y
    have := baseField_locallyCompactSpace p
    (locallyCompact_t2_of_isModuleTopology (BaseField p) (factorCommutant w y)).1
  letI : IsTopologicalRing (factorTwistedCommutant D w z) :=
    inferInstanceAs (IsTopologicalRing (factorTwistedCommutant D w z).toSubring)
  letI : LocallyCompactSpace (factorTwistedCommutant D w z) :=
    have := isModuleTopology_factorTwistedCommutant D w z
    have := finiteDimensional_factorTwistedCommutant D w z
    have := baseField_locallyCompactSpace p
    (locallyCompact_t2_of_isModuleTopology (BaseField p) (factorTwistedCommutant D w z)).1
  ∃ l : ENNReal,
    my.map (factorCentralizerUnitsEquiv w y) =
      l • unitHaarOfAdditive (factorCommutant w y)
        (pairingSelfDualMeasure ψ (factorCommutantTraceForm w y)) ∧
    mz.map (factorTwistedCentralizerUnitsEquiv D w z) =
      l • unitHaarOfAdditive (factorTwistedCommutant D w z)
        (pairingSelfDualMeasure ψ (factorTwistedCommutantTraceForm D w z))

variable (hsplit : IsSplitAbovePrime E K p)
variable (F : ∀ w : UpperPlace E K p,
  SplitFactorData D w.1 (placeLabelAlgHom D.geometric (Nat.succ_pos r) w.1))

/-- **The singular orbital identity on one upper factor, for self-dual measures.** At an upper
place `w`, for an unramified base change homomorphism `b` of spherical Hecke algebras, a
semisimple `y ∈ GL_{r+1}(K_w)` and `z ∈ GL_{r+1}(K_w ⊗ L)` whose cyclic norm is `y`: for the
normalized spherical Haar measure on `GL_{r+1}(K_w)`, the measure `upperFactorHaar` on
`GL_{r+1}(K_w ⊗ L)`, centralizer measures satisfying `FactorSelfDualMeasures` and compatible
quotient measures, the orbital integral at `y` of the base change of the product of the factor
test functions is `(-1)^{len(C_y) - len(C'_z)}` times the twisted orbital integral at `z` of
`upperFactorFunction`. Here `C_y` and `C'_z` are the commutant and the twisted commutant, with
their lengths as modules over themselves. -/
def UpperFactorSingularIdentityAt (w : UpperPlace E K p) : Prop :=
  ∀ (b : SphericalHeckeAlgebra
        (factorField D w.1 (placeLabelAlgHom D.geometric (Nat.succ_pos r) w.1)) r →ₐ[ℂ]
      SphericalHeckeAlgebra (splitPlaceField w.1) r),
    IsUnramifiedBaseChangeHom (splitPlaceField w.1)
      (factorField D w.1 (placeLabelAlgHom D.geometric (Nat.succ_pos r) w.1)) (F w).d r b →
    ∀ (y : GeneralLinear (r + 1) (splitPlaceField w.1).Carrier)
      (z : GeneralLinear (r + 1) (w.1.1.adicCompletion K ⊗[BaseField p] L)),
      Langlands.BaseChange.IsSemisimpleMatrix (y : Matrix (Fin (r + 1)) (Fin (r + 1))
        (splitPlaceField w.1).Carrier) →
      cyclicNorm (factorFrobeniusOver D w.1) (localDegree p θ nfun * j) z =
        baseChange (splitPlaceField w.1).Carrier _ (r + 1) y →
      ∀ (ψ : UnitaryAdditiveCharacter (BaseField p))
        (my : Measure (glCentralizer y)) [my.IsHaarMeasure] [my.IsMulRightInvariant]
        (mz : Measure (sigmaCentralizer (factorFrobeniusOver D w.1) (r + 1) z))
        [mz.IsHaarMeasure] [mz.IsMulRightInvariant]
        (ny : Measure (LeftQuotient (glCentralizer y)))
        (nz : Measure (LeftQuotient (sigmaCentralizer (factorFrobeniusOver D w.1) (r + 1) z))),
        IsCompatible (glCentralizer y) (sphericalHaar (splitPlaceField w.1) r) my ny →
        IsCompatible (sigmaCentralizer (factorFrobeniusOver D w.1) (r + 1) z)
          (upperFactorHaar D F w) mz nz →
        FactorSelfDualMeasures D ψ w.1 y z my mz →
        orbitalIntegral y ny ⇑(b (List.ofFn (factorTestFunction D hsplit F w)).prod) =
          (-1 : ℂ) ^ (((Module.length (factorCommutant w.1 y) (factorCommutant w.1 y)).toNat : ℤ) -
            (Module.length (factorTwistedCommutant D w.1 z)
              (factorTwistedCommutant D w.1 z)).toNat) *
            sigmaOrbitalIntegral (factorFrobeniusOver D w.1) (r + 1) z nz
              (upperFactorFunction D hsplit F w)

end FactorSingular

/-- **The factor singular identity at the split charts.** At every upper factor of every split
chart of positive rank `r + 1`, `UpperFactorSingularIdentityAt` holds. -/
def UpperFactorSingularIdentityStatement : Prop :=
  ∀ (E : Type u) (K : Type v) (A : Type w) [Field E] [NumberField E] [IsTotallyReal E]
    [Field K] [NumberField K] [IsTotallyComplex K] [Algebra E K]
    [Algebra.IsQuadraticExtension E K] [Ring A] [Algebra K A] [Algebra E A]
    [IsScalarTower E K A] [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
    [Module.Finite ℚ A] (σ : SecondKindInvolution E K A) (r p : ℕ) [Fact p.Prime]
    (c : UnramifiedChart σ (rationalPrimePlace p) (r + 1)) (θ : ℂ →+* PadicAlgCl p)
    (nfun : (K →+* ℂ) → ℕ) (j : ℕ) (D : TestDatum.{u, v, w, uU} c θ nfun j)
    (hsplit : IsSplitAbovePrime E K p)
    (F : ∀ w : UpperPlace E K p,
      SplitFactorData D w.1 (placeLabelAlgHom D.geometric (Nat.succ_pos r) w.1))
    (w : UpperPlace E K p), UpperFactorSingularIdentityAt D hsplit F w

end Langlands.Shimura.KottwitzLocal
