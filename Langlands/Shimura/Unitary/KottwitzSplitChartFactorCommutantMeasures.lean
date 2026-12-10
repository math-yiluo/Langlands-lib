import Langlands.Shimura.Unitary.KottwitzSplitChartFactorSingularStatement
import Langlands.Shimura.Unitary.KottwitzSplitChartFieldOrbitalDescent
import Langlands.BaseChange.CyclicProductTwistedCommutant
import Langlands.HarmonicAnalysis.UnitConjugation.ScaledReducedTraceMeasures
import Langlands.BaseChange.TwistedCharacter.CyclicFixedAlgebraTori

/-! # Self-dual measures on the commutants of one factor of a split chart

Let `C` be continuous cyclic coordinates on the factor `R = K_w ⊗[ℚ_p] L` of a split chart,
with field factor `L'` and coordinates `c : R ≅ L'^{m+1}`. For `z ∈ GL_{r+1}(R)` with coordinate
matrices `z_0, …, z_m` and ordered product `ẑ = z_0 ⋯ z_m`, the zeroth coordinate identifies the
twisted commutant `{X | z Φ(X) = X z}` with the fixed algebra `S[z]` of `X ↦ ẑ τ(X) ẑ⁻¹` in
`M_{r+1}(L')`, as algebras over `F = K_w` (`factorTwistedCommutantFieldEquiv`).

Through this identification the trace form `[L : ℚ_p]⁻¹ Tr_{R/ℚ_p}(tr(X Y))` of the twisted
commutant is `Tr_{F/ℚ_p}` of the `F`-form `[L' : F]⁻¹ Tr_{L'/F}(tr(X_0 Y_0))`. Hence, whenever
`S[z]` is identified with a product of central simple algebras `B_i` over fields `K_i` such that
`[L' : F]⁻¹ Tr_{L'/F} ∘ tr` becomes `∑ Tr_{K_i/F}(c_i · Trd)`, the unit Haar measure of the
self-dual measure of the twisted commutant becomes the product of the reduced-trace unit Haar
measures of the `B_i` (`factorTwistedCommutant_selfDual_eq_pi`). The analogous statement holds
for the commutant of `y ∈ GL_{r+1}(K_w)` (`factorCommutant_selfDual_eq_pi`). -/

noncomputable section

open NumberField IsDedekindDomain MeasureTheory Topology
open scoped TensorProduct Langlands.Global.AdelicFunctoriality.FiniteExtension

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u v w uU uK

namespace Langlands.Shimura.KottwitzLocal

open KottwitzUnramified KottwitzDual Langlands.Global Langlands.Global.AdelicFunctoriality
open Langlands.BaseChange Langlands.HarmonicAnalysis Langlands.Unramified
open Langlands.TraceFormula Langlands.HarmonicAnalysis.UnitConjugation Langlands.CentralSimple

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

/-- `ℚ_p` acts on the canonical copy of `K_w` through the completion map. -/
local instance splitPlaceFieldBaseAlgebraM (w : FinitePlacesAbove K (rationalPrimePlace p)) :
    Algebra (BaseField p) (splitPlaceField w).Carrier :=
  (FiniteExtension.completionMap (rationalPrimePlace p) w.1).toAlgebra

/-- `K_w` is finite-dimensional over `ℚ_p`. -/
local instance splitPlaceField_finiteDimensionalM (w : FinitePlacesAbove K (rationalPrimePlace p)) :
    FiniteDimensional (BaseField p) (splitPlaceField w).Carrier :=
  inferInstanceAs (Module.Finite (BaseField p) (w.1.adicCompletion K))

/-- `K_w` is separable over `ℚ_p`. -/
local instance splitPlaceField_isSeparableM (w : FinitePlacesAbove K (rationalPrimePlace p)) :
    Algebra.IsSeparable (BaseField p) (splitPlaceField w).Carrier := by
  have : CharZero (BaseField p) := Algebra.charZero_of_charZero ℚ _
  exact Algebra.IsAlgebraic.isSeparable_of_perfectField

/-- `K_w` carries the `ℚ_p`-module topology. -/
local instance splitPlaceField_isModuleTopologyM
    (w : FinitePlacesAbove K (rationalPrimePlace p)) :
    IsModuleTopology (BaseField p) (splitPlaceField w).Carrier :=
  isModuleTopology_splitPlaceField w

variable {D : TestDatum.{u, v, w, uU} c θ nfun j}
variable {q : FinitePlacesAbove K (rationalPrimePlace p)}
variable {e : q.1.adicCompletion K →ₐ[BaseField p] PadicAlgCl p}

local notation "F" => PadicField.Carrier (splitPlaceField q)
local notation "R" =>
  HeightOneSpectrum.adicCompletion K (Subtype.val q) ⊗[BaseField p] D.extension.field.Carrier
local notation "H" => GeneralLinear (r + 1) R

variable (D q) in
/-- The twisted commutant `{X | z Φ(X) = X z}` as a subalgebra over `F = K_w`. -/
abbrev factorTwistedCommutantOver (z : H) :
    Subalgebra F (Matrix (Fin (r + 1)) (Fin (r + 1)) R) :=
  twistedCentralizerSubalgebra (factorFrobeniusOver D q).mapMatrix z.val

/-- The twisted commutant is an algebra over `F = K_w`: it is the same set of matrices as
`factorTwistedCommutantOver`. -/
@[reducible] def factorTwistedCommutantAlgebra (z : H) :
    Algebra F (factorTwistedCommutant D q z) :=
  (factorTwistedCommutantOver D q z).algebra

attribute [local instance] factorTwistedCommutantAlgebra

variable (D q) in
/-- The `F`-bilinear trace form `(X, Y) ↦ Tr_{R/F}(tr(X Y))` on `M_{r+1}(R)`. -/
def factorTensorTraceFormOver :
    LinearMap.BilinForm F (Matrix (Fin (r + 1)) (Fin (r + 1)) R) :=
  LinearMap.mk₂ F (fun X Y => Algebra.trace F R (Matrix.trace (X * Y)))
    (fun X₁ X₂ Y => by rw [add_mul, Matrix.trace_add, map_add])
    (fun s X Y => by rw [smul_mul_assoc, Matrix.trace_smul, map_smul])
    (fun X Y₁ Y₂ => by rw [mul_add, Matrix.trace_add, map_add])
    (fun s X Y => by rw [mul_smul_comm, Matrix.trace_smul, map_smul])

/-- The inclusion of the twisted commutant into the matrices, as an `F`-linear map. -/
def factorTwistedCommutantValOver (z : H) :
    factorTwistedCommutant D q z →ₗ[F] Matrix (Fin (r + 1)) (Fin (r + 1)) R where
  toFun X := X.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The `F`-bilinear form `(X, Y) ↦ [L : ℚ_p]⁻¹ Tr_{R/F}(tr(X Y))` on the twisted commutant.
Its trace to `ℚ_p` is `factorTwistedCommutantTraceForm`
(`factorTwistedCommutantTraceForm_eq_trace`). -/
def factorTwistedCommutantTraceFormOver (z : H) :
    LinearMap.BilinForm F (factorTwistedCommutant D q z) :=
  ((((localDegree p θ nfun * j : ℕ) : F)⁻¹) • factorTensorTraceFormOver D q).compl₁₂
    (factorTwistedCommutantValOver z) (factorTwistedCommutantValOver z)

theorem factorTwistedCommutantTraceFormOver_apply (z : H)
    (X Y : factorTwistedCommutant D q z) :
    factorTwistedCommutantTraceFormOver z X Y =
      ((localDegree p θ nfun * j : ℕ) : F)⁻¹ *
        Algebra.trace F R (Matrix.trace ((X : Matrix (Fin (r + 1)) (Fin (r + 1)) R) *
          (Y : Matrix (Fin (r + 1)) (Fin (r + 1)) R))) :=
  rfl

/-- `factorTwistedCommutantTraceForm` is the trace from `F = K_w` to `ℚ_p` of the `F`-form
`factorTwistedCommutantTraceFormOver`, by transitivity of traces in `ℚ_p ⊆ K_w ⊆ R`. -/
theorem factorTwistedCommutantTraceForm_eq_trace (z : H) (X Y : factorTwistedCommutant D q z) :
    factorTwistedCommutantTraceForm D q z X Y =
      Algebra.trace (BaseField p) F (factorTwistedCommutantTraceFormOver z X Y) := by
  have : Module.Finite F R := factor_moduleFinite D q
  have : Module.Finite (BaseField p) F :=
    inferInstanceAs (Module.Finite (BaseField p) (q.1.adicCompletion K))
  have : IsScalarTower (BaseField p) F R := IsScalarTower.of_algebraMap_eq fun _ => rfl
  rw [factorTwistedCommutantTraceFormOver_apply,
    ← smul_eq_mul (((localDegree p θ nfun * j : ℕ) : F)⁻¹),
    map_inv_natCast_smul (Algebra.trace (BaseField p) F) F (BaseField p), smul_eq_mul,
    Algebra.trace_trace]
  rfl

local notation "MF" => Matrix (Fin (r + 1)) (Fin (r + 1)) F
local notation "O[" y "]" => adjointFixedAlgebra (twistedAdjointAlgEquiv (1 : F ≃ₐ[F] F) y)

/-- The commutant of `y` is an algebra over `F = K_w`: it is the same set of matrices as
`Subalgebra.centralizer F {y}`. -/
@[reducible] def factorCommutantAlgebra (y : GeneralLinear (r + 1) F) :
    Algebra F (factorCommutant q y) :=
  (Subalgebra.centralizer F {y.val}).algebra

attribute [local instance] factorCommutantAlgebra

/-- The commutant of `y` as the fixed algebra of the adjoint action of `y`, over `F`. -/
def factorCommutantFixedEquiv (y : GeneralLinear (r + 1) F) : factorCommutant q y ≃ₐ[F] O[y] where
  toFun X := ⟨X.1, by rw [ordinaryFixedAlgebra_eq_centralizer]; exact X.2⟩
  invFun Y := ⟨Y.1, by
    have h : Y.1 ∈ Subalgebra.centralizer F {y.val} := by
      rw [← ordinaryFixedAlgebra_eq_centralizer]
      exact Y.2
    exact h⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

theorem factorCommutantFixedEquiv_val (y : GeneralLinear (r + 1) F) (X : factorCommutant q y) :
    ((factorCommutantFixedEquiv y X : O[y]) : MF) = X :=
  rfl

/-- The inclusion of the commutant into the matrices, as an `F`-linear map. -/
def factorCommutantValOver (y : GeneralLinear (r + 1) F) : factorCommutant q y →ₗ[F] MF where
  toFun X := X.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The `F`-bilinear form `(X, Y) ↦ tr(X Y)` on the commutant of `y`. Its trace to `ℚ_p` is
`factorCommutantTraceForm` (`factorCommutantTraceForm_eq_trace`). -/
def factorCommutantTraceFormOver (y : GeneralLinear (r + 1) F) :
    LinearMap.BilinForm F (factorCommutant q y) :=
  (LinearMap.mk₂ F (fun X Y : MF => Matrix.trace (X * Y))
    (fun X₁ X₂ Y => by rw [add_mul, Matrix.trace_add])
    (fun s X Y => by rw [smul_mul_assoc, Matrix.trace_smul])
    (fun X Y₁ Y₂ => by rw [mul_add, Matrix.trace_add])
    (fun s X Y => by rw [mul_smul_comm, Matrix.trace_smul])).compl₁₂
    (factorCommutantValOver y) (factorCommutantValOver y)

theorem factorCommutantTraceFormOver_apply (y : GeneralLinear (r + 1) F)
    (X Y : factorCommutant q y) :
    factorCommutantTraceFormOver y X Y = Matrix.trace ((X : MF) * (Y : MF)) :=
  rfl

/-- `factorCommutantTraceForm` is the trace from `F = K_w` to `ℚ_p` of the `F`-form
`factorCommutantTraceFormOver`. -/
theorem factorCommutantTraceForm_eq_trace (y : GeneralLinear (r + 1) F)
    (X Y : factorCommutant q y) :
    factorCommutantTraceForm q y X Y =
      Algebra.trace (BaseField p) F (factorCommutantTraceFormOver y X Y) :=
  rfl

set_option maxHeartbeats 800000 in
/-- **Self-dual measures on the commutant in product coordinates.** Let `e_A` identify the
commutant `O[y]` of `y ∈ GL_{r+1}(F)` with a product of central simple algebras `A_i` over finite
separable extensions `K_i` of `F = K_w`, such that the matrix trace becomes
`∑ Tr_{K_i/F}(c_i · Trd(Y_i))`. Then the unit Haar measure of the self-dual measure of
`factorCommutantTraceForm` for `ψ`, carried through `O[y]` to `∏ A_iˣ`, is the product of the
reduced-trace unit Haar measures for the characters `t ↦ ψ(Tr_{K_i/ℚ_p}(c_i t))`. -/
theorem factorCommutant_selfDual_eq_pi (ψ : UnitaryAdditiveCharacter (BaseField p))
    (y : GeneralLinear (r + 1) F) [MeasurableSpace (factorCommutant q y)]
    [BorelSpace (factorCommutant q y)] [MeasurableSpace (factorCommutant q y)ˣ]
    [BorelSpace (factorCommutant q y)ˣ] [IsTopologicalRing (factorCommutant q y)]
    [LocallyCompactSpace (factorCommutant q y)]
    [MeasurableSpace (O[y])ˣ] [BorelSpace (O[y])ˣ]
    {ι : Type*} [Fintype ι] [DecidableEq ι] {Kf : ι → Type uK} [∀ i, Field (Kf i)]
    [∀ i, Algebra F (Kf i)] [∀ i, FiniteDimensional F (Kf i)] [∀ i, Algebra.IsSeparable F (Kf i)]
    [∀ i, TopologicalSpace (Kf i)] [∀ i, IsTopologicalRing (Kf i)]
    [∀ i, IsModuleTopology F (Kf i)]
    {Af : ι → Type uK} [∀ i, Ring (Af i)] [∀ i, Algebra (Kf i) (Af i)] [∀ i, Algebra F (Af i)]
    [∀ i, IsScalarTower F (Kf i) (Af i)] [∀ i, FiniteDimensional (Kf i) (Af i)]
    [∀ i, Algebra.IsCentral (Kf i) (Af i)] [∀ i, IsSimpleRing (Af i)]
    [∀ i, TopologicalSpace (Af i)] [∀ i, IsModuleTopology F (Af i)]
    [∀ i, IsTopologicalRing (Af i)] [∀ i, LocallyCompactSpace (Af i)] [∀ i, T2Space (Af i)]
    [∀ i, MeasurableSpace (Af i)] [∀ i, BorelSpace (Af i)] [∀ i, MeasurableSpace (Af i)ˣ]
    [∀ i, BorelSpace (Af i)ˣ] [MeasurableSpace (∀ i, Af i)ˣ] [BorelSpace (∀ i, Af i)ˣ]
    (eA : O[y] ≃ₐ[F] ∀ i, Af i) (cA : ∀ i, (Kf i)ˣ)
    (hA : ∀ Y : O[y], (Y : MF).trace =
      ∑ i, Algebra.trace F (Kf i) (cA i * reducedTraceLinear (Kf i) (Af i) (eA Y i))) :
    (((unitHaarOfAdditive (factorCommutant q y)
        (pairingSelfDualMeasure ψ (factorCommutantTraceForm q y))).map
        (Units.map (factorCommutantFixedEquiv y).toRingEquiv.toMonoidHom)).map
        (Units.map eA.toRingEquiv.toMonoidHom)).map MulEquiv.piUnits =
      Measure.pi fun i => reducedTraceUnitHaar (Kf i) (Af i)
        ((ψ.tracePullback : UnitaryAdditiveCharacter F).tracePullback.scale (cA i)) := by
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
  rw [pairingSelfDualMeasure_eq_tracePullback ψ (factorCommutantTraceForm q y)
    (factorCommutantTraceFormOver y) (factorCommutantTraceForm_eq_trace y)]
  refine map_map_unitHaarOfAdditive_selfDual_eq_pi_reducedTraceUnitHaar _ _ _ eA cA
    fun a b => ?_
  have h : factorCommutantTraceFormOver y a b =
      ((factorCommutantFixedEquiv y a * factorCommutantFixedEquiv y b : O[y]) : MF).trace :=
    rfl
  rw [h, hA]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [scaledReducedTraceForm_apply, map_mul eA, Pi.mul_apply]

namespace SplitChartCyclicFactor

variable (C : SplitChartCyclicFactor D q e)

local notation "L" => PadicField.Carrier (factorField D q e)
local notation "S[" z "]" => fieldFixedAlgebra C z

omit [Module.Finite ℚ A] in
/-- The coordinate matrices of `z` are the cyclic coordinates of its matrix. -/
theorem groupEquiv_val_eq (z : H) (i : Fin (C.tailLength + 1)) :
    ((C.groupEquiv z i : GeneralLinear (r + 1) L) : Matrix (Fin (r + 1)) (Fin (r + 1)) L) =
      cyclicMatrixCoordinate C.algebraEquiv i z.val := by
  ext a b
  exact cyclicProductGLCoordinates_apply_apply C.algebraEquiv C.continuous_toFun
    C.continuous_invFun z i a b

/-- The zeroth cyclic coordinate as an isomorphism of the twisted commutant onto `S[z]`, as
the general `twistedCommutantFirstCoordinateEquiv`. -/
abbrev twistedCommutantFieldEquiv (z : H) :
    factorTwistedCommutantOver D q z ≃ₐ[F] S[z] :=
  twistedCommutantFirstCoordinateEquiv C.algebraEquiv C.shift C.wrap (C.groupEquiv_val_eq z)

omit [Module.Finite ℚ A] in
theorem twistedCommutantFieldEquiv_apply (z : H)
    (X : factorTwistedCommutantOver D q z) :
    (C.twistedCommutantFieldEquiv z X).1 =
      cyclicMatrixCoordinate C.algebraEquiv 0 (X : Matrix (Fin (r + 1)) (Fin (r + 1)) R) :=
  twistedCommutantFirstCoordinateEquiv_apply C.algebraEquiv C.shift C.wrap
    (C.groupEquiv_val_eq z) X

/-- **The twisted commutant as the field fixed algebra.** The zeroth cyclic coordinate is an
isomorphism of `F`-algebras from the twisted commutant of `z` onto the fixed algebra `S[z]` of
the twisted adjoint action of the ordered product. -/
def factorTwistedCommutantFieldEquiv (z : H) : factorTwistedCommutant D q z ≃ₐ[F] S[z] where
  toFun X := C.twistedCommutantFieldEquiv z ⟨X.1, X.2⟩
  invFun Y := ⟨((C.twistedCommutantFieldEquiv z).symm Y).1,
    ((C.twistedCommutantFieldEquiv z).symm Y).2⟩
  left_inv X := Subtype.ext (congrArg Subtype.val
    ((C.twistedCommutantFieldEquiv z).symm_apply_apply ⟨X.1, X.2⟩))
  right_inv Y := (C.twistedCommutantFieldEquiv z).apply_symm_apply Y
  map_mul' X Y := by
    apply Subtype.ext
    change (C.twistedCommutantFieldEquiv z ⟨X.1 * Y.1, _⟩).1 =
      (C.twistedCommutantFieldEquiv z ⟨X.1, X.2⟩).1 * (C.twistedCommutantFieldEquiv z ⟨Y.1, Y.2⟩).1
    rw [twistedCommutantFieldEquiv_apply, twistedCommutantFieldEquiv_apply,
      twistedCommutantFieldEquiv_apply, map_mul]
  map_add' X Y := by
    apply Subtype.ext
    change (C.twistedCommutantFieldEquiv z ⟨X.1 + Y.1, _⟩).1 =
      (C.twistedCommutantFieldEquiv z ⟨X.1, X.2⟩).1 + (C.twistedCommutantFieldEquiv z ⟨Y.1, Y.2⟩).1
    rw [twistedCommutantFieldEquiv_apply, twistedCommutantFieldEquiv_apply,
      twistedCommutantFieldEquiv_apply, map_add]
  commutes' a := by
    apply Subtype.ext
    change (C.twistedCommutantFieldEquiv z
        ⟨algebraMap F (Matrix (Fin (r + 1)) (Fin (r + 1)) R) a, _⟩).1 =
      algebraMap F (Matrix (Fin (r + 1)) (Fin (r + 1)) L) a
    rw [twistedCommutantFieldEquiv_apply]
    exact AlgHom.commutes _ a

omit [Module.Finite ℚ A] in
theorem factorTwistedCommutantFieldEquiv_apply (z : H) (X : factorTwistedCommutant D q z) :
    (C.factorTwistedCommutantFieldEquiv z X).1 =
      cyclicMatrixCoordinate C.algebraEquiv 0
        (X : Matrix (Fin (r + 1)) (Fin (r + 1)) R) :=
  C.twistedCommutantFieldEquiv_apply z ⟨X.1, X.2⟩

/-- The identification of the twisted commutant with `S[z]` is compatible on units with the
identification `fieldCentralizerEquiv` of the twisted centralizers. -/
theorem fieldUnitEmbedding_factorTwistedCommutantFieldEquiv (z : H)
    (g : sigmaCentralizer (factorFrobeniusOver D q) (r + 1) z) :
    fieldUnitEmbedding C z (Units.map (C.factorTwistedCommutantFieldEquiv z).toRingEquiv.toMonoidHom
        (factorTwistedCentralizerUnitsEquiv D q z g)) =
      (C.fieldCentralizerEquiv z g).val := by
  ext a b
  change (C.factorTwistedCommutantFieldEquiv z
      (factorTwistedCentralizerUnitsEquiv D q z g : factorTwistedCommutant D q z)).1 a b =
    (C.groupEquiv g.val 0 : Matrix (Fin (r + 1)) (Fin (r + 1)) L) a b
  rw [factorTwistedCommutantFieldEquiv_apply]
  exact (cyclicProductGLCoordinates_apply_apply C.algebraEquiv C.continuous_toFun
    C.continuous_invFun g.val 0 a b).symm

set_option maxHeartbeats 800000 in
/-- **Self-dual measures on the twisted commutant in product coordinates.** Let `e_B` identify
the field fixed algebra `S[z]` with a product of central simple algebras `B_i` over finite
separable extensions `K_i` of `F = K_w`, such that `[L' : F]⁻¹ Tr_{L'/F}(tr Y)` becomes
`∑ Tr_{K_i/F}(c_i · Trd(Y_i))`. Then the unit Haar measure of the self-dual measure of
`factorTwistedCommutantTraceForm` for `ψ`, carried through `S[z]` to `∏ B_iˣ`, is the product of
the reduced-trace unit Haar measures for the characters `t ↦ ψ(Tr_{K_i/ℚ_p}(c_i t))`. -/
theorem factorTwistedCommutant_selfDual_eq_pi (ψ : UnitaryAdditiveCharacter (BaseField p))
    (z : H) [MeasurableSpace (factorTwistedCommutant D q z)]
    [BorelSpace (factorTwistedCommutant D q z)] [MeasurableSpace (factorTwistedCommutant D q z)ˣ]
    [BorelSpace (factorTwistedCommutant D q z)ˣ] [IsTopologicalRing (factorTwistedCommutant D q z)]
    [LocallyCompactSpace (factorTwistedCommutant D q z)]
    [MeasurableSpace (S[z])ˣ] [BorelSpace (S[z])ˣ]
    {ι : Type*} [Fintype ι] [DecidableEq ι] {Kf : ι → Type uK} [∀ i, Field (Kf i)]
    [∀ i, Algebra F (Kf i)] [∀ i, FiniteDimensional F (Kf i)] [∀ i, Algebra.IsSeparable F (Kf i)]
    [∀ i, TopologicalSpace (Kf i)] [∀ i, IsTopologicalRing (Kf i)]
    [∀ i, IsModuleTopology F (Kf i)]
    {Bf : ι → Type uK} [∀ i, Ring (Bf i)] [∀ i, Algebra (Kf i) (Bf i)] [∀ i, Algebra F (Bf i)]
    [∀ i, IsScalarTower F (Kf i) (Bf i)] [∀ i, FiniteDimensional (Kf i) (Bf i)]
    [∀ i, Algebra.IsCentral (Kf i) (Bf i)] [∀ i, IsSimpleRing (Bf i)]
    [∀ i, TopologicalSpace (Bf i)] [∀ i, IsModuleTopology F (Bf i)]
    [∀ i, IsTopologicalRing (Bf i)] [∀ i, LocallyCompactSpace (Bf i)] [∀ i, T2Space (Bf i)]
    [∀ i, MeasurableSpace (Bf i)] [∀ i, BorelSpace (Bf i)] [∀ i, MeasurableSpace (Bf i)ˣ]
    [∀ i, BorelSpace (Bf i)ˣ] [MeasurableSpace (∀ i, Bf i)ˣ] [BorelSpace (∀ i, Bf i)ˣ]
    (eB : S[z] ≃ₐ[F] ∀ i, Bf i) (cB : ∀ i, (Kf i)ˣ)
    (hB : ∀ Y : S[z], (Module.finrank F L : F)⁻¹ *
        Algebra.trace F L (Y : Matrix (Fin (r + 1)) (Fin (r + 1)) L).trace =
      ∑ i, Algebra.trace F (Kf i) (cB i * reducedTraceLinear (Kf i) (Bf i) (eB Y i))) :
    (((unitHaarOfAdditive (factorTwistedCommutant D q z)
        (pairingSelfDualMeasure ψ (factorTwistedCommutantTraceForm D q z))).map
        (Units.map (C.factorTwistedCommutantFieldEquiv z).toRingEquiv.toMonoidHom)).map
        (Units.map eB.toRingEquiv.toMonoidHom)).map MulEquiv.piUnits =
      Measure.pi fun i => reducedTraceUnitHaar (Kf i) (Bf i)
        ((ψ.tracePullback : UnitaryAdditiveCharacter F).tracePullback.scale (cB i)) := by
  have : IsModuleTopology F L := PadicField.padicTowerModuleTopology p _ _
  have : Module.Finite F L := C.isCyclicAlgebra.1
  have : Module.Finite F R := factor_moduleFinite D q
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
  rw [pairingSelfDualMeasure_eq_tracePullback ψ (factorTwistedCommutantTraceForm D q z)
    (factorTwistedCommutantTraceFormOver z) (factorTwistedCommutantTraceForm_eq_trace z)]
  refine map_map_unitHaarOfAdditive_selfDual_eq_pi_reducedTraceUnitHaar _ _ _ eB cB
    fun a b => ?_
  have hX : z.val * (factorFrobeniusOver D q).mapMatrix
      ((a : Matrix (Fin (r + 1)) (Fin (r + 1)) R) * (b : Matrix (Fin (r + 1)) (Fin (r + 1)) R)) =
      ((a : Matrix (Fin (r + 1)) (Fin (r + 1)) R) * (b : Matrix (Fin (r + 1)) (Fin (r + 1)) R)) * z.val := (a * b).2
  have htr := algebraTrace_trace_eq_of_twistedCommutant C.algebraEquiv C.shift
    (C.groupEquiv_val_eq z) hX
  have hρ : cyclicMatrixCoordinate C.algebraEquiv 0
      ((a : Matrix (Fin (r + 1)) (Fin (r + 1)) R) * (b : Matrix (Fin (r + 1)) (Fin (r + 1)) R)) =
      ((C.factorTwistedCommutantFieldEquiv z a * C.factorTwistedCommutantFieldEquiv z b : S[z]) :
        Matrix (Fin (r + 1)) (Fin (r + 1)) L) := by
    rw [Subalgebra.coe_mul, factorTwistedCommutantFieldEquiv_apply,
      factorTwistedCommutantFieldEquiv_apply, map_mul]
  have h0 : ((C.tailLength + 1 : ℕ) : F) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero _)
  have hcoef : ((localDegree p θ nfun * j : ℕ) : F)⁻¹ * ((C.tailLength + 1 : ℕ) : F) =
      (Module.finrank F L : F)⁻¹ := by
    rw [← C.degree_eq, C.isCyclicAlgebra.2.1, Nat.cast_mul, mul_inv, mul_comm, ← mul_assoc,
      mul_inv_cancel₀ h0, one_mul]
  rw [factorTwistedCommutantTraceFormOver_apply, htr, hρ, ← mul_assoc, hcoef, hB]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [scaledReducedTraceForm_apply, map_mul eB, Pi.mul_apply]

end SplitChartCyclicFactor

end Langlands.Shimura.KottwitzLocal
