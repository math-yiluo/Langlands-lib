import Langlands.Automorphic.DivisionMemberGammaFactor
import Langlands.Representation.GodementJacquet.GenericMatrixFunctionalEquationReductionProof
import Langlands.Representation.GodementJacquet.GenericMatrixFunctionalEquationProof
import Langlands.Representation.GodementJacquet.RegularMatrixHaarDensity
import Langlands.Representation.GodementJacquet.CoefficientTransport
import Langlands.Representation.CuspidalSupport.GroupTransport
import Langlands.Representation.CompactCoefficient.GroupTransport
import Langlands.Global.Factors.GLPoleRegionTransport
import Langlands.HarmonicAnalysis.PadicSelfDualMeasureExistsProof
import Langlands.Representation.RankinSelberg.RationalGammaComparison

/-! # Gamma factors of the irreducible admissible representations of a split simple algebra

Let `F` be a finite extension of `ℚ_p`, given with a local-field topology (`PadicField` with
`PadicField.TopologicalData`), and let `B` be a central simple `F`-algebra of dimension `n²`,
with its module topology over `F`, which is isomorphic to the matrix algebra `M_n(F)`. The
proposition `SplitSimpleAlgebraGammaExistsStatement` asserts that every irreducible admissible
representation `π` of `Bˣ` has, for every nontrivial unitary additive character `ψ` of `F`, a
nonzero rational function `gam` of `q^(-s)` which is a Godement–Jacquet gamma factor
(`IsSimpleGammaFactor`) for the coefficients of `π`, extended by `0` to `B`, and for some
additive Haar measure on `B`. It has the hypotheses and the conclusion of
`SimpleAlgebraGammaExistsStatement` (module `Langlands.Automorphic.SimpleAlgebraGammaExistsStatement`)
together with the hypothesis that there is an `F`-algebra isomorphism `B ≃ₐ[F] M_n(F)`; it is
the case `m = n`, `D = F` of Godement–Jacquet 1972, Theorem 3.3. The theorem
`splitSimpleAlgebraGammaExists` proves it.

The proof transports the problem along an isomorphism `e : B ≃ₐ[F] M_n(F)` to `GL_n(F)`, where
the Library contains the Godement–Jacquet theory in the matrix conventions of
`Langlands.GodementJacquet.NormalizedMatrixFunctionalEquationData`:

* `SplitGamma.hasNormalizedMatrixFunctionalEquationData_of_isAdmissible`: every irreducible
  admissible representation of `GL_n(F)`, `n ≥ 1`, carries normalized matrix functional-equation
  data. It embeds the representation into a normalized product induced from irreducible
  supercuspidal representations (`Classification.irreducible_supercuspidalProduct_embedding`)
  and combines `tateMatrixFunctionalEquation`, `supercuspidalMatrixFunctionalEquation`,
  `finiteProductMatrixFunctionalEquation` and
  `Padic.normalizedMatrixFunctionalEquationData_of_subquotient`, along the route of
  `genericMatrixFunctionalEquationReduction`.
* The additive measure on `B` is the image under `e⁻¹` of the product measure on `M_n(F)` built
  from a self-dual measure for `ψ`. The determinant of left multiplication by `x` on `B` is
  `det(e x)ⁿ` and its trace is `n · tr(e x)`, so the reduced norm and the reduced trace of the
  Library's definitions become the determinant and the trace of matrices. The zeta integrals on
  `B` are then a fixed positive multiple of the matrix zeta integrals on `GL_n(F)`
  (`Padic.exists_integral_regularMatrix_density`), and the Fourier transform on `B` is the matrix
  Fourier transform evaluated at the transpose.
* The gamma factor is `rationalGammaExpression (q⁻¹) c m P P^∨` built from the matrix data, and
  the functional equation follows from `NormalizedFunctionalEquation.rational_gamma_identity`
  and `RationalGammaComparison.gammaFunctionalEquation_of_rational_identity`. -/

noncomputable section

open MeasureTheory

set_option autoImplicit false

namespace Langlands.Automorphic.DivisionHeckeClass

open Langlands.HarmonicAnalysis Langlands.GodementJacquet

/-- **Gamma factors of a split central simple algebra over a `p`-adic field**
(Godement–Jacquet 1972, Theorem 3.3, for `M_n(F)`). Let `F` be a finite extension of `ℚ_p` with
a local-field topology `TF`, residue cardinality `q` and normalized absolute value `|·|`, let `B`
be a central simple `F`-algebra of dimension `n²` with its module topology over `F` and its Borel
σ-algebra, such that there is an `F`-algebra isomorphism from `B` to the algebra of `n × n`
matrices over `F`, and let `ψ` be a nontrivial unitary additive character of `F`. Let `π` be an
irreducible admissible representation of `Bˣ`. Then there are a nonzero rational function `gam`
of `q^(-s)` and an additive Haar measure on `B` for which `gam` is a gamma factor
(`IsSimpleGammaFactor`) for the set of functions on `B` that vanish off `Bˣ` and whose
restriction to `Bˣ` lies in the span of the coefficients of `π`
(`biSmoothMatrixCoefficients`). -/
def SplitSimpleAlgebraGammaExistsStatement : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (F : PadicField.{0} p) (TF : F.TopologicalData),
    letI : TopologicalSpace F.Carrier := TF.topology
    ∀ (n : ℕ) (B : Type) [Ring B] [Algebra F.Carrier B] [FiniteDimensional F.Carrier B],
      Algebra.IsCentral F.Carrier B → IsSimpleRing B → Module.finrank F.Carrier B = n ^ 2 →
      Nonempty (B ≃ₐ[F.Carrier] Matrix (Fin n) (Fin n) F.Carrier) →
      letI : TopologicalSpace B := moduleTopology F.Carrier B
      letI : MeasurableSpace B := borel B
      ∀ (ψ : UnitaryAdditiveCharacter F.Carrier)
        (V : Type) [AddCommGroup V] [Module ℂ V] (π : Representation ℂ Bˣ V),
        Langlands.IsAdmissible π → π.IsIrreducible →
        ∃ gam : RatFunc ℂ, gam ≠ 0 ∧ ∃ meas : Measure B, meas.IsAddHaarMeasure ∧
          IsSimpleGammaFactor TF.residueCardinality TF.normalizedAbs n ψ meas
            {f : B → ℂ | (fun u : Bˣ => f u) ∈ biSmoothMatrixCoefficients π ∧
              ∀ x : B, ¬ IsUnit x → f x = 0} gam

namespace SplitGamma

open Langlands
open scoped Matrix

section MatrixAlgebra

variable {K : Type*} [Field K] (n : ℕ)

/-- The determinant of right multiplication by `A` on `n × n` matrices is `det A ^ n`: it acts
on each row by `Aᵀ`. -/
private theorem det_mulRight_matrix (A : Matrix (Fin n) (Fin n) K) :
    LinearMap.det (LinearMap.mulRight K A) = A.det ^ n := by
  let L := Matrix.toLin' Aᵀ
  let e : (Fin n → Fin n → K) ≃ₗ[K] Matrix (Fin n) (Fin n) K := Matrix.ofLinearEquiv K
  have heq : LinearMap.mulRight K A =
      e.toLinearMap ∘ₗ LinearMap.pi (fun i : Fin n => L.comp (LinearMap.proj i)) ∘ₗ
        e.symm.toLinearMap := by
    ext1 B
    ext i j
    change (B * A) i j = (Aᵀ *ᵥ B i) j
    simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, mul_comm]
  rw [heq, LinearMap.det_conj, LinearMap.det_pi]
  simp [L]

/-- The determinant of left multiplication by `A` on `n × n` matrices is `det A ^ n`. -/
theorem det_mulLeft_matrix (A : Matrix (Fin n) (Fin n) K) :
    LinearMap.det (LinearMap.mulLeft K A) = A.det ^ n := by
  let e := Matrix.transposeLinearEquiv (Fin n) (Fin n) K K
  have heq : LinearMap.mulLeft K A =
      e.toLinearMap ∘ₗ LinearMap.mulRight K Aᵀ ∘ₗ e.symm.toLinearMap := by
    ext1 B
    change A * B = (Bᵀ * Aᵀ)ᵀ
    simp
  rw [heq, LinearMap.det_conj, det_mulRight_matrix, Matrix.det_transpose]

/-- The trace of left multiplication by `A` on `n × n` matrices is `n * trace A`. -/
theorem trace_mulLeft_matrix (A : Matrix (Fin n) (Fin n) K) :
    LinearMap.trace K (Matrix (Fin n) (Fin n) K) (LinearMap.mulLeft K A) =
      (n : K) * A.trace := by
  classical
  let b := Matrix.stdBasis K (Fin n) (Fin n)
  have hrepr : ∀ (M : Matrix (Fin n) (Fin n) K) (i j : Fin n), b.repr M (i, j) = M i j := by
    intro M i j
    simp [b, Matrix.stdBasis]
  rw [LinearMap.trace_eq_matrix_trace K b, Matrix.trace]
  simp only [Matrix.diag, LinearMap.toMatrix_apply, LinearMap.mulLeft_apply, hrepr,
    Fintype.sum_prod_type, b, Matrix.stdBasis_eq_single, Matrix.mul_single_apply_same, mul_one]
  rw [Finset.sum_comm]
  simp [Matrix.trace, Finset.mul_sum]

end MatrixAlgebra

section Transfer

variable {K : Type*} [Field K] {A B : Type*} [Ring A] [Ring B] [Algebra K A] [Algebra K B]

/-- An algebra isomorphism `e` preserves the determinant of left multiplication. -/
theorem det_mulLeft_algEquiv (e : A ≃ₐ[K] B) (x : A) :
    LinearMap.det (LinearMap.mulLeft K (e x)) = LinearMap.det (LinearMap.mulLeft K x) := by
  have he : (e.toLinearEquiv : A →ₗ[K] B) ∘ₗ LinearMap.mulLeft K x ∘ₗ
      (e.toLinearEquiv.symm : B →ₗ[K] A) = LinearMap.mulLeft K (e x) := by
    ext y
    simp [map_mul]
  rw [← he, LinearMap.det_conj]

/-- An algebra isomorphism `e` preserves the trace of left multiplication. -/
theorem trace_mulLeft_algEquiv (e : A ≃ₐ[K] B) (x : A) :
    LinearMap.trace K B (LinearMap.mulLeft K (e x)) =
      LinearMap.trace K A (LinearMap.mulLeft K x) := by
  have he : e.toLinearEquiv.conj (LinearMap.mulLeft K x) = LinearMap.mulLeft K (e x) := by
    ext y
    simp [LinearEquiv.conj_apply, map_mul]
  rw [← he, LinearMap.trace_conj']

end Transfer

section Pairing

variable {K : Type*} [Field K] {r : ℕ}

/-- The trace form `tr(Y X)` is the entrywise pairing of `X` with the transpose of `Y`. -/
theorem trace_mul_eq_rectangularPairing (X Y : Matrix (Fin r) (Fin r) K) :
    (Y * X).trace = rectangularPairing X Yᵀ := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, rectangularPairing,
    Matrix.transpose_apply]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_comm _ _

end Pairing

section Setup

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{0} p)

local instance splitTopology : TopologicalSpace F.Carrier := F.canonicalTopologicalData.topology
local instance splitValuation : ValuativeRel F.Carrier := F.canonicalTopologicalData.valuativeRel
local instance splitLocalField : IsNonarchimedeanLocalField F.Carrier :=
  F.canonicalTopologicalData.localField
local instance splitT2 : T2Space F.Carrier := F.canonicalTopologicalData.fieldT2
local instance splitSecondCountable : SecondCountableTopology F.Carrier :=
  F.canonicalTopologicalData.secondCountableTopology
local instance splitMeasurable : MeasurableSpace F.Carrier := borel _
local instance splitBorel : BorelSpace F.Carrier := ⟨rfl⟩
local instance splitGLMeasurable (n : ℕ) :
    MeasurableSpace (GeneralLinear (n + 1) F.Carrier) := borel _
local instance splitGLBorel (n : ℕ) : BorelSpace (GeneralLinear (n + 1) F.Carrier) := ⟨rfl⟩

local instance splitMatrixModuleTopology (n : ℕ) :
    IsModuleTopology F.Carrier (Matrix (Fin n) (Fin n) F.Carrier) :=
  inferInstanceAs (IsModuleTopology F.Carrier (Fin n → Fin n → F.Carrier))
local instance splitMatrixBorel (n : ℕ) :
    BorelSpace (Matrix (Fin n) (Fin n) F.Carrier) :=
  inferInstanceAs (BorelSpace (Fin n → Fin n → F.Carrier))

local instance splitCharZero : CharZero F.Carrier :=
  Algebra.charZero_of_charZero (Padic p) F.Carrier
local instance splitDisconnected : TotallyDisconnectedSpace F.Carrier := by
  let : NonarchimedeanRing F.Carrier := by
    convert! ValuativeRel.nonarchimedeanRing F.Carrier
    exact Valuation.toTopologicalSpace_eq _
  infer_instance

variable {B : Type} [Ring B] [Algebra F.Carrier B] [TopologicalSpace B]
  [IsModuleTopology F.Carrier B] [IsTopologicalAddGroup B] [MeasurableSpace B] [BorelSpace B]
  {n : ℕ}

/-- The homeomorphism underlying an `F`-algebra isomorphism `B ≃ M_n(F)`, for the module
topologies. -/
def splitHomeomorph (e : B ≃ₐ[F.Carrier] Matrix (Fin n) (Fin n) F.Carrier) :
    B ≃ₜ Matrix (Fin n) (Fin n) F.Carrier where
  toEquiv := e.toEquiv
  continuous_toFun := IsModuleTopology.continuous_of_linearMap e.toLinearMap
  continuous_invFun := IsModuleTopology.continuous_of_linearMap e.symm.toLinearMap

/-- The measurable equivalence underlying `splitHomeomorph`. -/
def splitMeasurableEquiv (e : B ≃ₐ[F.Carrier] Matrix (Fin n) (Fin n) F.Carrier) :
    B ≃ᵐ Matrix (Fin n) (Fin n) F.Carrier :=
  (splitHomeomorph F e).toMeasurableEquiv

/-- The isomorphism of topological groups `GL_n(F) ≃ Bˣ` induced by `e⁻¹`. -/
def splitUnitsEquiv (e : B ≃ₐ[F.Carrier] Matrix (Fin n) (Fin n) F.Carrier) :
    GeneralLinear n F.Carrier ≃ₜ* Bˣ where
  toMulEquiv := Units.mapEquiv e.symm.toMulEquiv
  continuous_toFun := Continuous.units_map _ (splitHomeomorph F e).symm.continuous
  continuous_invFun := Continuous.units_map _ (splitHomeomorph F e).continuous

variable {k : ℕ}

omit [TopologicalSpace B] [IsModuleTopology F.Carrier B] [IsTopologicalAddGroup B]
  [MeasurableSpace B] [BorelSpace B] in
/-- The determinant of left multiplication by `e⁻¹ X` on `B` is `det X ^ (k + 1)`. -/
theorem det_mulLeft_symm (e : B ≃ₐ[F.Carrier] Matrix (Fin (k + 1)) (Fin (k + 1)) F.Carrier)
    (X : Matrix (Fin (k + 1)) (Fin (k + 1)) F.Carrier) :
    LinearMap.det (LinearMap.mulLeft F.Carrier (e.symm X)) = X.det ^ (k + 1) := by
  rw [← det_mulLeft_algEquiv e (e.symm X), e.apply_symm_apply, det_mulLeft_matrix]

omit [TopologicalSpace B] [IsModuleTopology F.Carrier B] [IsTopologicalAddGroup B]
  [MeasurableSpace B] [BorelSpace B] in
/-- For a matrix `X` with nonzero determinant, the power `|ν(e⁻¹ X)|^w` of the reduced norm
(`reducedNormPower`) is `|det X|^w`. -/
theorem reducedNormPower_symm
    (e : B ≃ₐ[F.Carrier] Matrix (Fin (k + 1)) (Fin (k + 1)) F.Carrier)
    (X : Matrix (Fin (k + 1)) (Fin (k + 1)) F.Carrier) (hX : X.det ≠ 0) (w : ℂ) :
    reducedNormPower F.canonicalTopologicalData.normalizedAbs (k + 1) (e.symm X) w =
      ((F.canonicalTopologicalData.normalizedAbs X.det : ℝ) : ℂ) ^ w := by
  have hpos : 0 < F.canonicalTopologicalData.normalizedAbs X.det :=
    F.canonicalTopologicalData.normalizedAbs_pos hX
  set a := F.canonicalTopologicalData.normalizedAbs X.det with ha
  have hpow : F.canonicalTopologicalData.normalizedAbs (X.det ^ (k + 1)) = a ^ (k + 1) :=
    map_pow (RankinSelberg.normalizedAbsoluteValue F.canonicalTopologicalData) X.det (k + 1)
  unfold reducedNormPower
  rw [det_mulLeft_symm, hpow, Complex.ofReal_pow, ← Complex.cpow_natCast, ← Complex.cpow_mul]
  · congr 1
    have hk : ((k + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
    field_simp
  · rw [← Complex.ofReal_log hpos.le, ← Complex.ofReal_natCast, ← Complex.ofReal_mul,
      Complex.ofReal_im]
    linarith [Real.pi_pos]
  · rw [← Complex.ofReal_log hpos.le, ← Complex.ofReal_natCast, ← Complex.ofReal_mul,
      Complex.ofReal_im]
    exact Real.pi_pos.le

omit [TopologicalSpace B] [IsModuleTopology F.Carrier B] [IsTopologicalAddGroup B]
  [MeasurableSpace B] [BorelSpace B] in
/-- The reduced trace `reducedTraceOf (k + 1) (e⁻¹ X)` is the trace of `X`. -/
theorem reducedTraceOf_symm
    (e : B ≃ₐ[F.Carrier] Matrix (Fin (k + 1)) (Fin (k + 1)) F.Carrier)
    (X : Matrix (Fin (k + 1)) (Fin (k + 1)) F.Carrier) :
    reducedTraceOf (F := F.Carrier) (k + 1) (e.symm X) = X.trace := by
  unfold reducedTraceOf
  rw [← trace_mulLeft_algEquiv e (e.symm X), e.apply_symm_apply, trace_mulLeft_matrix]
  have hk : ((k + 1 : ℕ) : F.Carrier) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
  field_simp

omit [TopologicalSpace B] [IsModuleTopology F.Carrier B] [IsTopologicalAddGroup B]
  [MeasurableSpace B] [BorelSpace B] in
/-- `e⁻¹ X` is a unit of `B` exactly when `X` is invertible. -/
theorem isUnit_symm_iff (e : B ≃ₐ[F.Carrier] Matrix (Fin (k + 1)) (Fin (k + 1)) F.Carrier)
    (X : Matrix (Fin (k + 1)) (Fin (k + 1)) F.Carrier) : IsUnit (e.symm X) ↔ IsUnit X :=
  isUnit_map_iff e.symm X

open RankinSelberg
open scoped NNReal

variable (ν : AdditiveHaarMeasure F.Carrier)
  (e : B ≃ₐ[F.Carrier] Matrix (Fin (k + 1)) (Fin (k + 1)) F.Carrier)

/-- The constant `c` relates the product measure `rectangularMeasure ν (k + 1) (k + 1)` on
`M_{k+1}(F)` to the Haar measure `generalLinearHaar` of `GL_{k+1}(F)`: for functions vanishing
off the invertible matrices, `∫ f dX = c ∫ f(g) |det g|^(k+1) dg`
(`Padic.exists_integral_regularMatrix_density`). -/
def IsDensityConstant (k : ℕ) (c : ℝ≥0) : Prop :=
  ∀ (f : Matrix (Fin (k + 1)) (Fin (k + 1)) F.Carrier → ℂ),
    (∀ X, ¬ IsUnit X → f X = 0) →
    (c : ℂ) * (∫ g : GeneralLinear (k + 1) F.Carrier,
      f g.val * determinantWeight (normalizedAbsoluteValue F.canonicalTopologicalData)
        g ((k + 1 : ℕ) : ℂ) ∂generalLinearHaar F.Carrier k) =
      ∫ X, f X ∂rectangularMeasure ν (k + 1) (k + 1)

/-- The additive measure on `B`: the image under `e⁻¹` of the product measure
`rectangularMeasure ν (k + 1) (k + 1)` on `M_{k+1}(F)`. -/
def splitMeasure : Measure B :=
  Measure.map (splitMeasurableEquiv F e).symm (rectangularMeasure ν (k + 1) (k + 1))

/-- Integration against `splitMeasure` is integration of the composite with `e⁻¹` against the
product measure on matrices. -/
theorem integral_splitMeasure (g : B → ℂ) :
    ∫ x, g x ∂splitMeasure F ν e =
      ∫ X, g (e.symm X) ∂rectangularMeasure ν (k + 1) (k + 1) :=
  integral_map_equiv _ g

/-- `splitMeasure` is an additive Haar measure on `B`. -/
theorem splitMeasure_isAddHaarMeasure : (splitMeasure F ν e).IsAddHaarMeasure :=
  AddEquiv.isAddHaarMeasure_map (rectangularMeasure ν (k + 1) (k + 1))
    (e.symm.toAddEquiv) (splitHomeomorph F e).symm.continuous (splitHomeomorph F e).continuous

/-- For `h` vanishing off the invertible matrices,
`∫ h(X) |det X|^(w - (k+1)) dX = c ∫ h(g) |det g|^w dg`. -/
theorem density_cpow {c : ℝ≥0} (hc : IsDensityConstant F ν k c)
    (h : Matrix (Fin (k + 1)) (Fin (k + 1)) F.Carrier → ℂ) (h0 : ∀ X, ¬ IsUnit X → h X = 0)
    (w : ℂ) :
    ∫ X, h X * ((F.canonicalTopologicalData.normalizedAbs X.det : ℝ) : ℂ) ^
        (w - ((k + 1 : ℕ) : ℂ)) ∂rectangularMeasure ν (k + 1) (k + 1) =
      (c : ℂ) * ∫ g : GeneralLinear (k + 1) F.Carrier,
        h g.val * determinantWeight (normalizedAbsoluteValue F.canonicalTopologicalData) g w
          ∂generalLinearHaar F.Carrier k := by
  rw [← hc _ (fun X hX => by simp [h0 X hX])]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun g => ?_)
  have hdet : g.val.det ≠ 0 := (Matrix.isUnit_iff_isUnit_det _).mp g.isUnit |>.ne_zero
  have ha : ((F.canonicalTopologicalData.normalizedAbs g.val.det : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (F.canonicalTopologicalData.normalizedAbs_pos hdet).ne'
  change h g.val * ((F.canonicalTopologicalData.normalizedAbs g.val.det : ℝ) : ℂ) ^
      (w - ((k + 1 : ℕ) : ℂ)) * ((F.canonicalTopologicalData.normalizedAbs g.val.det : ℝ) : ℂ) ^
      ((k + 1 : ℕ) : ℂ) = h g.val * ((F.canonicalTopologicalData.normalizedAbs g.val.det : ℝ) : ℂ) ^ w
  rw [mul_assoc, ← Complex.cpow_add _ _ ha, sub_add_cancel]

/-- The Godement–Jacquet shift `((k + 1) - 1) / 2` is the matrix shift `jpssShift k = k / 2`. -/
theorem simpleZetaShift_eq_jpssShift : simpleZetaShift (k + 1) = jpssShift k := by
  simp only [simpleZetaShift, jpssShift]
  push_cast
  ring

/-- The zeta integral on `B` for `splitMeasure` is `c` times the zeta integral on
`GL_{k+1}(F)` of the functions composed with `e⁻¹`. -/
theorem simpleZetaIntegral_split {c : ℝ≥0} (hc : IsDensityConstant F ν k c) (Φ f : B → ℂ)
    (hf : ∀ x, ¬ IsUnit x → f x = 0) (w : ℂ) :
    simpleZetaIntegral F.canonicalTopologicalData.normalizedAbs (k + 1) (splitMeasure F ν e)
        Φ f w =
      (c : ℂ) * ∫ g : GeneralLinear (k + 1) F.Carrier,
        Φ (e.symm g.val) * f (e.symm g.val) *
          determinantWeight (normalizedAbsoluteValue F.canonicalTopologicalData) g w
          ∂generalLinearHaar F.Carrier k := by
  unfold simpleZetaIntegral simpleZetaIntegrand
  rw [integral_splitMeasure]
  have hpt : ∀ X : Matrix (Fin (k + 1)) (Fin (k + 1)) F.Carrier,
      Φ (e.symm X) * f (e.symm X) *
          reducedNormPower F.canonicalTopologicalData.normalizedAbs (k + 1) (e.symm X)
            (w - ((k + 1 : ℕ) : ℂ)) =
        Φ (e.symm X) * f (e.symm X) *
          ((F.canonicalTopologicalData.normalizedAbs X.det : ℝ) : ℂ) ^
            (w - ((k + 1 : ℕ) : ℂ)) := by
    intro X
    by_cases hX : X.det = 0
    · have hnu : ¬ IsUnit (e.symm X) := by
        rw [isUnit_symm_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
        exact fun h => h hX
      simp [hf _ hnu]
    · rw [reducedNormPower_symm F e X hX]
  simp_rw [hpt]
  exact density_cpow F ν hc (fun X => Φ (e.symm X) * f (e.symm X))
    (fun X hX => by
      have hnu : ¬ IsUnit (e.symm X) := by rwa [isUnit_symm_iff]
      simp [hf _ hnu]) w

/-- The Fourier transform on `B` for `splitMeasure` is the matrix Fourier transform
`rectangularFourierIntegral` of `Φ ∘ e⁻¹`, evaluated at the transpose of `e x`. -/
theorem simpleFourier_split (ψ : UnitaryAdditiveCharacter F.Carrier) (Φ : B → ℂ) (x : B) :
    simpleFourier ψ (k + 1) (splitMeasure F ν e) Φ x =
      rectangularFourierIntegral ψ ν (fun X => Φ (e.symm X)) (e x)ᵀ := by
  unfold simpleFourier rectangularFourierIntegral
  rw [integral_splitMeasure]
  congr 1
  funext X
  have hx : x * e.symm X = e.symm (e x * X) := by
    rw [map_mul, AlgEquiv.symm_apply_apply]
  rw [hx, reducedTraceOf_symm, trace_mul_eq_rectangularPairing]

omit [TopologicalSpace B] [IsModuleTopology F.Carrier B] [IsTopologicalAddGroup B]
  [MeasurableSpace B] [BorelSpace B] in
/-- The inverse in `B` of `e⁻¹ (gᵀ)` is `e⁻¹ ((g⁻¹)ᵀ)`. -/
theorem ringInverse_symm_transpose (g : GeneralLinear (k + 1) F.Carrier) :
    Ring.inverse (e.symm g.valᵀ) = e.symm g.invᵀ := by
  let u : Bˣ :=
    { val := e.symm g.valᵀ
      inv := e.symm g.invᵀ
      val_inv := by
        rw [← map_mul, ← Matrix.transpose_mul, g.inv_val, Matrix.transpose_one, map_one]
      inv_val := by
        rw [← map_mul, ← Matrix.transpose_mul, g.val_inv, Matrix.transpose_one, map_one] }
  exact Ring.inverse_unit u

/-- The dual zeta integral on `B`: for `G` on matrices, the zeta integral of `x ↦ G((e x)ᵀ)`
against `x ↦ f(x⁻¹)` is `c` times the matrix zeta integral of `G` against
`g ↦ f(e⁻¹ ((g⁻¹)ᵀ))`. The proof substitutes `X ↦ Xᵀ`, which preserves the product measure. -/
theorem dualZetaIntegral_split {c : ℝ≥0} (hc : IsDensityConstant F ν k c)
    (G : Matrix (Fin (k + 1)) (Fin (k + 1)) F.Carrier → ℂ) (f : B → ℂ)
    (hf : ∀ x, ¬ IsUnit x → f x = 0) (w : ℂ) :
    simpleZetaIntegral F.canonicalTopologicalData.normalizedAbs (k + 1) (splitMeasure F ν e)
        (fun x => G (e x)ᵀ) (fun x => f (Ring.inverse x)) w =
      (c : ℂ) * ∫ g : GeneralLinear (k + 1) F.Carrier,
        G g.val * f (e.symm g.invᵀ) *
          determinantWeight (normalizedAbsoluteValue F.canonicalTopologicalData) g w
          ∂generalLinearHaar F.Carrier k := by
  have : Nontrivial B := e.toEquiv.nontrivial
  have hf0 : f 0 = 0 := hf 0 not_isUnit_zero
  unfold simpleZetaIntegral simpleZetaIntegrand
  rw [integral_splitMeasure]
  simp_rw [AlgEquiv.apply_symm_apply]
  have hpt : ∀ X : Matrix (Fin (k + 1)) (Fin (k + 1)) F.Carrier,
      G Xᵀ * f (Ring.inverse (e.symm X)) *
          reducedNormPower F.canonicalTopologicalData.normalizedAbs (k + 1) (e.symm X)
            (w - ((k + 1 : ℕ) : ℂ)) =
        G Xᵀ * f (Ring.inverse (e.symm X)) *
          ((F.canonicalTopologicalData.normalizedAbs X.det : ℝ) : ℂ) ^
            (w - ((k + 1 : ℕ) : ℂ)) := by
    intro X
    by_cases hX : X.det = 0
    · have hnu : ¬ IsUnit (e.symm X) := by
        rw [isUnit_symm_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
        exact fun h => h hX
      simp [Ring.inverse_non_unit _ hnu, hf0]
    · rw [reducedNormPower_symm F e X hX]
  simp_rw [hpt]
  rw [← (GodementJacquet.measurePreserving_transpose_rectangularMeasure ν (k + 1)
    (k + 1)).integral_comp']
  change ∫ Z, G Zᵀᵀ * f (Ring.inverse (e.symm Zᵀ)) *
      ((F.canonicalTopologicalData.normalizedAbs Zᵀ.det : ℝ) : ℂ) ^ (w - ((k + 1 : ℕ) : ℂ))
      ∂rectangularMeasure ν (k + 1) (k + 1) = _
  simp_rw [Matrix.transpose_transpose, Matrix.det_transpose]
  rw [density_cpow F ν hc (fun Z => G Z * f (Ring.inverse (e.symm Zᵀ)))
    (fun Z hZ => by
      have hnu : ¬ IsUnit (e.symm Zᵀ) := by
        rwa [isUnit_symm_iff, Matrix.isUnit_transpose]
      simp [Ring.inverse_non_unit _ hnu, hf0]) w]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun g => ?_)
  simp only
  rw [ringInverse_symm_transpose]

section GLData

open GeneralLinear

/-- Restriction of the central character of an irreducible admissible representation of
`GL_r(F)` to the scalar matrices. -/
private theorem exists_scalarQuasicharacter {r : ℕ}
    {V : Type} [AddCommGroup V] [Module ℂ V]
    (σ : Representation ℂ (Langlands.GeneralLinear r F.Carrier) V)
    (ha : IsAdmissible σ) (hi : σ.IsIrreducible) :
    ∃ ω : Quasicharacter F.Carrier,
      Classification.HasGLCentralCharacter F.Carrier r σ ω.toMonoidHom := by
  let := F.canonicalTopologicalData.generalLinearTopologicalGroup r
  obtain ⟨χ, ⟨hlc, hact⟩, _⟩ := admissibleSchur_centralCharacter σ ha hi
  let ω : Quasicharacter F.Carrier :=
    ⟨χ.comp GeneralLinear.scalarToCenter,
      hlc.continuous.comp (GeneralLinear.scalarContinuous.continuous.subtype_mk _)⟩
  exact ⟨ω, fun a v => hact (GeneralLinear.scalarToCenter a) v⟩

/-- Normalized matrix functional-equation data for irreducible supercuspidal representations
of `GL_r(F)`, `r ≥ 1`: `tateMatrixFunctionalEquation` for `r = 1` and
`supercuspidalMatrixFunctionalEquation` for `r ≥ 2`. -/
private theorem hasData_supercuspidal
    (ψ : UnitaryAdditiveCharacter F.Carrier) (ν : AdditiveHaarMeasure F.Carrier)
    (hsd : IsSelfDual ψ ν)
    {r : ℕ} (hr : 0 < r)
    {V : Type} [AddCommGroup V] [Module ℂ V]
    (σ : Representation ℂ (Langlands.GeneralLinear r F.Carrier) V)
    (hσ : IsSupercuspidal σ) (hi : σ.IsIrreducible) :
    Padic.HasNormalizedMatrixFunctionalEquationData F ψ ν σ := by
  cases r with
  | zero => omega
  | succ s =>
    cases s with
    | zero => exact tateMatrixFunctionalEquation.{0, 0} p F ψ ν hsd V σ hσ.1 hi
    | succ t =>
      obtain ⟨c, a, h⟩ := supercuspidalMatrixFunctionalEquation.{0, 0} p F ψ ν hsd t V σ hσ hi
      exact ⟨1, 1, c, a, h⟩

/-- Normalized matrix functional-equation data pass from a smooth representation to a
subrepresentation, through an injective intertwining map
(`Padic.normalizedMatrixFunctionalEquationData_of_subquotient`). -/
private theorem hasData_of_injective {n : ℕ}
    {V : Type} [AddCommGroup V] [Module ℂ V] [Nontrivial V]
    {W : Type} [AddCommGroup W] [Module ℂ W]
    {σ : Representation ℂ (Langlands.GeneralLinear (n + 1) F.Carrier) V}
    {τ : Representation ℂ (Langlands.GeneralLinear (n + 1) F.Carrier) W}
    (ψ : UnitaryAdditiveCharacter F.Carrier) (ν : AdditiveHaarMeasure F.Carrier)
    (hsd : IsSelfDual ψ ν)
    (j : σ.IntertwiningMap τ) (hj : Function.Injective j) (hτ : IsSmooth τ)
    (hdata : Padic.HasNormalizedMatrixFunctionalEquationData F ψ ν τ) :
    Padic.HasNormalizedMatrixFunctionalEquationData F ψ ν σ := by
  let jR : σ.IntertwiningMap j.range.toRepresentation :=
    { toLinearMap := j.toLinearMap.rangeRestrict
      isIntertwining' g := by
        apply LinearMap.ext
        intro v
        apply Subtype.ext
        exact congrArg (fun f : V →ₗ[ℂ] W => f v) (j.isIntertwining' g) }
  have hbij : Function.Bijective jR := by
    constructor
    · intro v w h
      exact hj (congrArg Subtype.val h)
    · rintro ⟨w, v, rfl⟩
      exact ⟨v, rfl⟩
  let e := jR.ofBijective hbij
  obtain ⟨P, PDual, c, a, h⟩ := hdata
  exact Padic.normalizedMatrixFunctionalEquationData_of_subquotient F ψ ν hsd hτ
    j.range e.symm.toIntertwiningMap e.symm.surjective h

/-- **Godement–Jacquet data for `GL_{n+1}(F)`.** For a self-dual pair `(ψ, ν)`, every
irreducible admissible representation `σ` of `GL_{n+1}(F)` carries normalized matrix
functional-equation data (`Padic.HasNormalizedMatrixFunctionalEquationData`). The
representation embeds into a normalized product induced from irreducible supercuspidal
representations (`Classification.irreducible_supercuspidalProduct_embedding`); the blocks have
data by `tateMatrixFunctionalEquation` and `supercuspidalMatrixFunctionalEquation`, the product
by `finiteProductMatrixFunctionalEquation`, and `σ` by
`Padic.normalizedMatrixFunctionalEquationData_of_subquotient`. -/
theorem hasNormalizedMatrixFunctionalEquationData_of_isAdmissible
    (ψ : UnitaryAdditiveCharacter F.Carrier) (ν : AdditiveHaarMeasure F.Carrier)
    (hsd : IsSelfDual ψ ν) (n : ℕ)
    {V : Type} [AddCommGroup V] [Module ℂ V]
    (σ : Representation ℂ (Langlands.GeneralLinear (n + 1) F.Carrier) V)
    (ha : IsAdmissible σ) (hi : σ.IsIrreducible) :
    Padic.HasNormalizedMatrixFunctionalEquationData F ψ ν σ := by
  classical
  let := hi
  let : Nontrivial V := IsSimpleModule.nontrivial
    (MonoidAlgebra ℂ (Langlands.GeneralLinear (n + 1) F.Carrier)) σ.asModule
  let A : SmoothRep.{0,0,0} ℂ (Langlands.GeneralLinear (n + 1) F.Carrier) :=
    SmoothRep.of σ ha.1
  obtain ⟨B, C, j, hj⟩ :=
    Classification.irreducible_supercuspidalProduct_embedding.{0,0,0}
      F F.canonicalTopologicalData (n + 1) (Nat.succ_pos n) A hi
  choose ω hω using fun i =>
    exists_scalarQuasicharacter F (C i).obj.representation
      (C i).property.2.1 (C i).property.1
  have hC : ∀ i, Padic.HasNormalizedMatrixFunctionalEquationData F ψ ν
      (C i).obj.representation := fun i =>
    hasData_supercuspidal F ψ ν hsd
      (B.positive i) (C i).obj.representation (C i).property.2 (C i).property.1
  have hprod := finiteProductMatrixFunctionalEquation p F (n + 1)
    (Nat.succ_pos n) B (fun i => (C i).obj) (fun i => (C i).property.2.1)
    ψ ν hsd ω hω hC
  have hsmooth : IsSmooth
      (F.canonicalNormalizedProductInduced B (fun i => (C i).obj.representation)) :=
    ((F.canonicalTopologicalData.normalizedProductInductionFunctor B).obj
      (fun i => (C i).obj)).isSmooth
  exact hasData_of_injective F ψ ν hsd j hj hsmooth hprod

end GLData

section Main

open RankinSelberg

/-- `SplitSimpleAlgebraGammaExistsStatement` holds; `splitSimpleAlgebraGammaExists` is the same
theorem in the namespace of the proposition. -/
theorem gammaExists : SplitSimpleAlgebraGammaExistsStatement := by
  intro p _ F TF
  obtain rfl := PadicField.TopologicalData.eq_canonicalTopologicalData TF
  intro n B _ _ _ _ _ _ hiso ψ V _ _ π ha hi
  obtain ⟨e₀⟩ := hiso
  let : TopologicalSpace B := moduleTopology F.Carrier B
  let : MeasurableSpace B := borel B
  have : IsModuleTopology F.Carrier B := ⟨rfl⟩
  have : BorelSpace B := ⟨rfl⟩
  have : IsTopologicalAddGroup B := IsModuleTopology.isTopologicalAddGroup F.Carrier B
  cases n with
  | zero =>
    exfalso
    have : Subsingleton B := e₀.toEquiv.subsingleton
    exact not_subsingleton B this
  | succ k =>
  obtain ⟨_, hsdex⟩ := HarmonicAnalysis.padicSelfDualMeasureExists F F.canonicalTopologicalData
  obtain ⟨ν, hsd⟩ := hsdex ψ
  let φ := splitUnitsEquiv F e₀
  let σ := π.comp φ.toMonoidHom
  have ha' : IsAdmissible σ := isAdmissible_comp_continuousMulEquiv π φ ha
  have hi' : Representation.IsIrreducible σ :=
    (isIrreducible_comp_continuousMulEquiv_iff π φ).mpr hi
  obtain ⟨P, PDual, c₀, m, hdata⟩ :=
    hasNormalizedMatrixFunctionalEquationData_of_isAdmissible F ψ ν hsd k σ ha' hi'
  obtain ⟨c, hcpos, hc⟩ := Padic.exists_integral_regularMatrix_density F k ν
  have hq : 1 < F.canonicalTopologicalData.residueCardinality :=
    F.canonicalTopologicalData.residueCardinality_gt_one
  have hq0 : (F.canonicalTopologicalData.residueCardinality : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (by omega)
  let δ : ℂˣ := Units.mk0 _ (inv_ne_zero hq0)
  have hδ : (δ : ℂ) = (F.canonicalTopologicalData.residueCardinality : ℂ)⁻¹ := rfl
  have hP : P ≠ 0 := hdata.1.2.2.polynomial_ne_zero
  have hPD : PDual ≠ 0 := hdata.2.1.2.2.polynomial_ne_zero
  refine ⟨rationalGammaExpression δ c₀ m P PDual, ?_, splitMeasure F ν e₀,
    splitMeasure_isAddHaarMeasure F ν e₀, ?_⟩
  · unfold rationalGammaExpression
    refine div_ne_zero (mul_ne_zero (Units.ne_zero _) (RatFunc.algebraMap_ne_zero hP)) ?_
    rw [← LocalFactor.RationalReflection.subst_polynomial]
    exact (map_ne_zero_iff _ (LocalFactor.RationalReflection.equiv δ).injective).mpr
      (RatFunc.algebraMap_ne_zero hPD)
  rintro Φ f ⟨hfcoef, hfzero⟩ R R' hR hR'
  let f' : GeneralLinear (k + 1) F.Carrier → ℂ := fun g => f (e₀.symm g.val)
  have hf' : f' ∈ biSmoothMatrixCoefficients σ :=
    map_biSmoothMatrixCoefficients_le π φ.toMonoidHom φ.continuous ⟨_, hfcoef, rfl⟩
  let Φ' : MatrixTestFunction k F.Carrier :=
    Hecke.TestFunction.pullback (splitHomeomorph F e₀).symm Φ
  obtain ⟨ΦHat, hpair, hfe⟩ := hdata.2.2 Φ'
  have hFourier : simpleFourier ψ (k + 1) (splitMeasure F ν e₀) (Φ : B → ℂ) =
      fun x => ΦHat (e₀ x)ᵀ := by
    funext x
    rw [simpleFourier_split]
    exact ((hpair _).2).symm
  have hc0 : (c : ℂ) ≠ 0 := by exact_mod_cast hcpos.ne'
  have hzeta : ∀ s : ℂ,
      simpleZetaIntegral F.canonicalTopologicalData.normalizedAbs (k + 1)
          (splitMeasure F ν e₀) (Φ : B → ℂ) f (s + simpleZetaShift (k + 1)) =
        (c : ℂ) * GodementJacquet.matrixIntegral
          (normalizedAbsoluteValue F.canonicalTopologicalData) (generalLinearHaar F.Carrier k)
          Φ' (s + jpssShift k) f' := by
    intro s
    rw [simpleZetaShift_eq_jpssShift]
    exact simpleZetaIntegral_split F ν e₀ hc Φ f hfzero _
  have hdual : ∀ s : ℂ,
      simpleZetaIntegral F.canonicalTopologicalData.normalizedAbs (k + 1)
          (splitMeasure F ν e₀) (simpleFourier ψ (k + 1) (splitMeasure F ν e₀) (Φ : B → ℂ))
          (fun x => f (Ring.inverse x)) (s + simpleZetaShift (k + 1)) =
        (c : ℂ) * GodementJacquet.matrixIntegral
          (normalizedAbsoluteValue F.canonicalTopologicalData) (generalLinearHaar F.Carrier k)
          ΦHat (s + jpssShift k) (coefficientIota f') := by
    intro s
    rw [hFourier, simpleZetaShift_eq_jpssShift]
    exact dualZetaIntegral_split F ν e₀ hc ΦHat f hfzero _
  have hGL : HasShiftedRationalValue F.canonicalTopologicalData.residueCardinality
      (normalizedAbsoluteValue F.canonicalTopologicalData) (generalLinearHaar F.Carrier k)
      Φ' f' (RatFunc.C (c : ℂ)⁻¹ * R) := by
    refine ⟨?_, ?_⟩
    · obtain ⟨a, ha⟩ := hdata.1.1
      exact ⟨a, fun s hs => ha Φ' ⟨f', hf'⟩ s hs⟩
    · convert hasRationalContinuation_const_mul ((c : ℂ)⁻¹) hR.2 using 1
      funext s
      rw [hzeta s, inv_mul_cancel_left₀ hc0]
  have hGLdual : HasShiftedRationalValue F.canonicalTopologicalData.residueCardinality
      (normalizedAbsoluteValue F.canonicalTopologicalData) (generalLinearHaar F.Carrier k)
      ΦHat (coefficientIota f') (RatFunc.C (c : ℂ)⁻¹ * R') := by
    refine ⟨?_, ?_⟩
    · obtain ⟨a, ha⟩ := hdata.2.1.1
      exact ⟨a, fun s hs => ha ΦHat ⟨f', hf'⟩ s hs⟩
    · convert hasRationalContinuation_const_mul ((c : ℂ)⁻¹) hR'.2 using 1
      funext s
      rw [hdual s, inv_mul_cancel_left₀ hc0]
  have hrat := (hfe ⟨f', hf'⟩ _ _ hGL hGLdual).rational_gamma_identity hq hδ hPD
  apply RationalGammaComparison.gammaFunctionalEquation_of_rational_identity hq hδ
  have hCa : RatFunc.C ((c : ℂ)⁻¹) ≠ 0 := (map_ne_zero RatFunc.C).mpr (inv_ne_zero hc0)
  have hsubstC : LocalFactor.RationalReflection.subst δ (RatFunc.C ((c : ℂ)⁻¹)) =
      RatFunc.C ((c : ℂ)⁻¹) :=
    (LocalFactor.RationalReflection.subst δ).commutes _
  apply mul_left_cancel₀ hCa
  rw [map_mul, hsubstC] at hrat
  rw [hrat]
  simp only [Units.val_one, one_pow, map_one, one_mul]
  ring

end Main

end Setup

end SplitGamma

/-- **Gamma factors of a split central simple algebra over a `p`-adic field.** The proposition
`SplitSimpleAlgebraGammaExistsStatement` holds. -/
theorem splitSimpleAlgebraGammaExists : SplitSimpleAlgebraGammaExistsStatement :=
  SplitGamma.gammaExists

end Langlands.Automorphic.DivisionHeckeClass
