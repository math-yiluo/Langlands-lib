import Langlands.Algebra.CentralSimple.UnitaryReducedNormInvolution
import Langlands.Algebra.CentralSimple.LandherrNumberFieldNorm
import Langlands.Algebra.CentralSimple.LandherrEichlerGlobal
import Langlands.Shimura.Unitary.CMData

/-! # Relative reduced norms on the rational Harris algebra -/

noncomputable section

open NumberField _root_.Algebra Langlands.CentralSimple
open scoped TensorProduct

namespace Langlands.Shimura.PEL

open Langlands.GroupScheme.Quaternionic Langlands.GroupScheme.SU3Root
open Landherr

variable {E F A : Type}
  [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F] [IsScalarTower ℚ E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)

/-- The original involution in the interface for Landherr's theorem, where
linearity is over the fixed field `E`. -/
def harrisFixedFieldInvolution : FirstKindInvolution E A where
  toLinearMap := D.involution.linear
  map_one' := D.involution.map_one
  map_mul' := D.involution.map_mul
  involutive' := D.involution.involutive

theorem harrisFixedFieldInvolution_center (a : F) :
    harrisFixedFieldInvolution D (algebraMap F A a) = algebraMap F A (conjugation E F a) := by
  have h := conjugation_unique E F (cmConjugation E F) (cmConjugation_ne_one E F)
  change D.involution (algebraMap F A a) = _
  rw [D.onCenter, h]

variable (R : Type) [CommRing R] [Algebra ℚ R]

local notation "RE" => (E ⊗[ℚ] R)
local notation "RF" => (F ⊗[E] RE)

/-- Regard the rational scalar extension as a scalar extension over the
fixed field, with coefficients in `E ⊗[ℚ] R`. -/
abbrev harrisFixedFieldScalarEquiv : R ⊗[ℚ] A ≃ₐ[ℚ] RE ⊗[E] A :=
  UnitaryPoints.tensorEquiv ℚ E A R

theorem harrisFixedFieldScalarEquiv_involution (x : R ⊗[ℚ] A) :
    harrisFixedFieldScalarEquiv (E := E) (A := A) R (D.rationalInvolution.baseChange R x) =
      (harrisFixedFieldInvolution D).baseChange RE
        (harrisFixedFieldScalarEquiv (E := E) (A := A) R x) := by
  induction x using TensorProduct.inductionOn with
  | tmul r a => rfl
  | add x y hx hy =>
    simp only [AlgebraInvolution.apply_add, map_add, FirstKindInvolution.map_add, hx, hy]

/-- The two equivalent tensor presentations of the center after rational base change. -/
def harrisCenterScalarEquiv : RF ≃ₐ[ℚ] R ⊗[ℚ] F :=
  ((Algebra.TensorProduct.cancelBaseChange ℚ E F F R).restrictScalars ℚ).trans
    (Algebra.TensorProduct.comm ℚ F R)

@[simp] theorem harrisCenterScalarEquiv_tmul (a : F) (e : E) (r : R) :
    harrisCenterScalarEquiv (E := E) (F := F) R (a ⊗ₜ[E] (e ⊗ₜ[ℚ] r)) =
      r ⊗ₜ[ℚ] (e • a) := rfl

/-- Quadratic conjugation on the center in rational scalar coordinates. -/
def harrisRationalCenterConjugation : R ⊗[ℚ] F →ₐ[ℚ] R ⊗[ℚ] F :=
  Algebra.TensorProduct.map (AlgHom.id ℚ R)
    (((cmConjugation E F).restrictScalars ℚ).toAlgHom)

theorem harrisCenterScalarEquiv_conj (x : RF) :
    harrisCenterScalarEquiv (E := E) (F := F) R (tensorConj E F RE x) =
      harrisRationalCenterConjugation (E := E) (F := F) R
        (harrisCenterScalarEquiv (E := E) (F := F) R x) := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a t =>
    induction t using TensorProduct.inductionOn with
    | add x y hx hy => simp only [TensorProduct.tmul_add, map_add, hx, hy]
    | tmul e r =>
      simp only [tensorConj_tmul, harrisCenterScalarEquiv_tmul, harrisRationalCenterConjugation,
        Algebra.TensorProduct.map_tmul, AlgHom.id_apply, AlgEquiv.restrictScalars_apply,
        AlgEquiv.coe_toAlgHom]
      rw [conjugation_unique E F (cmConjugation E F) (cmConjugation_ne_one E F)]
      exact congrArg (fun x : F => r ⊗ₜ[ℚ] x) ((conjugation E F).toLinearEquiv.map_smul e a).symm

/-- Include the actual scalar-extended center in the actual rational algebra. -/
def harrisCenterMap : RF →ₐ[ℚ] R ⊗[ℚ] A :=
  (Algebra.TensorProduct.map (AlgHom.id ℚ R) (IsScalarTower.toAlgHom ℚ F A)).comp
    (harrisCenterScalarEquiv (E := E) (F := F) R).toAlgHom

@[simp] theorem harrisCenterMap_tmul (a : F) (e : E) (r : R) :
    harrisCenterMap (E := E) (F := F) (A := A) R (a ⊗ₜ[E] (e ⊗ₜ[ℚ] r)) =
      r ⊗ₜ[ℚ] algebraMap F A (e • a) := rfl

theorem harrisCenterMap_conj (x : RF) :
    harrisCenterMap (A := A) R (tensorConj E F RE x) =
      D.rationalInvolution.baseChange R (harrisCenterMap (A := A) R x) := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy =>
    simp only [map_add, AlgebraInvolution.apply_add, hx, hy]
  | tmul a t =>
    induction t using TensorProduct.inductionOn with
    | add x y hx hy =>
      simp only [TensorProduct.tmul_add, map_add, AlgebraInvolution.apply_add, hx, hy]
    | tmul e r =>
      simp only [tensorConj_tmul, harrisCenterMap_tmul, AlgebraInvolution.baseChange_tmul,
        SecondKindInvolution.rationalInvolution_center]
      have h := conjugation_unique E F (cmConjugation E F) (cmConjugation_ne_one E F)
      rw [h]
      have h₁ : conjugation E F (e • a) = e • conjugation E F a :=
        (conjugation E F).toLinearEquiv.map_smul e a
      have h₂ : algebraMap F A (e • conjugation E F a) = e • algebraMap F A (conjugation E F a) :=
        map_smul (IsScalarTower.toAlgHom E F A) e (conjugation E F a)
      rw [h₁, h₂]

theorem harrisCenterMap_commute (x : RF) (y : R ⊗[ℚ] A) :
    Commute (harrisCenterMap (A := A) R x) y := by
  induction x using TensorProduct.inductionOn with
  | add x z hx hz => rw [map_add]; exact hx.add_left hz
  | tmul a t =>
    induction t using TensorProduct.inductionOn with
    | add x z hx hz => rw [TensorProduct.tmul_add, map_add]; exact hx.add_left hz
    | tmul e r =>
      rw [harrisCenterMap_tmul]
      induction y using TensorProduct.inductionOn with
      | add x z hx hz => exact hx.add_right hz
      | tmul s b =>
        change (r ⊗ₜ[ℚ] algebraMap F A (e • a)) * (s ⊗ₜ[ℚ] b) =
          (s ⊗ₜ[ℚ] b) * (r ⊗ₜ[ℚ] algebraMap F A (e • a))
        rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
          mul_comm r s, Algebra.commutes]

/-- Include the scalar extension of the fixed field in the original algebra. -/
def harrisFixedCenterMap : R ⊗[ℚ] E →ₐ[ℚ] R ⊗[ℚ] A :=
  Algebra.TensorProduct.map (AlgHom.id ℚ R) (IsScalarTower.toAlgHom ℚ E A)

theorem harrisFixedCenterMap_fixed (x : R ⊗[ℚ] E) :
    D.rationalInvolution.baseChange R (harrisFixedCenterMap (A := A) R x) =
      harrisFixedCenterMap (A := A) R x := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, AlgebraInvolution.apply_add, hx, hy]
  | tmul r e =>
    simp only [harrisFixedCenterMap, Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
      AlgebraInvolution.baseChange_tmul, SecondKindInvolution.rationalInvolution_apply]
    change r ⊗ₜ[ℚ] D.involution (algebraMap E A e) = r ⊗ₜ[ℚ] algebraMap E A e
    rw [AlgebraInvolution.apply_algebraMap]

theorem harrisFixedCenterMap_commute (x : R ⊗[ℚ] E) (y : R ⊗[ℚ] A) :
    Commute (harrisFixedCenterMap (A := A) R x) y := by
  induction x using TensorProduct.inductionOn with
  | add x z hx hz => rw [map_add]; exact hx.add_left hz
  | tmul r a =>
    change Commute (r ⊗ₜ[ℚ] algebraMap E A a) y
    induction y using TensorProduct.inductionOn with
    | add x z hx hz => exact hx.add_right hz
    | tmul s b =>
      change (r ⊗ₜ[ℚ] algebraMap E A a) * (s ⊗ₜ[ℚ] b) =
        (s ⊗ₜ[ℚ] b) * (r ⊗ₜ[ℚ] algebraMap E A a)
      rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
        mul_comm r s, Algebra.commutes]

/-- The reduced norm of the actual rational scalar extension, in the
relative center over the fixed field. -/
def harrisRelativeNorm : (R ⊗[ℚ] A) →*₀ RF := by
  letI := D.finite
  letI := D.simple
  letI := D.central
  exact (reducedNorm F A RF).comp
    ((UnitaryPoints.tensorEquiv E F A RE).toRingHom.toMonoidWithZeroHom.comp
      (harrisFixedFieldScalarEquiv (E := E) (A := A) R).toRingHom.toMonoidWithZeroHom)

theorem harrisRelativeNorm_involution (x : R ⊗[ℚ] A) :
    harrisRelativeNorm D R (D.rationalInvolution.baseChange R x) =
      tensorConj E F RE (harrisRelativeNorm D R x) := by
  letI := D.finite
  letI := D.simple
  letI := D.central
  change relNorm E F A RE
      (harrisFixedFieldScalarEquiv (E := E) (A := A) R (D.rationalInvolution.baseChange R x)) =
    tensorConj E F RE (relNorm E F A RE (harrisFixedFieldScalarEquiv (E := E) (A := A) R x))
  rw [harrisFixedFieldScalarEquiv_involution]
  exact relNorm_baseChange E F A (harrisFixedFieldInvolution D)
    (harrisFixedFieldInvolution_center D) RE _

theorem harrisRelativeNorm_scalar (r : R) :
    harrisRelativeNorm D R (algebraMap R (R ⊗[ℚ] A) r) =
      ((1 : F) ⊗ₜ[E] ((1 : E) ⊗ₜ[ℚ] r)) ^ n := by
  letI := D.finite
  letI := D.simple
  letI := D.central
  change reducedNorm F A RF
    (((1 : F) ⊗ₜ[E] ((1 : E) ⊗ₜ[ℚ] r)) ⊗ₜ[F] (1 : A)) = _
  rw [reducedNorm_scalar, reducedDegree, D.dimension, pow_two, Nat.sqrt_eq]

/-- In the original central field, the reduced norm uses the algebra
element embedded in its tensor algebra over `F`. -/
def harrisFieldNorm : A →*₀ F := by
  letI := D.finite
  letI := D.simple
  letI := D.central
  exact (reducedNorm F A F).comp
    (Algebra.TensorProduct.includeRight : A →ₐ[F] F ⊗[F] A).toRingHom.toMonoidWithZeroHom

theorem harrisFieldNorm_involution (a : A) :
    harrisFieldNorm D (D.involution a) = conjugation E F (harrisFieldNorm D a) := by
  letI := D.finite
  letI := D.simple
  letI := D.central
  have h := relNorm_baseChange E F A (harrisFixedFieldInvolution D)
    (harrisFixedFieldInvolution_center D) E ((1 : E) ⊗ₜ[E] a)
  rw [FirstKindInvolution.baseChange_tmul, relNorm_one_tmul, relNorm_one_tmul,
    tensorConj_tmul] at h
  change reducedNorm F A F ((1 : F) ⊗ₜ[F] D.involution a) =
    conjugation E F (reducedNorm F A F ((1 : F) ⊗ₜ[F] a))
  have h' := congrArg (Algebra.TensorProduct.rid E F F) h
  simp only [Algebra.TensorProduct.rid_tmul, one_smul] at h'
  exact h'

theorem harrisFieldNorm_scalar (a : F) :
    harrisFieldNorm D (algebraMap F A a) = a ^ n := by
  letI := D.finite
  letI := D.simple
  letI := D.central
  change reducedNorm F A F ((1 : F) ⊗ₜ[F] algebraMap F A a) = _
  rw [← Algebra.TensorProduct.algebraMap_apply', Algebra.TensorProduct.algebraMap_apply,
    Algebra.algebraMap_self_apply, reducedNorm_scalar, reducedDegree, D.dimension,
    pow_two, Nat.sqrt_eq]

theorem exists_harrisFieldNorm_fixed_unit (a : Aˣ)
    (ha : D.involution (a : A) = a) :
    ∃ c : Eˣ, harrisFieldNorm D (a : A) = algebraMap E F (c : E) := by
  have h := harrisFieldNorm_involution D (a : A)
  rw [ha] at h
  obtain ⟨c, hc⟩ := (conjugation_eq_self_iff E F (harrisFieldNorm D (a : A))).mp h.symm
  have hne : c ≠ 0 := by
    intro e
    rw [e, map_zero] at hc
    exact (a.isUnit.map (harrisFieldNorm D).toMonoidHom).ne_zero hc.symm
  exact ⟨Units.mk0 c hne, hc.symm⟩

theorem harrisRelativeNorm_diagonal (a : A) :
    harrisRelativeNorm D R ((1 : R) ⊗ₜ[ℚ] a) =
      harrisFieldNorm D a ⊗ₜ[E] (1 : RE) := by
  letI := D.finite
  letI := D.simple
  letI := D.central
  change reducedNorm F A RF
      (((1 : F) ⊗ₜ[E] (1 : RE)) ⊗ₜ[F] a) =
    reducedNorm F A F ((1 : F) ⊗ₜ[F] a) ⊗ₜ[E] (1 : RE)
  simpa only [Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
    Algebra.TensorProduct.includeLeft_apply] using
    (reducedNorm_naturality F A
      (Algebra.TensorProduct.includeLeft : F →ₐ[F] RF) ((1 : F) ⊗ₜ[F] a))

section Evaluation

variable {R} {S : Type} [CommRing S] [Algebra E S] [Algebra ℚ S] [IsScalarTower ℚ E S]

/-- Extend a rational coefficient map to the fixed-field coefficient algebra. -/
def harrisFixedFieldEvaluation (f : R →ₐ[ℚ] S) : RE →ₐ[E] S :=
  AlgHom.liftEquiv ℚ E R S f

@[simp] theorem harrisFixedFieldEvaluation_tmul (f : R →ₐ[ℚ] S) (e : E) (r : R) :
    harrisFixedFieldEvaluation (E := E) f (e ⊗ₜ[ℚ] r) = algebraMap E S e * f r := by
  simp only [harrisFixedFieldEvaluation, AlgHom.liftEquiv_tmul, Algebra.smul_def]

/-- Evaluate the actual rational algebra after changing to fixed-field
coordinates at one archimedean or finite place. -/
def harrisAlgebraEvaluation (f : R →ₐ[ℚ] S) : R ⊗[ℚ] A →ₐ[ℚ] S ⊗[E] A :=
  ((Algebra.TensorProduct.map (harrisFixedFieldEvaluation f) (AlgHom.id E A)).restrictScalars ℚ).comp
    (harrisFixedFieldScalarEquiv (E := E) (A := A) R).toAlgHom

@[simp] theorem harrisAlgebraEvaluation_tmul (f : R →ₐ[ℚ] S) (r : R) (a : A) :
    harrisAlgebraEvaluation (E := E) f (r ⊗ₜ[ℚ] a) = f r ⊗ₜ[E] a := by
  simp [harrisAlgebraEvaluation, harrisFixedFieldScalarEquiv]

theorem harrisAlgebraEvaluation_involution (f : R →ₐ[ℚ] S) (x : R ⊗[ℚ] A) :
    harrisAlgebraEvaluation (E := E) f (D.rationalInvolution.baseChange R x) =
      (harrisFixedFieldInvolution D).baseChange S (harrisAlgebraEvaluation (E := E) f x) := by
  change Algebra.TensorProduct.map (harrisFixedFieldEvaluation f) (AlgHom.id E A)
    (harrisFixedFieldScalarEquiv (E := E) (A := A) R (D.rationalInvolution.baseChange R x)) =
    (harrisFixedFieldInvolution D).baseChange S
      (Algebra.TensorProduct.map (harrisFixedFieldEvaluation f) (AlgHom.id E A)
        (harrisFixedFieldScalarEquiv (E := E) (A := A) R x))
  rw [harrisFixedFieldScalarEquiv_involution]
  exact FirstKindInvolution.map_baseChange _ _ _

theorem harrisRelativeNorm_evaluation (f : R →ₐ[ℚ] S) (x : R ⊗[ℚ] A) :
    letI := D.finite
    letI := D.central
    letI := D.simple
    relNorm E F A S (harrisAlgebraEvaluation (E := E) f x) =
      Algebra.TensorProduct.map (AlgHom.id E F) (harrisFixedFieldEvaluation f)
        (harrisRelativeNorm D R x) := by
  letI := D.finite
  letI := D.central
  letI := D.simple
  exact relNorm_naturality E F A (harrisFixedFieldEvaluation f)
    (harrisFixedFieldScalarEquiv (E := E) (A := A) R x)

end Evaluation

end Langlands.Shimura.PEL
