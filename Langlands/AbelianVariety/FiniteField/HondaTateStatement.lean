import Langlands.AbelianVariety.FiniteField.Frobenius
import Langlands.Algebra.CentralSimpleScalarExtension
import Langlands.ClassFieldTheory.Local.BrauerLocalInvariant
import Langlands.GaloisCohomology.Global.BrauerSequence.Statement
import Langlands.Global.FiniteCompletionLocalField
import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.RingTheory.RamificationInertia.Ramification
import WeilConjectures.AlgebraicGeometry.GroupScheme.Defs
import WeilConjectures.ZetaLinearAlgebra.WeilNumbers

/-! # Honda–Tate classification and endomorphism algebras -/

set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 3

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory
open Langlands.Brauer Langlands.ClassFieldTheory.Local Langlands.GaloisCohomology Langlands.Global

namespace Langlands.AbelianVariety

variable {k : Type u} [Field k]

/-- A positive-dimensional abelian variety with no proper positive-dimensional abelian
subvariety defined over the ground field. -/
def IsSimple (A : Over (Spec (.of k))) [GrpObj A] [IsAbelianVariety A] : Prop :=
  0 < IsAbelianVariety.dim A ∧
    ∀ (B : Over (Spec (.of k))) [GrpObj B] [IsAbelianVariety B] (i : Hom B A),
      IsClosedImmersion i.overHom.left → IsAbelianVariety.dim B = 0 ∨ IsIso i.overHom.left

/-- Existence of an isogeny over `k`. -/
def IsIsogenous (A B : Over (Spec (.of k))) [GrpObj A] [GrpObj B]
    [IsAbelianVariety A] [IsAbelianVariety B] : Prop :=
  ∃ f : Hom A B, IsIsogeny f.overHom

/-- An algebraic integer of Weil weight one over the field of size `q`. -/
def IsWeilQNumber (q : ℕ) (α : ℂ) : Prop :=
  IsIntegral ℤ α ∧ IsWeilNumber q 1 α

/-- Frobenius identifies simple isogeny classes with conjugacy classes of Weil numbers.
Equality of rational minimal polynomials expresses conjugacy. -/
def HondaTateClassificationStatement : Prop :=
  ∀ (k : Type u) [Field k] [Finite k],
    (∀ (A : Over (Spec (.of k))) [GrpObj A] [IsAbelianVariety A], IsSimple A →
      ∃ α : ℂ, IsWeilQNumber (Nat.card k) α ∧ minpoly ℚ (frobenius0 A) = minpoly ℚ α) ∧
    (∀ (A B : Over (Spec (.of k))) [GrpObj A] [GrpObj B]
      [IsAbelianVariety A] [IsAbelianVariety B], IsSimple A → IsSimple B →
      (IsIsogenous A B ↔ minpoly ℚ (frobenius0 A) = minpoly ℚ (frobenius0 B))) ∧
    (∀ α : ℂ, IsWeilQNumber (Nat.card k) α →
      ∃ (A : Over (Spec (.of k))) (_ : GrpObj A) (_ : IsAbelianVariety A),
        IsSimple A ∧ minpoly ℚ (frobenius0 A) = minpoly ℚ α)

section BrauerInvariants

variable {F : Type u} [Field F] [NumberField F]

/-- The finite Hasse invariant in the Tate–Kottwitz normalization. -/
private def finiteInvariantOf (E : CSA.{u, u} F) (v : FinitePlace F) : RationalModIntegers :=
  letI := FiniteCompletion.valuativeRel v
  letI := FiniteCompletion.isNonarchimedeanLocalField v
  localBrauerInvariant (FiniteCompletion F v)
    (classOf (opposite (baseChange (FiniteCompletion F v) E)))

private def infiniteInvariantOf (E : CSA.{u, u} F) (w : InfinitePlace F) : RationalModIntegers :=
  realInvariant w (brauerEquiv w.Completion (AlgebraicClosure w.Completion)
    (classOf (baseChange w.Completion E)))

open Classical in
/-- Tate's invariant formula, using `e_v f_v` for `[F_v : ℚ_p]` at `v | p`. -/
def HondaTateBrauerInvariants (p q : ℕ) (π : F) (E : CSA.{u, u} F) : Prop :=
  (∀ v : FinitePlace F, finiteInvariantOf E v =
    if v.valuation F (p : F) < 1 then
      rationalClass ((v.asIdeal.ramificationIdx ℤ : ℚ) * (v.asIdeal.inertiaDeg ℤ : ℚ) *
        (((WithZero.log (v.valuation F π) : ℤ) : ℚ) /
          ((WithZero.log (v.valuation F (q : F)) : ℤ) : ℚ)))
    else 0) ∧
  ∀ w : InfinitePlace F, infiniteInvariantOf E w =
    if w.IsReal then rationalClass (1 / 2) else 0

end BrauerInvariants

/-- Tate's division algebra, local invariant and dimension formulas for a simple abelian variety. -/
def HondaTateEndomorphismAlgebraStatement : Prop :=
  ∀ (k : Type u) [Field k] [Finite k] (A : Over (Spec (.of k))) [GrpObj A] [IsAbelianVariety A],
    IsSimple A →
    ∃ (F : Type u) (_ : Field F) (_ : NumberField F) (π : F) (E : CSA.{u, u} F),
      letI : Algebra ℚ E := Algebra.compHom E (algebraMap ℚ F)
      ∃ e : E ≃ₐ[ℚ] End0 A,
        Algebra.adjoin ℚ {π} = ⊤ ∧ e (algebraMap F E π) = frobenius0 A ∧
        (∀ x : E, x ≠ 0 → IsUnit x) ∧
        2 * IsAbelianVariety.dim A = Module.finrank ℚ F * Langlands.CentralSimple.reducedDegree F E ∧
        HondaTateBrauerInvariants (ringChar k) (Nat.card k) π E

/-- The Honda–Tate classification and the structure of the simple endomorphism algebras. -/
def HondaTateStatement : Prop :=
  HondaTateClassificationStatement.{u} ∧ HondaTateEndomorphismAlgebraStatement.{u}

end Langlands.AbelianVariety
