import Langlands.Stabilization.Descent.NonstandardExponential
import Langlands.Global.Adelic

/-! # Rational homothety in the Lie form of a parabolic kernel -/

noncomputable section

namespace Langlands.Stabilization.Descent.Nonstandard

open Global GroupScheme Langlands.Stabilization.Geometric Local Endoscopy.Weighted MeasureTheory
open scoped Local GroupScheme.Lie.FieldLie Endoscopy.Weighted.RationalLie Classical
open scoped _root_.CategoryTheory.MonObj

namespace Parabolic

variable {F : Type} [Field F] [NumberField F] {V : Finset (Place F)}
  {A : Pinned F} {P : Pins V} {n : ℕ}

private local instance : MeasurableSpace (Adeles F) := borel _

/-- Adelic radical coordinates relative to a rational basis. -/
abbrev Radical (F : Type) [Field F] [NumberField F] (n : ℕ) := Fin n → Adeles F

/-- Rational points of the Levi subspace nilpotent in the ambient Lie algebra. -/
abbrev Nil (M : Submodule F A.lie) :=
  { X : M // IsNilpotent (LieAlgebra.ad F A.lie X.val) }

def integer (v : FinitePlace F) (a : v.adicCompletionIntegers F) : AtPlace F (.inr v) :=
  (a : FiniteCompletion F v)

/-- Outside $V$ use the exponential criterion for the level subgroup on
nilpotent points. The lattice is closed under completed integers. -/
structure Level (v : FinitePlace F) where
  pin : LocalPin (Sum.inr v)
  K : Subgroup (rationalPoints pin.group)
  lattice : AddSubgroup pin.lie
  integral : ∀ a : v.adicCompletionIntegers F, ∀ X ∈ lattice,
    integer v a • X ∈ lattice
  criterion : ∀ X ∈ nilCone pin,
    (∃ g ∈ K, IsLieExponential pin.group X g) ↔ X ∈ lattice

/-- For fixed conjugating element, the local images of the pair $(X,N)$
are linear over the rational field relative to the completion maps. -/
structure Coordinates (P : Pins V) (M : Submodule F A.lie) (n : ℕ) where
  inside : ∀ v : V, (M × Radical F n) →ₛₗ[algebraMap F (AtPlace F v.val)] (P v).lie
  level : ∀ v : FinitePlace F, (Sum.inr v : Place F) ∉ V → Level v
  outside : ∀ v h, (M × Radical F n) →ₛₗ[algebraMap F (AtPlace F (.inr v))] (level v h).pin.lie
  nil : ∀ (X : Nil M) (N : Radical F n) v h,
    outside v h (X.val, N) ∈ nilCone (level v h).pin

variable {M : Submodule F A.lie} (C : Coordinates P M n)

def Coordinates.levelTest (X : Nil M) (N : Radical F n) : Prop :=
  ∀ v h, ∃ g ∈ (C.level v h).K,
    IsLieExponential (C.level v h).pin.group (C.outside v h (X.val, N)) g

def Coordinates.term (f : LieFamily P → ℂ) (N : Radical F n) (X : Nil M) : ℂ :=
  if C.levelTest X N then f (fun v => C.inside v (X.val, N)) else 0

def Coordinates.series (f : LieFamily P → ℂ) (N : Radical F n) : ℂ :=
  ∑' X, C.term f N X

def Coordinates.kernel (ν : Measure (Radical F n)) (f : LieFamily P → ℂ) : ℂ :=
  ∫ N, C.series f N ∂ν

def pull (q : ℚ) (f : LieFamily P → ℂ) (Y : LieFamily P) : ℂ :=
  f (fun v => (q : AtPlace F v.val)⁻¹ • Y v)

end Parabolic

open Parabolic

private local instance {F : Type} [Field F] [NumberField F] : MeasurableSpace (Adeles F) :=
  borel _

/-- The change of variables in the Lie expression of VI.5.7 (5). -/
def NonstandardParabolicStatement : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (V : Finset (Place F)) (q : ℚ), q ≠ 0 →
    (∀ v : FinitePlace F, (Sum.inr v : Place F) ∉ V → IsScaleUnit v q) →
    ∀ (A : Pinned F) (P : Pins V) (M : Submodule F A.lie) (n : ℕ) (C : Coordinates P M n)
      (ν : Measure (Radical F n)), ν.IsAddHaarMeasure →
      MeasurePreserving (fun N : Radical F n => (q : F) • N) ν ν ∧
      ∀ f : LieFamily P → ℂ,
        (∀ N : Radical F n,
          (Summable (C.term (pull q f) ((q : F) • N)) ↔ Summable (C.term f N)) ∧
          C.series (pull q f) ((q : F) • N) = C.series f N) ∧
        (Integrable (C.series (pull q f)) ν ↔ Integrable (C.series f) ν) ∧
        C.kernel ν (pull q f) = C.kernel ν f

end Langlands.Stabilization.Descent.Nonstandard
