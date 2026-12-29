import Langlands.Stabilization.Descent.NonstandardParabolic
import Langlands.Stabilization.Descent.NonstandardModulus

/-! # Dilation in weighted Lie orbital integrals and their perturbation limits -/

noncomputable section

open scoped Topology CategoryTheory.MonObj

namespace Langlands.Stabilization.Descent.Nonstandard

open Global Langlands.Stabilization.Geometric GroupScheme Endoscopy.Weighted Local
open MeasureTheory Filter
open scoped Local GroupScheme.Lie.FieldLie Endoscopy.Weighted.RationalLie

namespace Perturbation

variable {F : Type} [Field F] [NumberField F] {V : Finset (Place F)} {P : Pins V}

/-- A term in the perturbation formula, in fixed quotient coordinates.
`X` is the argument for the semisimple discriminant and the root forms,
and `X + N` is the argument of the orbit integral. -/
structure Term (P : Pins V) where
  X : LieFamily P
  N : LieFamily P
  dim : ℕ
  common : ∀ v, orbitDimension (P v) (X v) = dim
  roots : ℕ
  eval : Fin roots → ∀ v : V, (P v).lie →ₗ[AtPlace F v.val] AtPlace F v.val
  coefficient : (Fin roots → ℝ) → ℂ
  Ω : Type
  [measurable : MeasurableSpace Ω]
  measure : Measure Ω
  rep : Ω → GroupFamily P
  weight : Ω → ℂ

attribute [instance] Term.measurable

namespace Term

variable (T : Term P)

def logs (q : ℚ) (i : Fin T.roots) : ℝ :=
  Real.log (∏ v : V, modulus v.val (T.eval i v ((q : AtPlace F v.val) • T.X v)))

def discriminant (q : ℚ) : ℝ :=
  ∏ v : V, orbitFactor (P v) ((q : AtPlace F v.val) • T.X v)

def conjugate (q : ℚ) (z : T.Ω) : LieFamily P :=
  fun v => (T.rep z v)⁻¹ • ((q : AtPlace F v.val) • (T.X v + T.N v))

def integrand (q : ℚ) (φ : LieFamily P → ℂ) (z : T.Ω) : ℂ :=
  T.weight z * φ (T.conjugate q z)

def value (q : ℚ) (φ : LieFamily P → ℂ) : ℂ :=
  T.coefficient (T.logs q) * T.discriminant q * ∫ z, T.integrand q φ z ∂T.measure

end Term

/-- Common perturbation sums. The two limits may use different tests
and differ by simultaneous scaling of the perturbation and orbit. -/
def Limits (P : Pins V) (q : ℚ) (φ : LieFamily P → ℂ) (a b : ℂ) : Prop :=
  ∃ (I : Type) (l : Filter I) (_ : l.NeBot) (n : I → ℕ) (T : ∀ i, Fin (n i) → Term P),
    Tendsto (fun i => ∑ j, (T i j).value 1 φ) l (𝓝 a) ∧
    Tendsto (fun i => ∑ j, (T i j).value q (Parabolic.pull q φ)) l (𝓝 b)

end Perturbation

/-- The weighted comparison of VI.5.7 in common perturbation coordinates. -/
def NonstandardWeightedScaleStatement : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (V : Finset (Place F)) (q : ℚ), q ≠ 0 →
    (∀ w : InfinitePlace F, (Sum.inl w : Place F) ∈ V) →
    (∀ v : FinitePlace F, (Sum.inr v : Place F) ∉ V → IsScaleUnit v q) →
    ∀ (P : Pins V) (φ : LieFamily P → ℂ),
    (∀ T : Perturbation.Term P,
      T.logs q = T.logs 1 ∧ T.discriminant q = T.discriminant 1 ∧
      T.integrand q (Parabolic.pull q φ) = T.integrand 1 φ ∧
      T.value q (Parabolic.pull q φ) = T.value 1 φ) ∧
    ∀ a b, Perturbation.Limits P q φ a b → b = a

end Langlands.Stabilization.Descent.Nonstandard
