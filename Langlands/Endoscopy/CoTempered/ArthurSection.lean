import Langlands.Endoscopy.GenericIntertwining.SameLeviFamily
import Langlands.Endoscopy.GenericIntertwining.LocalCoefficient
import Langlands.Endoscopy.ArthurGamma

/-! # Regular common-Levi values on an unramified line -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered

open GenericIntertwining MeasureTheory

universe g r

variable {G : Type g} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
  [NonarchimedeanGroup G] {V : Type r} [AddCommGroup V] [Module ℂ V]

/-- An Iwasawa height for the flat line and the local factors of the dual
adjoint quotient for the twisted Arthur parameter. The first argument of
`L` and `epsilon` is the line coordinate, the second is the factor variable. -/
structure ArthurSection (D : Parabolic G) (Q : LeviParabolic D.M) where
  K : Subgroup G
  compact : IsCompact (K : Set G)
  openK : IsOpen (K : Set G)
  iwasawa : ∀ x : G, ∃ (p : D.P) (k : K), x = p.val * k.val
  direction : D.M → ℝ
  continuous : Continuous direction
  add : ∀ m n, direction (m * n) = direction m + direction n
  height : G → ℝ
  value : ∀ (p : D.P) (k : K), height (p.val * k.val) = direction (D.split.projection p)
  measurable : MeasurableSpace (WeylQuotient D.N Q.N 1)
  μ : @Measure (WeylQuotient D.N Q.N 1) measurable
  L : ℂ → ℂ → ℂ
  epsilon : ℂ → ℂ → ℂ
  region : Set ℂ
  nonempty : region.Nonempty
  isOpen : IsOpen region
  nonsingular : ∀ z ∈ region, L z 0 ≠ 0 ∧ L z 1 ≠ 0 ∧ epsilon z 0 ≠ 0 ∧ epsilon z (1/2) ≠ 0

namespace ArthurSection

variable {D : Parabolic G} {Q : LeviParabolic D.M} (C : ArthurSection D Q)

/-- Reciprocal of the common-Levi normalizer on the convergence region. -/
def factor (z : ℂ) : ℂ :=
  LocalFactor.arthurGamma (C.L z) (C.epsilon z) 0 / C.epsilon z (1/2)

/-- Scalar integral on the left quotient, with descent on all representatives. -/
def Integral (z : ℂ) (b : G → ℂ) (v : ℂ) : Prop :=
  letI := C.measurable
  ∃ H : WeylQuotient D.N Q.N 1 → ℂ,
    (∀ u : Q.N, H (Quotient.mk _ u) = b u) ∧ Integrable H C.μ ∧
    C.factor z * (∫ q, H q ∂C.μ) = v

/-- Coefficients of the regular value of the normalized integral at zero.
The identity on the convergence region concerns only the integrable twists. -/
def Regular (π : Representation ℂ D.M V) (F : SameLeviFamily D.M π) : Prop :=
  ∀ (f : D.sections π) (g : G) (ℓ : SmoothDual π),
    ∃ h : ℂ → ℂ, Meromorphic h ∧ AnalyticAt ℂ h 0 ∧
      h 0 = ℓ.val (Q.toParabolic.eval π (F D.toLevi Q f) g) ∧
      ∀ z ∈ C.region, C.Integral z (fun u =>
        Complex.exp (z * C.height (u * g)) * ℓ.val (D.eval π f (u * g))) (h z)

end ArthurSection

/-- The regular value of the normalized integral commutes with isomorphisms
of the inducing representation for a fixed line, measure and parameter. -/
def ArthurSectionNaturalityStatement : Prop :=
  ∀ {G : Type g} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
    [NonarchimedeanGroup G] {V : Type r} [AddCommGroup V] [Module ℂ V]
    {D : Parabolic G} {Q : LeviParabolic D.M} (C : ArthurSection D Q)
    {π σ : Representation ℂ D.M V} (e : σ.Equiv π)
    (F : SameLeviFamily D.M π) (F' : SameLeviFamily D.M σ),
    IsClosed (D.M : Set G) → IsSmooth π → C.Regular π F → C.Regular σ F' →
    ∀ (f : D.sections σ) (g : G),
      Q.toParabolic.eval π (F D.toLevi Q (D.map e f)) g =
        e (Q.toParabolic.eval σ (F' D.toLevi Q f) g)

end Langlands.Endoscopy.CoTempered
