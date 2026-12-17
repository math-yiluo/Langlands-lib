import Langlands.Endoscopy.Outer.PureTransferStatement

/-! # Descent of a matching Lie tensor to tests for finite families -/

noncomputable section
namespace Langlands.Endoscopy.Outer
open HarmonicAnalysis Filter

universe u v q g i

/-- A local lift from Lie tests to group tests. `orbital` uses normalized
orbital integrals, with transfer weights on the source and stable sums on
each target. `jacobian` takes a group character to its Lie expansion. -/
structure Chart (X : Type u) [TopologicalSpace X] (T : Type g) (Q : Type q) where
  fourier : SchwartzBruhat X → SchwartzBruhat X
  inverse : SchwartzBruhat X → SchwartzBruhat X
  shrink : ℕ → SchwartzBruhat X → SchwartzBruhat X
  lift : SchwartzBruhat X → T
  orbital : Q → T → ℂ
  jacobian : ℂ
  scale : ℕ → ℂ

variable {X Y Z : Type u} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {T V W : Type g} {Q : Type q} {R : Type v} {J : Type i}

namespace Chart

def test (D : Chart X T Q) (n : ℕ) (f : SchwartzBruhat X) : T :=
  D.lift (D.shrink n f)

/-- Fourier inversion and homogeneity of the individual transformed
nilpotent integrals under contraction. -/
def Laws (D : Chart X T Q) (M : Nilpotents X) : Prop :=
  D.jacobian ≠ 0 ∧ (∀ f, D.fourier (D.inverse f) = f) ∧
  (∀ n f, M.regular (D.fourier (D.shrink n f)) = M.regular (D.fourier f)) ∧
  ∀ j n, ∃ c : ℂ, ∀ f, M.other j (D.fourier (D.shrink n f)) = c * M.other j (D.fourier f)

/-- Local character expansion on each fixed contracting family. -/
def Expands (D : Chart X T Q) (M : Nilpotents X) (trace : J → T → ℂ)
    (regular : J → ℂ) : Prop :=
  ∀ j, ∃ a : Fin M.count → ℂ, ∀ f, ∀ᶠ n in atTop,
    D.jacobian * trace j (D.test n f) =
      regular j * M.regular (D.fourier (D.shrink n f)) +
      ∑ k, a k * M.other k (D.fourier (D.shrink n f))

/-- Each side separately on a common neighborhood. The parameter returned
by `coord` already includes the inverse spectral dilation. -/
def Inside (D : Chart X T Q) (A : Germs R X) (coord : ℕ → Q → Option R) : Prop :=
  ∀ f, ∀ᶠ n in atTop, ∀ t r, coord n t = some r →
    D.orbital t (D.test n f) = D.scale n * A.orbital r f

/-- Off the chart, the source sum and at least one target sum vanish. -/
def Outside (D : Chart X T Q) (E : Chart Y V Q) (F : Chart Z W Q)
    (coord : ℕ → Q → Option R) : Prop :=
  ∀ f g h, ∀ᶠ n in atTop, ∀ t, coord n t = none →
    D.orbital t (D.test n f) = 0 ∧
    (E.orbital t (E.test n g) = 0 ∨ F.orbital t (F.test n h) = 0)

def FourierTransfer (D : Chart X T Q) (E : Chart Y V Q) (F : Chart Z W Q)
    (A : Germs R X) (B : Germs R Y) (C : Germs R Z) : Prop :=
  ∀ f g h, A.Matches B C f g h → A.Matches B C (D.inverse f) (E.inverse g) (F.inverse h)

def Matches (D : Chart X T Q) (E : Chart Y V Q) (F : Chart Z W Q)
    (x : T) (y : V) (z : W) : Prop :=
  ∀ t, D.orbital t x = E.orbital t y * F.orbital t z

end Chart

/-- A matching tensor isolating nilpotent integrals gives group tests with
the regular coefficients divided by the respective descent Jacobians. -/
def DescentStatement : Prop :=
  ∀ {X Y Z : Type u} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {T V W : Type g} {Q : Type q} {R : Type v} {I J K : Type i}
    [Finite I] [Finite J] [Finite K]
    (A : Germs R X) (B : Germs R Y) (C : Germs R Z)
    (D : Chart X T Q) (E : Chart Y V Q) (F : Chart Z W Q)
    (coord : ℕ → Q → Option R) (supported : T → Prop)
    (π : I → T → ℂ) (σ : J → V → ℂ) (τ : K → W → ℂ)
    (a : I → ℂ) (b : J → ℂ) (c : K → ℂ),
    (∃ f g h, A.nil.Isolates f ∧ B.nil.Isolates g ∧ C.nil.Isolates h ∧ A.Matches B C f g h) →
    D.FourierTransfer E F A B C →
    D.Laws A.nil → E.Laws B.nil → F.Laws C.nil →
    D.Inside A coord → E.Inside B coord → F.Inside C coord →
    D.Outside E F coord → (∀ n, D.scale n = E.scale n * F.scale n) →
    (∀ f, ∀ᶠ n in atTop, supported (D.test n f)) →
    D.Expands A.nil π (fun j => D.jacobian * a j) →
    E.Expands B.nil σ (fun j => E.jacobian * b j) →
    F.Expands C.nil τ (fun j => F.jacobian * c j) →
    ∃ x y z, supported x ∧ D.Matches E F x y z ∧
      (∀ j, π j x = a j) ∧ (∀ j, σ j y = b j) ∧ (∀ j, τ j z = c j)

end Langlands.Endoscopy.Outer
