import Langlands.Stabilization.Global.FamilyLifting
import Langlands.Endoscopy.Archimedean.PaleyWienerSpace

/-! # A simple transfer coordinate on the joint archimedean test space -/

noncomputable section
set_option autoImplicit false
open Langlands.Endoscopy.Archimedean.PW

namespace Langlands.Stabilization.Global

universe i j x y r s

namespace SimpleSpectrum

variable {I : Type i} {J : Type j} (P : Data I) (ι : J → I)

/-- Use the coordinates and discrete sizes of the ambient inducing data. -/
def induced : Data J where
  dim a := P.dim (ι a)
  maxDim := P.maxDim
  dim_le a := P.dim_le (ι a)
  size a := P.size (ι a)

def point (p : (induced P ι).Point) : P.Point := ⟨ι p.1, p.2⟩

/-- Parameter equivalences, including the outer action on the target.
The image consists of whole inducing charts, closed under source equivalence. -/
structure Charts where
  source : Setoid P.Point
  target : Setoid (induced P ι).Point
  saturated : ∀ p q, source.r p q → p.1 ∈ Set.range ι → q.1 ∈ Set.range ι
  reflects : ∀ p q, source.r (point P ι p) (point P ι q) → target.r p q

def Invariant (R : Setoid P.Point) (f : P.Family) : Prop :=
  ∀ p q, R.r p q → f p.1 p.2 = f q.1 q.2

def Supported (s : Finset I) (f : P.Family) : Prop := ∀ a ∉ s, f a = 0

variable {P ι}

/-- A Paley–Wiener image on the source, stable spectral separation, and
the normalized transfer identity, all at the joint infinite block. -/
structure Model (C : Charts P ι) {X : Type x} {Y : Type y} {R : Type r}
    [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
    (B : OrbitalPair X Y R) (S : Type s) [AddCommGroup S] [Module ℂ S] where
  transform : X →ₗ[ℂ] P.Family
  realize : ∀ f, Invariant P C.source f → (∃ r : Radius, P.Full r f) →
    (∃ s, Supported P s f) → f ∈ LinearMap.range transform
  transfer : X →ₗ[ℂ] S
  stable : Y →ₗ[ℂ] S
  read : S →ₗ[ℂ] (induced P ι).Family
  separates : Function.Injective read
  spectral : ∀ x a, read (transfer x) a = transform x (ι a)
  invariant : ∀ y, Invariant (induced P ι) C.target (read (stable y))
  estimate : ∀ y, ∃ r : Radius, (induced P ι).Full r (read (stable y))
  finite : ∀ y, ∃ s, Supported (induced P ι) s (read (stable y))
  rows : S →ₗ[ℂ] (R → ℂ)
  source_rows : ∀ x, B.transfer x = rows (transfer x)
  target_rows : ∀ y, B.stable y = rows (stable y)

end SimpleSpectrum

open SimpleSpectrum

/-- Extend invariant families without increasing exponential type and
lift the stable tests of an archimedean model on all its rows. -/
def SimpleInfinityStatement : Prop :=
  ∀ {I : Type i} {J : Type j} {P : Data I} {ι : J → I} (C : Charts P ι),
  (∀ (g : (induced P ι).Family) (r : Radius) (s : Finset J),
    Invariant (induced P ι) C.target g → (induced P ι).Full r g →
    Supported (induced P ι) s g → ∃ f : P.Family,
      Invariant P C.source f ∧ P.Full r f ∧ (∃ t, Supported P t f) ∧
      (∀ a, f (ι a) = g a) ∧ ∀ b ∉ Set.range ι, f b = 0) ∧
  ∀ {X : Type x} {Y : Type y} {R : Type r} {S : Type s}
    [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
    [AddCommGroup S] [Module ℂ S] (B : OrbitalPair X Y R), Model C B S → B.Lifts

end Langlands.Stabilization.Global
