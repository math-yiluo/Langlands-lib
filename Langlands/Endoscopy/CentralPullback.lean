import Langlands.Endoscopy.RationalPullbackStatement

/-! # Coordinates for rational pullback modulo the centre

The weighted pullback in Mœglin–Waldspurger, vol. 2, X.5.1, pp. 1203–1204,
written using a section of the central quotient of `Γ \ G`.
-/

noncomputable section

namespace Langlands.Endoscopy.RationalPullback.Central

open MeasureTheory Langlands.QuotientIntegration Langlands.TraceFormula

universe u

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {Γ A : Subgroup G} {Q : Type u}

/-- Character and automorphism data for an action on a single central character. -/
structure Datum (Γ A : Subgroup G) where
  central : A ≤ Subgroup.center G
  θ : G ≃ₜ* G
  rational : ∀ g : G, θ g ∈ Γ ↔ g ∈ Γ
  stable : ∀ g : G, θ g ∈ A ↔ g ∈ A
  ω : G →* Circle
  trivial : ∀ g ∈ Γ, ω g = 1
  χ : A →* Circle
  intersection : ∀ z : A, z.val ∈ Γ → χ z = 1
  compatible : ∀ z : A, χ (subgroupAutomorphism A θ stable z) = χ z * ω z.val

/-- The two identities involving `π` and the factorization give exactly the
`A`-orbits as fibres. The central coordinate need not be unique. -/
structure Section (A : Subgroup G) (π : LeftQuotient Γ → Q) where
  repr : Q → LeftQuotient Γ
  coord : LeftQuotient Γ → A
  proj_repr : ∀ q, π (repr q) = q
  invariant : ∀ (z : A) y, π (rightTranslate Γ z.val y) = π y
  factor : ∀ y, rightTranslate Γ (coord y).val (repr (π y)) = y

variable {π : LeftQuotient Γ → Q} (D : Datum Γ A) (S : Section A π)

/-- Values in the chosen section, taken before passing to almost-everywhere classes. -/
def restrict (φ : Functions Γ) (q : Q) : ℂ := onQuotient Γ φ (S.repr q)

/-- Phase of a point relative to the section. -/
def phase (y : LeftQuotient Γ) : Circle := D.χ (S.coord y)

/-- Reconstruction on the rational quotient. -/
def extend (f : Q → ℂ) (y : LeftQuotient Γ) : ℂ := (phase D S y : ℂ) * f (π y)

/-- Right translation and inverse twisting of the section representative. -/
def translated (x : G) (q : Q) := rightTranslate Γ x (S.repr q)

def twisted (a : G) (q : Q) :=
  (quotientAutomorphism Γ D.θ D.rational).symm (translated S a q)

/-- The full multiplier includes the character of the central coordinate
of the twisted point, as well as the weight at that point. -/
def multiplier (a : G) (q : Q) : Circle :=
  quotientUnitaryWeight Γ D.ω D.trivial (twisted D S a q) * phase D S (twisted D S a q)

/-- Multiplier taking old coordinates to new ones. -/
def transition (S' : Section A π) (q : Q) : Circle := phase D S (S'.repr q)

/-- Positive translation and inverse twisting on the base preserve the measure.
The forward twist is required to be measurable for the inverse operator. -/
def Invariant [MeasurableSpace Q] (ν : Measure Q) : Prop :=
  (∀ x : G, MeasurePreserving (π ∘ translated S x) ν ν) ∧
  MeasurePreserving (π ∘ (quotientAutomorphism Γ D.θ D.rational).symm ∘ S.repr) ν ν ∧
  Measurable (π ∘ (quotientAutomorphism Γ D.θ D.rational) ∘ S.repr)

/-- Measurability of the section and the evaluated coordinate suffices. -/
def MeasurableSection [MeasurableSpace (LeftQuotient Γ)] [MeasurableSpace Q] : Prop :=
  Measurable S.repr ∧ Measurable (fun y => (phase D S y : ℂ))

/-- A vector in section coordinates. -/
def Represents [MeasurableSpace Q] (ν : Measure Q) (φ : Functions Γ) (v : Lp ℂ 2 ν) : Prop :=
  TransformsBy Γ A D.χ φ ∧ restrict S φ =ᵐ[ν] (v : Q → ℂ)

/-- Surjective linear isometries on the actual complex Hilbert space. -/
abbrev UnitaryOp [MeasurableSpace Q] (ν : Measure Q) := Lp ℂ 2 ν ≃ₗᵢ[ℂ] Lp ℂ 2 ν

/-- Specification by almost-everywhere evaluation. The index `d` is kept
for comparison with the original pointwise formula. -/
def Realizes [MeasurableSpace Q] (ν : Measure Q) (R : G → UnitaryOp ν)
    (T : Γ → G → UnitaryOp ν) : Prop :=
  (∀ x v, (R x v : Q → ℂ) =ᵐ[ν] fun q =>
    (phase D S (translated S x q) : ℂ) * v (π (translated S x q))) ∧
  (∀ d a v, (T d a v : Q → ℂ) =ᵐ[ν] fun q =>
    (multiplier D S a q : ℂ) * v (π (twisted D S a q)))

end Langlands.Endoscopy.RationalPullback.Central
