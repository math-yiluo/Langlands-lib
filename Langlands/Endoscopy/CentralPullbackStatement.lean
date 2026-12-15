import Langlands.Endoscopy.CentralPullback

/-! # Unitary rational pullback on the central quotient

Section form of the action in Mœglin–Waldspurger, vol. 2, X.5.1, pp. 1203–1204.
-/

noncomputable section

namespace Langlands.Endoscopy.RationalPullback.Central

open MeasureTheory Langlands.QuotientIntegration Langlands.TraceFormula

universe u

/-- Actual functions in section coordinates and passage to `L²` classes. -/
def CoordinatesStatement : Prop :=
  ∀ {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {Γ A : Subgroup G} (D : Datum Γ A) {Q : Type u} {π : LeftQuotient Γ → Q}
    (S : Section A π),
    (∀ φ : Functions Γ, TransformsBy Γ A D.χ φ →
      extend D S (restrict S φ) = onQuotient Γ φ) ∧
    (∀ f : Q → ℂ, ∃! φ : Functions Γ,
      TransformsBy Γ A D.χ φ ∧ restrict S φ = f) ∧
    (∀ [MeasurableSpace Q] (ν : Measure Q),
      (∀ φ : Functions Γ, (∃! v : Lp ℂ 2 ν, Represents D S ν φ v) ↔
        TransformsBy Γ A D.χ φ ∧ MemLp (restrict S φ) 2 ν) ∧
      ∀ v : Lp ℂ 2 ν, ∃ φ : Functions Γ, Represents D S ν φ v)

/-- Unitarity, the action on representatives, right action laws, independence
of the rational element and twisted two-sided covariance. -/
def ActionStatement : Prop :=
  ∀ {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {Γ A : Subgroup G} (D : Datum Γ A) [MeasurableSpace (LeftQuotient Γ)]
    [BorelSpace (LeftQuotient Γ)] {Q : Type u} [MeasurableSpace Q]
    {π : LeftQuotient Γ → Q} (S : Section A π) (ν : Measure Q),
    Continuous D.ω → Measurable π → MeasurableSection D S → Invariant D S ν →
    (∃ R T, Realizes D S ν R T) ∧
    ∀ R T, Realizes D S ν R T →
      (∀ φ v, Represents D S ν φ v →
        (∀ x, Represents D S ν (rightAction Γ x φ) (R x v)) ∧
        ∀ d a, Represents D S ν
          (action Γ D.θ.toMulEquiv D.rational D.ω D.trivial d a φ) (T d a v)) ∧
      (∀ v, R 1 v = v) ∧
      (∀ x y v, R (x * y) v = R x (R y v)) ∧
      (∀ (z : A) v, R z.val v = (D.χ z : ℂ) • v) ∧
      (∀ d e a, T d a = T e a) ∧
      ∀ d a x y v, T d (x * a * D.θ y) v = (D.ω y : ℂ) • R x (T d a (R y v))

/-- Changing the section over a fixed projection and measure. -/
def ChangeStatement : Prop :=
  ∀ {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {Γ A : Subgroup G} (D : Datum Γ A) [MeasurableSpace (LeftQuotient Γ)]
    [BorelSpace (LeftQuotient Γ)] {Q : Type u} [MeasurableSpace Q]
    {π : LeftQuotient Γ → Q} (S S' : Section A π) (ν : Measure Q),
    Continuous D.ω → Measurable π → MeasurableSection D S → MeasurableSection D S' →
    Invariant D S ν →
    let b := transition D S S'
    Invariant D S' ν ∧
    (∀ φ : Functions Γ, TransformsBy Γ A D.χ φ →
      (∀ q, restrict S' φ q = (b q : ℂ) * restrict S φ q) ∧
      (MemLp (restrict S' φ) 2 ν ↔ MemLp (restrict S φ) 2 ν)) ∧
    (∀ a q, π (twisted D S' a q) = π (twisted D S a q) ∧
      multiplier D S' a q * b (π (twisted D S a q)) = b q * multiplier D S a q) ∧
    ∃ U : UnitaryOp ν,
      (∀ v, (U v : Q → ℂ) =ᵐ[ν] fun q => (b q : ℂ) * v q) ∧
      (∀ φ v, Represents D S ν φ v ↔ Represents D S' ν φ (U v)) ∧
      ∀ R T R' T', Realizes D S ν R T → Realizes D S' ν R' T' →
        (∀ x v, U (R x v) = R' x (U v)) ∧ (∀ d a v, U (T d a v) = T' d a (U v))

/-- The identity section for the trivial central subgroup. -/
def identitySection {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (Γ : Subgroup G) : Section (⊥ : Subgroup G) (id : LeftQuotient Γ → LeftQuotient Γ) where
  repr := id
  coord _ := 1
  proj_repr _ := rfl
  invariant z y := by
    change rightTranslate Γ z.val y = y
    rw [show z.val = 1 from z.property, rightTranslate_one]
  factor y := rightTranslate_one Γ y

/-- When the central group is trivial, identify the operators themselves with
those of the rational quotient comparison. -/
def TrivialStatement : Prop :=
  ∀ {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {Γ : Subgroup G} (D : Datum Γ ⊥) [MeasurableSpace (LeftQuotient Γ)]
    (ν : Measure (LeftQuotient Γ))
    (hR : ∀ x : G, MeasurePreserving (rightTranslate Γ x) ν ν)
    (hI : MeasurePreserving (quotientAutomorphism Γ D.θ D.rational).symm ν ν),
    let S := identitySection Γ
    let R₀ := quotientRightRegular Γ ν hR
    let I := twistOperator Γ D.θ D.rational ν hI
    (∀ φ v, Represents D S ν φ v ↔ onQuotient Γ φ =ᵐ[ν] (v : LeftQuotient Γ → ℂ)) ∧
    ∀ R T, Realizes D S ν R T →
      (∀ x v, R x v = R₀ x v) ∧
      (D.ω = 1 → ∀ d a v, T d a v = R₀ a (I v)) ∧
      (∀ [BorelSpace (LeftQuotient Γ)] (hc : Continuous D.ω) d a v,
        T d a v = R₀ a (I (quotientCharacterMultiplier Γ D.ω D.trivial ν hc v)))

/-- Section coordinates, the unitary action and its comparisons. -/
def CentralPullbackStatement : Prop :=
  CoordinatesStatement.{u} ∧ ActionStatement.{u} ∧ ChangeStatement.{u} ∧ TrivialStatement.{u}

end Langlands.Endoscopy.RationalPullback.Central
