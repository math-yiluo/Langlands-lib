import Langlands.Stabilization.Descent.TorusParameter
import Mathlib.Algebra.Exact.Basic

/-! # The two parameter sums for a fixed endoscopic Levi datum -/

namespace Langlands.Stabilization.Descent

open Coefficient Endoscopy.Data Endoscopy.Parameter Multiplicative Representation

/-- Representatives over a set of twisted conjugacy parameters in MW VI.6.5.
The relative characters, their inclusion in the Levi characters and their
twist are common to the whole family. The ambient central models may vary. -/
structure LeviParameterFamily {W : Type*} [Group W] [TopologicalSpace W]
    {F : Type} [Field F] [NumberField F] {L R : TwistedMatrixLGroup W}
    {a : W → ComplexGL L.n} {b : W → ComplexGL R.n} {E : EndoscopicDatum R b}
    (B : GlobalData F E) {X : Type} [AddCommGroup X]
    (ρ : Representation ℤ Gal(AlgebraicClosure F/F) X) (i : X →ₗ[ℤ] B.G.M)
    (θ : Coinvariants ρ ≃ₗ[ℤ] Coinvariants ρ)
    (S : Set ((Multiplicative (Coinvariants ρ) →* ℂˣ) ⧸ (torusDifference θ).range))
    (D : S → EndoscopicDatum L a) where
  A : ∀ y, GlobalData F (D y)
  finiteAut : ∀ y, barredAutOrder (D y) ≠ 0
  ι : ComplexGL R.n →* ComplexGL L.n
  s₀ : ComplexGL L.n
  z : S → center R.toMatrixLGroup
  fixed : ∀ y, (z y).val ∈ fixedG R
  commutes : ∀ y, Commute s₀ (ι (z y).val)
  representative : ∀ y, (D y).s = ι (z y).val * s₀
  parameter : ∀ y, ∃ t : torusFixed θ, torusParameter θ t = y.val ∧
    ∀ x, t.val (ofAdd (Coinvariants.mk ρ x)) = B.G.eval (z y) (ofAdd (i x))
  ambient : ∀ u : center R.toMatrixLGroup, ι u.val ∈ fixedG L →
    ∀ x, B.G.eval u (ofAdd (i x)) = 1
  lifts : ∀ y (w : W), ∃ g ∈ (D y).group, g.2 = w ∧
    ∀ u ∈ fixedG R, Commute g.1 (ι u)
  p : ∀ y, B.G.M →ₗ[ℤ] (A y).G.M
  exact : ∀ y, Function.Exact i (p y)
  surjective : ∀ y, Function.Surjective (p y)
  equivariant : ∀ y g m, p y (B.G.ρ g m) = (A y).G.ρ g (p y m)
  descends : ∀ y m, (A y).G.splitMap (p y (B.pull m)) =
    (A y).θ ((A y).G.splitMap (p y m))

/-- MW VI.6.5, change from the primed sum (2) to the fixed-point sum (3)
inside a fixed Levi summand. -/
def LeviParameterSumStatement : Prop :=
  ∀ {W : Type*} [Group W] [TopologicalSpace W] {F : Type} [Field F] [NumberField F]
    {L R : TwistedMatrixLGroup W} {a : W → ComplexGL L.n} {b : W → ComplexGL R.n}
    {E : EndoscopicDatum R b} (B : GlobalData F E)
    {X I : Type} [AddCommGroup X] [Finite I]
    (ρ : Representation ℤ Gal(AlgebraicClosure F/F) X) (e : Module.Basis I ℤ X)
    (i : X →ₗ[ℤ] B.G.M), Function.Injective i →
    (∀ g x, i (ρ g x) = B.G.ρ g (i x)) → (∀ g j, ∃ k, ρ g (e j) = e k) →
    ∀ θ : Coinvariants ρ ≃ₗ[ℤ] Coinvariants ρ,
    (∀ x y, θ (Coinvariants.mk ρ x) = Coinvariants.mk ρ y →
      B.θ (B.G.splitMap (i x)) = B.G.splitMap (i y)) →
    ∀ (S : Set ((Multiplicative (Coinvariants ρ) →* ℂˣ) ⧸ (torusDifference θ).range))
      (D : S → EndoscopicDatum L a) (c : LeviParameterFamily B ρ i θ S D),
    let π := torusParameter θ
    S.Finite ∧ (π ⁻¹' S).Finite ∧
    (∀ y, iPrimeLevi (c.A y) B = quotientDet ℚ θ * iLevi (D y) E) ∧
    ∀ f : S → ℂ,
      ∑ᶠ y : S, (iPrimeLevi (c.A y) B : ℂ) * f y =
        ∑ᶠ x : ↥(π ⁻¹' S), (iLevi (D ⟨π x.val, x.property⟩) E : ℂ) * f ⟨π x.val, x.property⟩

end Langlands.Stabilization.Descent
