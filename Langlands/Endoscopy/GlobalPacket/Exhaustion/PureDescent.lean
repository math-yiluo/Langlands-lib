import Langlands.Stabilization.StandardModel.FibreDescent

/-! # Descent from complementary product tests -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4600000
set_option maxRecDepth 6000
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical
open Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.Stabilization.Global Langlands.Stabilization.StandardModel
open Langlands.Endoscopy.Generic Langlands.Endoscopy.Data Langlands.Endoscopy.Parameter

namespace Langlands.Endoscopy.GlobalPacket.Exhaustion
open Langlands.Stabilization.Coefficient FibreComparison
universe u v i

namespace PureDescent
variable {F : Type} [Field F] [NumberField F] {Z : HeckeStage F}
    {σ : HeckeData.Symmetries F Z.G} {W : Type u} [Group W] {L : MatrixLGroup W}
    {P : Type v} [Group P] {ψ : ParameterImage L P} {p : FinitePlace F}
    (X : ComponentForms ψ Z.D σ p) {J : Type i}
    [TopologicalSpace ↥(Z.D.awayTests σ (.inr p))] (a : J → Z.D.awayTests σ (.inr p))

/-- Product values on the displayed complementary tests and continuity in
that variable, for each distinguished local test. -/
def Product (A : Z.D.symmetric σ →ₗ[ℂ] ℂ) (l : Z.D.localTests σ (.inr p) →ₗ[ℂ] ℂ)
    (b : Z.D.awayTests σ (.inr p) →ₗ[ℂ] ℂ) : Prop :=
  ∀ f, Continuous (fun g => A (Z.D.prodAt σ (.inr p) X.split f g)) ∧
    ∀ j, A (Z.D.prodAt σ (.inr p) X.split f (a j)) = l f * b (a j)

variable (T : Fibres X) (x : ψ.Components)

/-- A single regular term when there is one. -/
def Operator : Prop :=
  FibreDescent.AtMostOneRegular (T.weyl x) ∧ ((∃ j, ((T.weyl x).action j - 1).det ≠ 0) →
    ∃ j, ((T.weyl x).action j - 1).det ≠ 0 ∧ ∃ A : Z.D.symmetric σ →ₗ[ℂ] ℂ,
      T.op x j = A ∧ Product (Z := Z) X a A (X.opHere x) (X.opAway x))

/-- The geometry and induction of `FibreDescent.Endoscopic`, with the
product tested on the given family only at the based representative. -/
structure Endoscopic where
  base : BasedTorus X.barred.group
  s : ComplexGL X.barred.m
  component : s ∈ X.barred.component (ψ.barredEquiv X.barred x)
  normalizes : s ∈ Subgroup.normalizer (base.T : Set _)
  finiteOrder : ∃ m : ℕ, 0 < m ∧ ∀ t ∈ base.T, s ^ m * t = t * s ^ m
  based : ∀ r ∈ T.reps x, ∃ g ∈ neutral X.barred.group, ∃ t ∈ base.T, g * r * g⁻¹ = t * s
  b : ComplexGL X.barred.m → Z.D.symmetric σ →ₗ[ℂ] ℂ
  iso : ∀ g ∈ neutral X.barred.group, ∀ y, b (g * y * g⁻¹) = b y
  translated : ∀ r ∈ T.reps x, T.endo x r = b ((X.barred.proj ψ.distinguished).val * r)
  levi : FibreDescent.Levi Z σ base.T s (X.barred.proj ψ.distinguished).val b
  product : Product (Z := Z) X a (b ((X.barred.proj ψ.distinguished).val * s))
    (X.endoHere (ψ.s * x)) (X.endoAway (ψ.s * x))

end PureDescent

/-- Independent descent of both forms from product tests with a common
family of complementary factors. -/
def PureDescentStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {Z : HeckeStage F}
    {σ : HeckeData.Symmetries F Z.G} {W : Type u} [Group W] {L : MatrixLGroup W}
    {P : Type v} [Group P] {ψ : ParameterImage L P} {p : FinitePlace F}
    (X : ComponentForms ψ Z.D σ p) {J : Type i}
    [TopologicalSpace ↥(Z.D.awayTests σ (.inr p))] (a : J → Z.D.awayTests σ (.inr p)),
    Dense (Submodule.span ℂ (Set.range a) : Set ↥(Z.D.awayTests σ (.inr p))) →
    (∀ x, Continuous (X.opAway x)) → (∀ x, Continuous (X.endoAway x)) →
    ∀ T : Fibres X, (∀ x, PureDescent.Operator (Z := Z) X a T x) →
    (∀ x, (T.reps x).Nonempty → Nonempty (PureDescent.Endoscopic (Z := Z) X a T x)) →
    ∀ hs : FinitePlaceProductStatement, Descends X hs T

end Langlands.Endoscopy.GlobalPacket.Exhaustion
