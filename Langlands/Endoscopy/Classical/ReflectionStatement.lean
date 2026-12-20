import Langlands.Endoscopy.Classical.ReflectionAsai
import Langlands.Endoscopy.Classical.ReflectionSquare
import Langlands.Endoscopy.Classical.ReflectionFactors

/-! # Equivariant decomposition for the maximal classical reflection -/

noncomputable section
namespace Langlands.Endoscopy.ClassicalReflection.Tower
open Matrix Parameter Parameter.LocalKind Parameter.UnitaryExtension Representation
open Langlands.LocalFactor CommonClosure CommonClosureSpectral NonabelianSystem.DeligneHenniart
open CoTempered.MainDiagram GenericIntertwining

universe u

/-- The first factor is induced over the whole Langlands group. -/
def SplitsAs {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : Extension F}
    {k n d : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ (base F × SL₂) V)
    (X : LRep nonarchimedean (weilSubgroup F E) k)
    (Y : LRep nonarchimedean (weilSubgroup F E) n)
    (R : LRep nonarchimedean (base F) d) : Prop :=
  ∃ e : V ≃ₗ[ℂ] sections X Y × (Fin d → ℂ), ∀ x v,
    e (ρ x v) = (coind (langlands F E).subtype (rectangular X Y) x (e v).1,
      (R.val x).val *ᵥ (e v).2)

/-- The standard parameter includes the discriminant action. -/
def IsometryGrades : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {k n : ℕ}
    (X : LRep nonarchimedean (base F) k) (Y : LRep nonarchimedean (base F) n)
    (q : Form (Fin n)) (η : (base F × SL₂) →* ℂˣ)
    (hi : ∀ x, (Y.val x).valᵀ * q.H.val * (Y.val x).val = q.H.val)
    (hd : ∀ x, (Y.val x).val.det = (η x).val)
    (s : (Sq (Fin k))ˣ) (U : Submodule ℂ (Sq (Fin n)))
    (hU : ∀ x D, D ∈ U → residualAd (Y.val x) D ∈ U),
    let b : Form.Standard _ q η := ⟨Y.val, hi, hd⟩
    SplitsAs (b.dualRep X.val s U hU) X Y (squareL (-q.ε) X)

/-- The section in the unitary L-group restricts to the given residual parameter. -/
def UnitaryGrades : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : Extension F} {k n : ℕ}
    (h : Module.finrank F.Carrier E.field = 2) (w : base F) (hw : w ∉ sub F E)
    (X : LRep nonarchimedean (weilSubgroup F E) k)
    (Y : LRep nonarchimedean (weilSubgroup F E) n)
    (s : Section (langlands F E) ((index_langlands F E).trans h) n),
    s.restrict = Y.val.comp (project F E) →
    let l : Lift (langlands F E) := ⟨(index_langlands F E).trans h,(w,1),hw⟩
    let a := Unitary.ofSection l (X.val.comp (project F E)) s
    ∀ (v : Exchange (Fin k)) (U : Submodule ℂ (Sq (Fin n)))
      (hm : ∀ x D, D ∈ U → residualAd (a.m x) D ∈ U)
      (hθ : ∀ D ∈ U, Unitary.residualTheta (Unitary.pinned n) D ∈ U),
      SplitsAs (a.dualRep v U hm hθ) X Y (asaiL n h w hw X)

/-- Root indexing, invariance under refinement, and the two distinct constants. -/
def ReflectionConstants : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {f : Family} {k r d : ℕ}
    {ψ : AdditiveCharacter F (baseExtension F)} (μ : SelfDualMeasure F (baseExtension F) ψ)
    (D : Splitting f ψ) (S T : Set (Internal f k r)),
    D.fields μ S = D.fields μ T ∧
    weylLambda μ (D.fields μ S) = fieldLambda μ D.field.measure ^ exponent f k r ∧
    ∀ (B : LRep nonarchimedean (weilSubgroup F (inducing μ D).K) k)
      (C : LRep nonarchimedean (weilSubgroup F (inducing μ D).K) (f.residual r))
      (R : LRep nonarchimedean (base F) d)
      (hb : Regular (grade B C)) (hc : Regular (second R)),
      let M := sourceMaximal μ D S R B C hb hc
      M.lambda₀ = fieldLambda μ (inducing μ D).measure ^
        GradedPair.dimension F (inducing μ D).K (grade B C) ∧
      M.weyl = fieldLambda μ D.field.measure ^ exponent f k r ∧
      ∀ (v : ℂ) (hv : v ≠ 0) (z : ℂ),
        (M.step v hv).coefficient z =
          ((M.lambda₀ / M.weyl : ℂˣ) : ℂ) * gamma (inducing μ D).measure (grade B C) (v*z) *
            gamma μ (second R) (v*z)

/-- Both classical quotient actions and the normalization data for their grades. -/
def ReflectionStatement : Prop :=
  IsometryGrades.{u} ∧ UnitaryGrades.{u} ∧ ReflectionConstants.{u}

end Langlands.Endoscopy.ClassicalReflection.Tower
