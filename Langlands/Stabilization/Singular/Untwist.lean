import Langlands.Stabilization.Singular.OrbitKernels

/-! # Ordinary adelic cocycles in the centralizer of the adelic element -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj TensorProduct

namespace Langlands.Stabilization.Singular

open GroupScheme Global Elliptic Endoscopy

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {F : Type} [Field F] [NumberField F]
  {A G : GroupScheme (Spec (CommRingCat.of F))}

local notation "Ω" => AlgebraicClosure F
local notation "Γ" => Gal(AlgebraicClosure F/F)
local notation "B" => (AlgebraicClosure F ⊗[F] Adeles F)

/-- The ordinary cocycle condition over the geometric adeles. -/
def IsGeometricAdelicCocycle (b : Γ → OverAdeles F A) : Prop :=
  IsLocallyConstant b ∧ ∀ σ τ, b (σ * τ) = b σ * TensorGaloisPoint.conjugate F Ω (Adeles F) A σ (b τ)

/-- Apply a group morphism to every value of a geometric adelic cochain. -/
def adelicPush (a : A ⟶ G) (b : Γ → OverAdeles F A) (σ : Γ) : OverAdeles F G :=
  A.affinePointsTarget a (CommAlgCat.of F B) (b σ)

/-- An ordinary cocycle whose image centralizes the given adelic element. -/
def IsCentralizingCocycle (a : A ⟶ G) (γA : AdelicGroupPoints F G) (b : Γ → OverAdeles F A) : Prop :=
  let x := TensorGaloisPoint.extend F Ω (Adeles F) G γA
  IsGeometricAdelicCocycle b ∧ ∀ σ, adelicPush a b σ * x * (adelicPush a b σ)⁻¹ = x

/-- Conjugation by the inverse transporter identifies the twisted and ordinary cocycles,
and the ordinary cocycle maps to the full adelic centralizer. -/
def UntwistStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    (r : SemisimpleDatum F G) (γA : AdelicGroupPoints F G)
    (c : TransporterChart r.d r.geometricPoint r.I) (g : OverAdeles F r.D) z,
    c.IsRepresentative γA g z →
    (∀ b, IsTwistedAdelicCocycle z b ↔ IsCentralizingCocycle r.d γA (r.untwist c g b)) ∧
    ∀ a, IsCentralizingCocycle r.d γA a →
      IsCentralizingCocycle (𝟙 G) γA (adelicPush r.d a) ∧
      ∃! b, IsTwistedAdelicCocycle z b ∧ r.untwist c g b = a

end Langlands.Stabilization.Singular
