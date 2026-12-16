import Langlands.Ngo.WeylAction
import Langlands.Ngo.Nonstandard.WeylComparison
import Langlands.Ngo.Nonstandard.TorusRealization

/-! # Paired Weyl monodromy and the character action of a centralizer torus -/

set_option autoImplicit false
noncomputable section

open CategoryTheory AlgebraicGeometry
open Langlands.GroupScheme Langlands.Endoscopy.Nonstandard

namespace Langlands.Ngo.Nonstandard

universe u

/-- Compatibility of the two conjugation actions and their semidirect products,
including the action on rational characters. -/
def WeylMonodromyStatement {A B : BasedDatum} (ψ : Isogeny A B)
    {D : Type*} [Group D] (a : D →* A.datum.Aut) (b : D →* B.datum.Aut)
    (e : A.datum.weylGroup ≃* B.datum.weylGroup) : Prop :=
  (∀ d, ψ.ActsTogether (a d) (b d)) → IntertwinesWeyl ψ e →
  (∀ d, (weylAction a d).trans e = e.trans (weylAction b d)) ∧
  ∃! E : A.datum.weylGroup ⋊[weylAction a] D ≃* B.datum.weylGroup ⋊[weylAction b] D,
    ∀ x, (E x).left = e x.left ∧ (E x).right = x.right ∧
      CompatibleSquare ψ ψ (weylLift a x).weightEquiv.toLinearMap
        (weylLift b (E x)).weightEquiv.toLinearMap

/-- The Galois action on the geometric characters, in an integral basis-free
identification, is induced by the indicated pointed monodromy homomorphism. -/
def HasWeylMonodromy {A : BasedDatum} {D : Type*} [Group D] (a : D →* A.datum.Aut)
    {F : Type u} [Field F] {T : CommGroupScheme (Spec (CommRingCat.of F))}
    (i : A.X ≃ₗ[ℤ] geometricCharacters T)
    (π : (SeparableClosure F ≃ₐ[F] SeparableClosure F) →* A.datum.weylGroup ⋊[weylAction a] D) : Prop :=
  ∀ σ, latticeAction i σ = (weylLift a (π σ)).weightEquiv.toLinearMap

/-- Matching the two components of pointed monodromy suffices for compatibility
of the rational character map with the actual Galois representations. -/
def MonodromyToriStatement {A B : BasedDatum} (ψ : Isogeny A B)
    {D : Type*} [Group D] (a : D →* A.datum.Aut) (b : D →* B.datum.Aut)
    (e : A.datum.weylGroup ≃* B.datum.weylGroup)
    {F : Type u} [Field F] {T U : CommGroupScheme (Spec (CommRingCat.of F))}
    (i : A.X ≃ₗ[ℤ] geometricCharacters T) (j : B.X ≃ₗ[ℤ] geometricCharacters U) : Prop :=
  (∀ d, ψ.ActsTogether (a d) (b d)) → IntertwinesWeyl ψ e →
  ∀ (π : (SeparableClosure F ≃ₐ[F] SeparableClosure F) →* A.datum.weylGroup ⋊[weylAction a] D)
    (ρ : (SeparableClosure F ≃ₐ[F] SeparableClosure F) →* B.datum.weylGroup ⋊[weylAction b] D),
    HasWeylMonodromy a i π → HasWeylMonodromy b j ρ →
    (∀ σ, (ρ σ).left = e (π σ).left ∧ (ρ σ).right = (π σ).right) → CompatibleTori ψ i j

end Langlands.Ngo.Nonstandard
