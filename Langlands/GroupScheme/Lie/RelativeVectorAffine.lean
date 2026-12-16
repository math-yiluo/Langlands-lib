import Langlands.GroupScheme.Lie.RelativeVector
import Langlands.GroupScheme.Lie.VectorAction

/-! # Affine charts of the relative Lie scheme -/

noncomputable section
universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite

namespace Langlands.GroupScheme.Lie

/-- The canonical morphism from the spectrum of `A[ε]` to the split
thickening of `Spec A` by the integral dual numbers. -/
def affineThickeningMap (A : Type u) [CommRing A] :
    Spec (CommRingCat.of (DualNumber A)) ⟶ Spec (CommRingCat.of A) ⨯ dualSpec :=
  prod.lift (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.inlAlgHom A A A).toRingHom))
    (Spec.map (CommRingCat.ofHom (GeneralLinear.DualNumber.coefficientMap
      ((algebraMap ℤ A).comp (ULift.ringEquiv (R := ℤ)).toRingHom))))

variable {R : CommRingCat.{u}} {G : GroupScheme (Spec R)} [IsAffineHom G.X.hom]

/-- A comparison that evaluates to the original kernel element on every affine test. -/
def IsRelativeVectorChart (V : RelativeVector G) (e : vectorScheme G ≅ V.X) : Prop :=
  ∀ (A : Type u) [CommRing A] [Algebra R A] (x : Additive (lieKernel G A)),
    affineThickeningMap A ≫ (V.points _ (vectorPoints G A x ≫ e.hom)).val.left =
      x.toMul.val.left

/-- Over an affine base, every affine group scheme has a relative Lie scheme.
Every such model is canonically isomorphic to the symmetric algebra model,
compatibly with the adjoint action on all scheme tests. -/
def RelativeVectorAffineStatement : Prop :=
  (∀ (A : Type u) [CommRing A], IsIso (affineThickeningMap A)) ∧
  ∀ {R : CommRingCat.{u}} (G : GroupScheme (Spec R)) [IsAffineHom G.X.hom],
    Nonempty (RelativeVector G) ∧
    ∀ V : RelativeVector G, ∃ e : vectorScheme G ≅ V.X,
      IsRelativeVectorChart V e ∧
      (∀ e', IsRelativeVectorChart V e' → e' = e) ∧
      ∀ (a : SchemeAction G (vectorScheme G)), RepresentsAdjoint G a →
        ∀ (T : Over (Spec R)) (g : T ⟶ G.X) (x : T ⟶ vectorScheme G),
          a.act g x ≫ e.hom = V.adjointAction.act g (x ≫ e.hom)

end Langlands.GroupScheme.Lie
