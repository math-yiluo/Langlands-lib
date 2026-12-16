import Langlands.GroupScheme.Lie.VectorScheme
import Langlands.GroupScheme.Lie.Adjoint
import Langlands.GroupScheme.Multiplicative
import Langlands.GroupScheme.SchemeAction

/-! # Commuting left actions on the affine Lie scheme -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Opposite

namespace Langlands.GroupScheme.Lie

variable {R : CommRingCat.{u}} (G : GroupScheme (Spec R)) [IsAffineHom G.X.hom]

/-- The affine point formula for an algebraic realization of the adjoint representation. -/
def RepresentsAdjoint (a : SchemeAction G (vectorScheme G)) : Prop :=
  ∀ (A : Type u) [CommRing A] [Algebra R A] (g : AffinePoints G A)
    (x : Additive (lieKernel G A)),
    a.act g (vectorPoints G A x) = vectorPoints G A (G.adjoint A g x)

/-- Homotheties by units of every test algebra. -/
def RepresentsDilation (d : SchemeAction (Gm (Spec R)).toGrp (vectorScheme G)) : Prop :=
  ∀ (A : Type u) [CommRing A] [Algebra R A] (t : AffinePoints (Gm (Spec R)).toGrp A)
    (x : Additive (lieKernel G A)),
    d.act t (vectorPoints G A x) = vectorPoints G A
      ((Gm.affinePointsEquiv (R := CommRingCat.of A)
        ((algSpec R).obj (op (CommAlgCat.of R A))).hom t : Aˣ).val • x)

/-- The adjoint and dilation actions with their affine formulas and all-test commutation. -/
structure VectorActions where
  adjointAction : SchemeAction G (vectorScheme G)
  dilationAction : SchemeAction (Gm (Spec R)).toGrp (vectorScheme G)
  adjoint_spec : RepresentsAdjoint G adjointAction
  dilation_spec : RepresentsDilation G dilationAction
  commute : ∀ {T : Over (Spec R)} (g : T ⟶ G.X) (t : T ⟶ (Gm (Spec R)).X)
    (x : T ⟶ vectorScheme G),
    adjointAction.act g (dilationAction.act t x) = dilationAction.act t (adjointAction.act g x)

/-- Algebraicity of conjugation on the kernel and scalar dilations, including
compatibility of conjugation with every scalar on affine points. -/
def VectorActionStatement : Prop :=
  ∀ {R : CommRingCat.{u}} (G : GroupScheme (Spec R)) [IsAffineHom G.X.hom],
    ∃ a : VectorActions G,
      ∀ (A : Type u) [CommRing A] [Algebra R A] (g : AffinePoints G A)
        (c : A) (x : Additive (lieKernel G A)),
        a.adjointAction.act g (vectorPoints G A (c • x)) =
          vectorPoints G A (c • G.adjoint A g x)

end Langlands.GroupScheme.Lie
