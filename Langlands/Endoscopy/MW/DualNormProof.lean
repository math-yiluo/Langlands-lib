import Langlands.Endoscopy.MW.DualNorm

/-! # Transposing the dual torus map -/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open Langlands.GroupScheme.SplitExistence.ChevalleyData
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.MW
open Nonstandard Ngo LocalDuality
set_option backward.isDefEq.respectTransparency false

namespace DualNorm
variable (D E : BasedDatum.{0,0,0}) (j : torus E ⟶ torus D)

private theorem cochar (x : E.X) :
    cocharEquiv ℂ D.datum.flip (push D E j x) = cocharEquiv ℂ E.datum.flip x ≫ j :=
  LinearEquiv.apply_symm_apply _ _

private theorem char (y : D.Y) : charOf ℂ (pull D E j y) = j ≫ charOf ℂ y := by
  rw [← charEquiv_apply, ← charEquiv_apply]
  exact AddEquiv.apply_symm_apply _ _

private theorem pairing (x : E.X) (y : D.Y) :
    D.datum.toLinearMap (push D E j x) y = E.datum.toLinearMap x (pull D E j y) := by
  change D.datum.flip.toLinearMap y (push D E j x) = E.datum.flip.toLinearMap (pull D E j y) x
  rw [← latticePairing_charOf_cocharEquiv ℂ, ← latticePairing_charOf_cocharEquiv ℂ,
    cochar, char, latticePairing_apply, latticePairing_apply, Category.assoc]

private theorem sections (t : DualTorus E) :
    dualTorusSections E t ≫ (CommGroupScheme.groupHom j).hom.hom =
      dualTorusSections D (t.comp (pull D E j).toMultiplicative) := by
  apply (torusPointsEquiv (X := D.Y) ℂ _).injective
  apply MonoidHom.ext
  intro y
  have h := congrArg (fun m => (CommGroupScheme.groupHom m).hom.hom) (char D E j y.toAdd).symm
  change (CommGroupScheme.groupHom j).hom.hom ≫
    (CommGroupScheme.groupHom (charOf ℂ y.toAdd)).hom.hom = _ at h
  refine (gmPoints_charOf ℂ y.toAdd _ (dualTorusSections E t ≫
    (CommGroupScheme.groupHom j).hom.hom)).symm.trans ?_
  erw [Category.assoc, h, gmPoints_charOf]
  simp only [dualTorusSections, MulEquiv.trans_apply]
  erw [MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply]
  rfl

private theorem transpose {k : Type} [Field k]
    {G H : GroupScheme (Spec (CommRingCat.of k))}
    [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
    (P : SplitPinning G) (Q : SplitPinning H) (ξ : P.torus ⟶ Q.torus)
    (f : characterLattice Q.torus →+ characterLattice P.torus)
    (g : cocharacterLattice P.torus →+ cocharacterLattice Q.torus)
    (h : ∀ x y, P.rootDatum.toLinearMap (f x) y = Q.rootDatum.toLinearMap x (g y))
    (hf : ∀ x, ξ ≫ x = f x) (y : cocharacterLattice P.torus) : g y = y ≫ ξ := by
  apply Q.rootDatum.flip.toPerfPair.injective
  apply LinearMap.ext
  intro x
  change Q.rootDatum.toLinearMap x (g y) = Q.rootDatum.toLinearMap x (y ≫ ξ)
  rw [← h, ← hf, P.isRootDatum.1, Q.isRootDatum.1, latticePairing_apply,
    latticePairing_apply, Category.assoc]

end DualNorm
open DualNorm

/-- The integral character and cocharacter identities determine the action on dual points. -/
theorem dualNorm : DualNormStatement := by
  constructor
  · intro D E j
    refine ⟨cochar D E j, ?_, char D E j, pairing D E j, sections D E j⟩
    intro hj x x' h
    apply (cocharEquiv ℂ E.datum.flip).injective
    apply (cancel_mono j).mp
    rw [← cochar, ← cochar, h]
  · intro F k _ _ _ G H _ _ d d' j ξ hf
    have hg := transpose d.toSplitPinning d'.toSplitPinning ξ
      (push (pinningDatum d) (pinningDatum d') j) (pull (pinningDatum d) (pinningDatum d') j)
      (pairing (pinningDatum d) (pinningDatum d') j) hf
    refine ⟨hg, fun t => ?_⟩
    refine (sections (pinningDatum d) (pinningDatum d') j t).trans ?_
    apply congrArg (dualTorusSections (pinningDatum d))
    apply MonoidHom.ext
    intro y
    exact congrArg (fun z => t (Multiplicative.ofAdd z)) (hg y.toAdd)

end Langlands.Endoscopy.MW
