import Langlands.GroupScheme.Loop.AdjointSpringer
import Langlands.GroupScheme.Loop.StabilizerConjugacy
import Langlands.GroupScheme.Loop.AdicOrbit

/-! # Adic comparison of affine Springer actions -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
universe u

open CategoryTheory AlgebraicGeometry
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Langlands.GroupScheme.Loop.SpringerDatum

open FppfTorsor FppfTorsor.TwistBaseChange ActionStabilizer AdicOrbit Langlands.GroupScheme.Lie

variable {k : CommRingCat.{u}}

section Specialization

variable (I : Ideal (PowerSeries k)) [IsAdicComplete I (PowerSeries k)]
    {S : Scheme.{u}} {G : GroupScheme S} {Z C : Over S}
    (b : SchemeAction G Z) {r : Spec (CommRingCat.of (PowerSeries k)) ⟶ S}
    (χ : Z ⟶ C) (ε : C ⟶ Z) (hχ : b.hom ≫ χ = snd G.X Z ≫ χ) (hε : ε ≫ χ = 𝟙 C)
    [Smooth (sectionOrbit b ε).left] [IsAffineHom (sectionOrbit b ε).left]
    (a : Over.mk r ⟶ C) (U : Z.left.Opens)
    (y : 𝟙_ _ ⟶ (specialize b r (a ≫ ε) U).V)
    (ha : y ≫ (Over.pullback r).map χ =
      (specialize b r (a ≫ ε) U).gamma ≫ (Over.pullback r).map χ)
    (hy : reduction I ≫ y.left = reduction I ≫ (specialize b r (a ≫ ε) U).gamma.left)

include hχ hε ha hy in
/-- An integral point with the prescribed invariant and reduction lies in
    the integral orbit of the specialized section. -/
theorem specialize_conjugator :
    ∃ g : 𝟙_ _ ⟶ ((baseChange r).obj G).X, g • (specialize b r (a ≫ ε) U).gamma = y := by
  let W := 𝟙_ (Over (Spec (CommRingCat.of (PowerSeries k))))
  let p := basePoint (Z := Over.mk r) W
  have hu : toUnit W = 𝟙 W := Subsingleton.elim _ _
  have h : point r Z W (specialize b r (a ≫ ε) U).gamma = (p ≫ a) ≫ ε := by
    have t := point_specialize (W := W) b (a ≫ ε) U
    rw [hu, Category.id_comp, ← Category.assoc] at t
    exact t
  have hz : point r Z W y ≫ χ = p ≫ a := by
    apply (specialize_section_iff b U χ ε hε a y).mp
    rw [hu, Category.id_comp, ha]
  have hr : reduction I ≫ (point r Z W y).left = reduction I ≫ ((p ≫ a) ≫ ε).left := by
    rw [← h]
    change reduction I ≫ y.left ≫ Limits.pullback.fst Z.hom r =
      reduction I ≫ (specialize b r (a ≫ ε) U).gamma.left ≫ Limits.pullback.fst Z.hom r
    rw [← Category.assoc, hy, Category.assoc]
  let t := conjugator I b χ ε hχ hε (p ≫ a) (point r Z W y) hz hr
  refine ⟨(baseChangePointsEquiv r G W).symm t, (point r Z W).injective ?_⟩
  rw [point_specialize_smul b (a ≫ ε) U, MulEquiv.apply_symm_apply, h]
  exact conjugator_act I b χ ε hχ hε (p ≫ a) (point r Z W y) hz hr

end Specialization

namespace Adjoint

variable {G J H : GroupScheme (Spec (CommRingCat.of (PowerSeries k)))} {D E : SpringerDatum G}
    {C C' : Over (Spec (CommRingCat.of (PowerSeries k)))}
    {χ : D.V ⟶ C} {χ' : E.V ⟶ C'} [IsSeparated C.hom] [IsSeparated C'.hom]
    (d : D.Adjoint) (d' : E.Adjoint)
    (F : D.CentralizerFamily J χ) (F' : E.CentralizerFamily H χ')
    [IsCommMonObj J.X] [IsCommMonObj H.X]
    [IsAffineHom J.X.hom] [IsAffineHom H.X.hom] [Smooth J.X.hom] [Smooth H.X.hom]
    [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
    [IsSeparated D.V.hom] [IsSeparated E.V.hom]

/-- Transport into the second stabilizer Lie algebra, together with membership
    in the first integral orbit, identifies the two Picard actions. -/
def actionIsoOfLift (ht : IsOrbitStabilizer F.hom D.gamma)
    (ht' : IsOrbitStabilizer F'.hom E.gamma) (y : 𝟙_ _ ⟶ D.V)
    (j : relativeKernel H (𝟙_ _)) (hj : j.val ≫ F'.hom.hom.hom = (d.chart.points _ y).val)
    (hg : ∃ g : 𝟙_ _ ⟶ G.X, g • D.gamma = y) :
    Picard.ActionIso (F.functorAction Set.univ) (F'.functorAction Set.univ) := by
  have hy := Conjugates.stabilizer_of_lie ht hg.choose_spec d.chart d'.centralizes ht' j hj
  exact d.actionIso F F' d' ht ht' (Conjugates.stabilizerIso_spec ht hy hg.choose_spec)

end Adjoint

end Langlands.GroupScheme.Loop.SpringerDatum
