import Langlands.Endoscopy.Rigid.Global.Localization
import Langlands.GroupScheme.GaloisPointRationalTower
import Langlands.GroupScheme.CentralIsogeny.BaseChange

/-! # Localization for geometric points of group schemes

The coefficient map in Kaletha, *Global rigid inner forms*, §3.6 is induced by
an embedding of algebraic closures. We identify its target with points of the
base change to the completion, as in the local rigid cohomology set.
-/

noncomputable section

namespace Langlands.Endoscopy.Rigid.Global

open NumberField Galois GroupScheme GroupScheme.GaloisPointComparison
open _root_.CategoryTheory _root_.AlgebraicGeometry
open scoped _root_.CategoryTheory.MonObj

universe u

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {F : Type u} [Field F] [NumberField F]
  (ιF : PlaceEmbeddings F (AlgebraicClosure F)) (v : Place F)
  (G : GroupScheme (Spec (CommRingCat.of F)))

/-- Extension of a geometric point along the chosen embedding at `v`, viewed
as a point on the pullback to the completion. -/
def localizePoint : G.affinePoints (CommAlgCat.of F (AlgebraicClosure F)) →*
    (baseChanged F (Completion v) G).affinePoints
      (CommAlgCat.of (Completion v) (AlgebraicClosure (Completion v))) :=
  (coefficientBaseChangeEquiv F (Completion v) (AlgebraicClosure (Completion v)) G).symm.toMonoidHom.comp
    (G.affinePointMap (CommAlgCat.ofHom (embedding ιF v)))

theorem localizePoint_eq (x) :
    coefficientBaseChangeEquiv F (Completion v) (AlgebraicClosure (Completion v)) G
      (localizePoint ιF v G x) = Lie.affineMap G (embedding ιF v) x :=
  MulEquiv.apply_symm_apply _ _

theorem localizePoint_smul (σ : Gal(AlgebraicClosure (Completion v)/Completion v)) (x) :
    localizePoint ιF v G (decomp ιF v σ • x) = σ • localizePoint ιF v G x := by
  apply (coefficientBaseChangeEquiv F (Completion v) (AlgebraicClosure (Completion v)) G).injective
  refine Eq.trans ?_ (coefficientBaseChangeEquiv_conjugate F (Completion v)
    (AlgebraicClosure (Completion v)) G σ (localizePoint ιF v G x)).symm
  rw [localizePoint_eq, localizePoint_eq]
  change Lie.affineMap G (embedding ιF v) (Lie.affineMap G (decomp ιF v σ).toAlgHom x) =
    Lie.affineMap G (σ.restrictScalars F).toAlgHom (Lie.affineMap G (embedding ιF v) x)
  rw [← Lie.affineMap_comp, ← Lie.affineMap_comp]
  have h : (embedding ιF v).comp (decomp ιF v σ).toAlgHom =
      (σ.restrictScalars F).toAlgHom.comp (embedding ιF v) := by
    exact AlgHom.ext (decompositionHom_apply (embedding ιF v) σ)
  rw [h]

variable {G} {Z : GroupScheme (Spec (CommRingCat.of F))} (z : Z ⟶ G)

/-- The coefficient homomorphism over the completion. -/
abbrev atCompletion := (GroupScheme.baseChange (baseMap F (Completion v))).map z

private theorem baseChange_target
    (x : (baseChanged F (Completion v) Z).affinePoints
      (CommAlgCat.of (Completion v) (AlgebraicClosure (Completion v)))) :
    coefficientBaseChangeEquiv F (Completion v) (AlgebraicClosure (Completion v)) G
      ((baseChanged F (Completion v) Z).affinePointsTarget (atCompletion v z)
        (CommAlgCat.of (Completion v) (AlgebraicClosure (Completion v))) x) =
    Z.affinePointsTarget z (CommAlgCat.of F (AlgebraicClosure (Completion v)))
      (coefficientBaseChangeEquiv F (Completion v) (AlgebraicClosure (Completion v)) Z x) := by
  apply Over.OverMorphism.ext
  simpa only [coefficientBaseChangeEquiv_left, affinePointsTarget_apply,
    baseChangePointsEquiv_left, Over.comp_left] using
    congrArg (fun y => y.left) (baseChangePointsEquiv_comp (baseMap F (Completion v)) z
      (Langlands.AlgebraicGeometry.PointTopology.ringTest (Completion v)
        (AlgebraicClosure (Completion v))) x)

theorem localizePoint_target (x) :
    localizePoint ιF v G (Z.affinePointsTarget z (CommAlgCat.of F (AlgebraicClosure F)) x) =
      (baseChanged F (Completion v) Z).affinePointsTarget (atCompletion v z)
        (CommAlgCat.of (Completion v) (AlgebraicClosure (Completion v))) (localizePoint ιF v Z x) := by
  apply (coefficientBaseChangeEquiv F (Completion v) (AlgebraicClosure (Completion v)) G).injective
  rw [localizePoint_eq, baseChange_target, localizePoint_eq]
  simp only [Lie.affineMap_apply, affinePointsTarget_apply, Category.assoc]

/-- Change of coefficients for the image of a group scheme homomorphism. -/
def schemeCoefficientMap : CoefficientMap ιF v (pointSubgroup (AlgebraicClosure F) z)
    (pointSubgroup (AlgebraicClosure (Completion v)) (atCompletion v z)) where
  map := localizePoint ιF v G
  map_smul := localizePoint_smul ιF v G
  map_mem := by
    rintro _ ⟨x, rfl⟩
    exact ⟨localizePoint ιF v Z x, (localizePoint_target ιF v z x).symm⟩

variable {ιF v} (E : PExtension ιF)

/-- Global rigid cohomology of `Z → G` on geometric points. -/
abbrev SchemeRigidH1 :=
  RigidH1 E (G.affinePoints (CommAlgCat.of F (AlgebraicClosure F)))
    (pointSubgroup (AlgebraicClosure F) z)

/-- Restriction to the rigid band for a central coefficient map. -/
def schemeRestriction {z : Z ⟶ G} (hz : IsCentral z) :
    SchemeRigidH1 z E → InvariantHom ιF (pointSubgroup (AlgebraicClosure F) z) :=
  restriction E (pointSubgroup_le_center hz)

variable {E} {W : UExtension (Completion v) (AlgebraicClosure (Completion v))}
  (L : LocalizingMap v E W)

/-- Localization on geometric points, valued in local rigid cohomology. -/
def schemeLocalization : SchemeRigidH1 z E → Rigid.SchemeRigidH1 W (atCompletion v z) :=
  localization L (schemeCoefficientMap ιF v z)

theorem schemeRestriction_localization {z : Z ⟶ G} (hz : IsCentral z) (x : SchemeRigidH1 z E) :
    Rigid.schemeRestriction W (hz.baseChange (baseMap F (Completion v))) (schemeLocalization z L x) =
      localizeInvariantHom (schemeCoefficientMap ιF v z) (schemeRestriction E hz x) :=
  restriction_localization L (schemeCoefficientMap ιF v z) (pointSubgroup_le_center hz)
    (pointSubgroup_le_center (hz.baseChange _)) (smul_mem_pointSubgroup _) x

end Langlands.Endoscopy.Rigid.Global
