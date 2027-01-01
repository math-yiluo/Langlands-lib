import Langlands.Ngo.Hitchin.LatticeFreeness
import Langlands.Ngo.Hitchin.TorusChartBaseChangeProof

/-! # Base change of simultaneous local quotients and their kernel action -/

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme Langlands.Ngo.Counting
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Langlands.Ngo.Hitchin.DiscProduct

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

variable {S T : Scheme.{u}}

/-- An equivariant pair of étale surjections in which the kernel on the group
side acts simply transitively in each nonempty fibre on every test scheme. -/
structure OrbitReduction (G Q : GroupScheme S) (X Y : Over S) where
  action : SchemeAction G X
  residualAction : SchemeAction Q Y
  project : G ⟶ Q
  reduce : X ⟶ Y
  etale : Etale project.hom.hom.left
  surjective : Surjective project.hom.hom.left
  equivariant : IsActionMap action residualAction project reduce
  torsor : IsKernelTorsor action project reduce

namespace OrbitReduction

variable {G Q : GroupScheme S} {X Y : Over S} (D : OrbitReduction G Q X Y) (b : T ⟶ S)

private theorem kernel_iff {U : Over T} (g : U ⟶ ((baseChange b).obj G).X) :
    g ≫ ((baseChange b).map D.project).hom.hom = 1 ↔
      baseChangePointsEquiv b G U g ≫ D.project.hom.hom = 1 := by
  rw [← (baseChangePointsEquiv b Q U).injective.eq_iff, map_one]
  exact Iff.of_eq (congrArg (· = 1) (baseChangePointsEquiv_comp b D.project U g))

private theorem pull_equivariant :
    IsActionMap (Lie.pullAction b D.action) (Lie.pullAction b D.residualAction)
      ((baseChange b).map D.project) ((Over.pullback b).map D.reduce) := by
  intro U g x
  apply ((Over.mapPullbackAdj b).homEquiv U Y).symm.injective
  rw [Adjunction.homEquiv_naturality_right_symm, Lie.pullAction_apply,
    Lie.pullAction_apply, Adjunction.homEquiv_naturality_right_symm, D.equivariant]
  exact congrArg (fun t => D.residualAction.act t _)
    (baseChangePointsEquiv_comp b D.project U g).symm

private theorem pull_torsor :
    IsKernelTorsor (Lie.pullAction b D.action) ((baseChange b).map D.project)
      ((Over.pullback b).map D.reduce) := by
  have h := TorusChartBaseChangeProof.isPullback_pullback_map b D.reduce
  refine ⟨MorphismProperty.of_isPullback (P := @Etale) h D.torsor.1,
    MorphismProperty.of_isPullback (P := @Surjective) h D.torsor.2.1, ?_⟩
  intro U x
  let e := ((Over.mapPullbackAdj b).homEquiv U X).symm
  have ht := D.torsor.2.2 _ (e x)
  constructor
  · intro d hd
    rw [D.pull_equivariant b, hd, SchemeAction.act_one]
  intro z hz
  have he : e x ≫ D.reduce = e z ≫ D.reduce := by
    apply_fun ((Over.mapPullbackAdj b).homEquiv U Y).symm at hz
    rw [Adjunction.homEquiv_naturality_right_symm,
      Adjunction.homEquiv_naturality_right_symm] at hz
    exact hz
  obtain ⟨g, ⟨hg, hgz⟩, hu⟩ := ht.2 (e z) he
  refine ⟨(baseChangePointsEquiv b G U).symm g, ⟨(D.kernel_iff b _).mpr ?_, ?_⟩, ?_⟩
  · rw [MulEquiv.apply_symm_apply, hg]
  · apply e.injective
    dsimp only [e]
    rw [Lie.pullAction_apply, MulEquiv.apply_symm_apply]
    exact hgz
  · rintro d ⟨hd, rfl⟩
    apply (baseChangePointsEquiv b G U).injective
    rw [MulEquiv.apply_symm_apply]
    exact hu _ ⟨(D.kernel_iff b _).mp hd, (Lie.pullAction_apply b D.action d x).symm⟩

/-- Pull both groups, both spaces and the two quotient maps back along any
base morphism. The fibre condition uses arbitrary, possibly nonreduced tests. -/
def pull : OrbitReduction ((baseChange b).obj G) ((baseChange b).obj Q)
    ((Over.pullback b).obj X) ((Over.pullback b).obj Y) where
  action := Lie.pullAction b D.action
  residualAction := Lie.pullAction b D.residualAction
  project := (baseChange b).map D.project
  reduce := (Over.pullback b).map D.reduce
  etale := MorphismProperty.of_isPullback (P := @Etale)
    (TorusChartBaseChangeProof.isPullback_pullback_map b D.project.hom.hom) D.etale
  surjective := MorphismProperty.of_isPullback (P := @Surjective)
    (TorusChartBaseChangeProof.isPullback_pullback_map b D.project.hom.hom) D.surjective
  equivariant := D.pull_equivariant b
  torsor := D.pull_torsor b

end OrbitReduction

namespace LatticeReduction

open private quotientTorsor from Langlands.Ngo.Counting.LatticeTransitionProof

variable {k : Type u} [Field k] [Finite k]
  {G Q : CommGroupScheme (Spec (.of k))} {X Y : Over (Spec (.of k))}
  (D : LatticeReduction G Q X Y) [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType X.hom]

/-- Over a finite field the common lattice supplies the kernel torsor before
passage to the algebraic closure. -/
def toOrbitReduction (hc : HasQuasiCompactGeometricStabilizers k G D.action) :
    OrbitReduction G.toGrp Q.toGrp X Y where
  action := D.action
  residualAction := D.residualAction
  project := D.project
  reduce := D.reduce
  etale := D.projection_geometry.1
  surjective := D.projection_geometry.2
  equivariant _ := D.reduce_act
  torsor := quotientTorsor latticeOrbit D.groupQuotient hc D.orbitQuotient
    D.residualAction (fun _ => D.reduce_act)

end LatticeReduction
end Langlands.Ngo.Hitchin.DiscProduct
