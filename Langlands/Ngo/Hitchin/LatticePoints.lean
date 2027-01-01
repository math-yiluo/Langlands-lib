import Langlands.Ngo.Hitchin.LatticeReduction
import Langlands.Ngo.Hitchin.RigidifiedResidual
import Langlands.GroupScheme.FieldSeparatedProof
import Langlands.GroupScheme.SchemeActionRationalPoints

/-! # Local quotient coordinates from the represented lattice quotients -/

noncomputable section
universe u v w
open CategoryTheory AlgebraicGeometry
open Langlands.GroupScheme
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Langlands.Ngo.Hitchin.DiscProduct.LatticeReduction

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000

variable {K : Type u} [Field K] [IsAlgClosed K]
local notation "S" => Spec (CommRingCat.of K)
local notation "pt" => Over.mk (𝟙 S)

variable {G Q : CommGroupScheme (Spec (CommRingCat.of K))}
  {X Y : Over (Spec (CommRingCat.of K))} (D : LatticeReduction G Q X Y)

/-- Vanishing on the rational lattice suffices for descent to the quotient scheme. -/
theorem kills_lattice {E : GroupScheme S} (f : G.toGrp ⟶ E)
    (hf : ∀ d : pt ⟶ D.lattice.D.X, (d ≫ D.lattice.incl.hom.hom) ≫ f.hom.hom = 1) :
    D.lattice.incl.hom.hom ≫ f.hom.hom = 1 := by
  have : Etale D.lattice.D.X.hom := D.lattice.étale
  have : IsReduced D.lattice.D.X.left :=
    Langlands.AlgebraicGeometry.SmoothReducedProof.isReduced_of_smooth_over_field K _
      D.lattice.D.X.hom
  have : IsSeparated E.X.hom := fieldSeparated K E
  apply hom_ext_rationalPoints
  intro d
  rw [← Category.assoc, hf, MonObj.comp_one]

variable {k : Type u} [Field k] {C : Over (Spec (.of k))} {B : Over C.left}
  {J : CommGroupScheme B.left} [Smooth J.X.hom] {t : Spec (CommRingCat.of K) ⟶ Spec (.of k)}
  {p : Parameter C B (Over.mk t)} {x : Over.mk t ⟶ C}
  (W : RigidifiedRepresentation C J p x) (f : G.toGrp ⟶ W.group.toGrp)
  (hf : ∀ d : Over.mk (𝟙 (Spec (CommRingCat.of K))) ⟶ D.lattice.D.X,
    (d ≫ D.lattice.incl.hom.hom) ≫ f.hom.hom = 1)

/-- The residual product with gluing descended to the common lattice quotient. -/
abbrev product : ResidualProduct S :=
  W.residualProduct Q.toGrp Y D.residualAction
    (D.glue f (D.kills_lattice f hf)).hom.hom inferInstance

variable {L : Type v} {A : Type w} [Group L] [MulAction L A]
  (e : L ≃* (Over.mk (𝟙 (Spec (CommRingCat.of K))) ⟶ G.X))
  (i : A ≃ (Over.mk (𝟙 (Spec (CommRingCat.of K))) ⟶ X))
  (ha : ∀ l a, i (l • a) = D.action.act (e l) (i a))
  (hfree : ∀ (d : Over.mk (𝟙 (Spec (CommRingCat.of K))) ⟶ D.lattice.D.X)
    (z : Over.mk (𝟙 (Spec (CommRingCat.of K))) ⟶ X),
    D.action.act (d ≫ D.lattice.incl.hom.hom) z = z → d = 1)

/-- In equivariant coordinates on the original factors, the maps induced by
both represented quotients give the surjections and the unique translations
in the fibres required by the residual product. -/
def localQuotient : (D.product W f hf).LocalQuotient pt L A where
  groupMap := {
    toFun := fun l => e l ≫ D.project.hom.hom
    map_one' := by rw [map_one, MonObj.one_comp]
    map_mul' := by intro l m; rw [map_mul, MonObj.mul_comp] }
  spaceMap a := i a ≫ D.reduce
  group_surj := D.project_surjective.comp e.surjective
  space_surj := D.reduce_surjective.comp i.surjective
  equivariant l a := by rw [ha, D.reduce_act]; rfl
  transitive a b h := by
    obtain ⟨d, hd⟩ := (D.reduce_eq (i a) (i b)).mp h
    obtain ⟨l, hl⟩ := e.surjective (d ≫ D.lattice.incl.hom.hom)
    refine ⟨l, (D.kernel_iff (e l)).mpr ⟨d, hl.symm⟩, i.injective ?_⟩
    rw [ha, hl, hd]
  free l a h hfix := by
    obtain ⟨d, hd⟩ := (D.kernel_iff (e l)).mp h
    have he := hfree d (i a) (by rw [hd, ← ha, hfix])
    apply e.injective
    rw [map_one, ← hd, he, MonObj.one_comp]

/-- Computing the framed point after reduction recovers the original gluing map. -/
theorem localQuotient_glue (l : L) :
    (D.localQuotient W f hf e i ha hfree).groupMap l ≫ (D.product W f hf).glue =
      e l ≫ f.hom.hom := by
  change (e l ≫ D.project.hom.hom) ≫ (D.glue f (D.kills_lattice f hf)).hom.hom = _
  rw [Category.assoc, D.project_glue]

/-- Transport the comparison with a family of glued torsors through the
reduction, after forgetting the extra frame. -/
theorem localQuotient_gluing (B₀ : L → Picard C J p)
    (hB : ∀ l, Nonempty (W.unframedPoint (e l ≫ f.hom.hom) ≅ B₀ l)) (l : L) :
    Nonempty (W.unframedPoint
      ((D.localQuotient W f hf e i ha hfree).groupMap l ≫ (D.product W f hf).glue) ≅ B₀ l) := by
  rw [D.localQuotient_glue]
  exact hB l

end Langlands.Ngo.Hitchin.DiscProduct.LatticeReduction
