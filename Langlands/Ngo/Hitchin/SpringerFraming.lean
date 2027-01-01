import Langlands.Ngo.Hitchin.SpringerLattice
import Langlands.Ngo.Hitchin.AffineTests

/-! # Realizing framed families on affine tests as a local Picard homomorphism -/

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Langlands.Ngo.Hitchin.DiscProduct

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000

open AffineTest

variable {k : Type u} [Field k] {S : Scheme.{u}} {X : Over S} {B : Over X.left}
  {J : CommGroupScheme B.left} {t : Spec (.of k) ⟶ S}
  {p : Parameter X B (Over.mk t)} {x : Over.mk t ⟶ X}
  {P : CommAlgCat.{u} k ⥤ CommGrpCat.{u+1}} {F : CommAlgCat.{u} k ⥤ Type (u+1)}

/-- Framed torsors attached to local Picard classes on affine tests.
Only existence of the indicated comparison isomorphisms is required. -/
structure AffineFraming (P : CommAlgCat.{u} k ⥤ CommGrpCat.{u+1}) (X : Over S)
    {B : Over X.left} (J : CommGroupScheme B.left) (p : Parameter X B (Over.mk t))
    (x : Over.mk t ⟶ X) where
  value (V : CommAlgCat.{u} k) : P.obj V → rigidifiedFiber X J p x (spec V)
  restrict {V Z : CommAlgCat.{u} k} (h : V ⟶ Z) (l : P.obj V) :
    IsIsomorphic (value Z (P.map h l))
      ((rigidifiedRestrict X J p x ((algSpec (.of k)).map h.op)).obj (value V l))
  multiply (V : CommAlgCat.{u} k) (l m : P.obj V) :
    ∃ D : FppfTorsor.ContractedProduct (value V l).torsor (value V m).torsor,
      IsIsomorphic (value V (l * m)) ((value V l).product (value V m) D)

namespace AffineFraming

variable {a : Loop.Picard.FunctorAction (k := CommRingCat.of k) P F}
  (A : SpringerLattice a) (D : AffineFraming P X J p x) (E : RigidifiedRepresentation X J p x)

/-- Evaluation on an affine point of the reduction. -/
def evaluate (V : CommAlgCat.{u} k) (l : spec V ⟶ A.models.group.X) : spec V ⟶ E.group.X :=
  E.point (D.value V (A.models.R.points V l))

theorem evaluate_map {V Z : CommAlgCat.{u} k} (h : V ⟶ Z) (l : spec V ⟶ A.models.group.X) :
    D.evaluate A E Z ((algSpec (.of k)).map h.op ≫ l) =
      (algSpec (.of k)).map h.op ≫ D.evaluate A E V l := by
  unfold evaluate
  rw [← A.models.R.natural, ← E.point_natural]
  exact (E.point_eq_iff _ _).mpr (D.restrict h _)

theorem evaluate_mul (V : CommAlgCat.{u} k) (l m : spec V ⟶ A.models.group.X) :
    D.evaluate A E V (l * m) = D.evaluate A E V l * D.evaluate A E V m := by
  obtain ⟨e, he, _, _⟩ := A.compatible V
  unfold evaluate
  rw [← he, ← he, ← he, map_mul]
  obtain ⟨T, hT⟩ := D.multiply V (e l) (e m)
  exact ((E.point_eq_iff _ _).mpr hT).trans (E.point_product _ _ T)

private theorem exists_map : ∃ q : A.models.group.X ⟶ E.group.X,
    ∀ (V : CommAlgCat.{u} k) (l : spec V ⟶ A.models.group.X), l ≫ q = D.evaluate A E V l := by
  apply exists_glue (D.evaluate A E)
  intro V Z g l
  let h : V ⟶ Z := (algSpec.fullyFaithful.preimage g).unop
  have he : (algSpec (.of k)).map h.op = g := algSpec.fullyFaithful.map_preimage _
  rw [← he]
  exact D.evaluate_map A E h l

private theorem multiplicative (q : A.models.group.X ⟶ E.group.X)
    (hq : ∀ (V : CommAlgCat.{u} k) (l : spec V ⟶ A.models.group.X), l ≫ q = D.evaluate A E V l) :
    IsMonHom q := by
  apply Semidirect.isMonHom_of_mul_comp
  intro T l m
  apply AffineTest.hom_ext
  intro V i
  simp only [← Category.assoc, MonObj.comp_mul, hq, D.evaluate_mul A E]

/-- The homomorphism of group schemes determined by the family of framed
modifications. Neither representing scheme needs to be affine. -/
def hom : A.models.group.toGrp ⟶ E.group.toGrp :=
  let q := (D.exists_map A E).choose
  letI : IsMonHom q := D.multiplicative A E q (D.exists_map A E).choose_spec
  Grp.homMk q

theorem hom_apply (V : CommAlgCat.{u} k) (l : spec V ⟶ A.models.group.X) :
    l ≫ (D.hom A E).hom.hom = E.point (D.value V (A.models.R.points V l)) :=
  (D.exists_map A E).choose_spec V l

theorem hom_unique (q : A.models.group.toGrp ⟶ E.group.toGrp)
    (hq : ∀ (V : CommAlgCat.{u} k) (l : spec V ⟶ A.models.group.X),
      l ≫ q.hom.hom = E.point (D.value V (A.models.R.points V l))) : q = D.hom A E := by
  have eq : q.hom.hom = (D.hom A E).hom.hom := by
    apply AffineTest.hom_ext
    intro V l
    rw [hq, D.hom_apply]
  ext
  rw [eq]

/-- On a reduced algebra one can evaluate directly on every local class. -/
theorem hom_picard (V : CommAlgCat.{u} k) [_root_.IsReduced V] (l : P.obj V) :
    A.picard V l ≫ (D.hom A E).hom.hom = E.point (D.value V l) := by
  have he : A.models.R.points V (A.picard V l) = l :=
    ((A.compatible V).choose_spec.1 _).symm.trans ((A.picard V).symm_apply_apply l)
  rw [D.hom_apply, he]

variable [Finite k] [QuasiCompact E.group.X.hom] {K : Type u} [Field K]
  [Algebra k K] [IsAlgClosed K] {k₀ : Type u} [Field k₀] {C : Over (Spec (.of k₀))}
  {B' : Over C.left} {J' : CommGroupScheme B'.left} [Smooth J'.X.hom]
  {s : Spec (CommRingCat.of K) ⟶ Spec (.of k₀)} {p' : Parameter C B' (Over.mk s)}
  {x' : Over.mk s ⟶ C} (W : RigidifiedRepresentation C J' p' x')
  (j : (baseChange (Spec.algebraMap k K)).obj E.group.toGrp ⟶ W.group.toGrp)

local notation "V₀" => CommAlgCat.of k K

/-- After lattice refinement, base change and the comparison to the geometric
framed group, the residual gluing map still classifies the original family. -/
theorem geometric_glue (l : P.obj V₀) :
    letI := a.action V₀
    (A.geometricQuotient (D.hom A E) W j).groupMap l ≫
        ((A.refine (D.hom A E)).geometricGluing (Spec.algebraMap k K) W j).hom.hom =
      OrbitReduction.liftGroup (Spec.algebraMap k K) E.group.toGrp (E.point (D.value V₀ l)) ≫
        j.hom.hom := by
  let := a.action V₀
  rw [A.geometricQuotient_glue, D.hom_picard]

end AffineFraming
end Langlands.Ngo.Hitchin.DiscProduct
