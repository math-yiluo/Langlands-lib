import Langlands.Ngo.Hitchin.LatticeGeometric
import Langlands.Ngo.Local.TwistedSpringerQuotient
import Langlands.Ngo.Counting.LatticeGroupExistenceProof
import Langlands.GroupScheme.FppfQuotientTargetSmooth
import WeilConjectures.AlgebraicGeometry.GroupScheme.Reduced

/-! # Simultaneous lattice quotients from reduced Springer models -/

noncomputable section
universe u v w z
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme Langlands.Ngo.Counting
open Langlands.GroupScheme.Loop Langlands.GroupScheme.GaloisPoint
open Langlands.GroupTheory Langlands.Ngo.ToralTwist Langlands.GroupScheme.Lie
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Langlands.Ngo.Hitchin.DiscProduct

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000

variable {k : Type u} [Field k] [Finite k]
  {P : CommAlgCat.{u} k ⥤ CommGrpCat.{u+1}} {F : CommAlgCat.{u} k ⥤ Type (u+1)}

/-- Ind-scheme presentations and the two reductions of a local action. -/
structure SpringerReductions (a : Picard.FunctorAction (k := CommRingCat.of k) P F) where
  N : IndSchemePresentation (k := CommRingCat.of k) F
  M : IndSchemePresentation (k := CommRingCat.of k) (P ⋙ forget CommGrpCat)
  U : N.Reduction
  R : M.Reduction
  [grp : GrpObj R.X]
  comm : IsCommMonObj R.X
  projective : N.Projective
  finiteSpace : N.FiniteType
  finiteGroup : M.FiniteType
  separated : IsSeparated U.X.hom
  points : ∀ (V : CommAlgCat.{u} k) [_root_.IsReduced V], Function.Bijective (U.points V)

namespace SpringerReductions
variable {a : Picard.FunctorAction (k := CommRingCat.of k) P F} (A : SpringerReductions a)

def group : CommGroupScheme (Spec (.of k)) :=
  letI := A.grp
  { toGrp := Grp.mk A.R.X, comm := A.comm }

end SpringerReductions

/-- Simultaneous quotients of the reduced models by one lattice, with the
comparison to the unreduced functor action on affine tests. -/
structure SpringerLattice (a : Picard.FunctorAction (k := CommRingCat.of k) P F) where
  models : SpringerReductions a
  Q : CommGroupScheme (Spec (.of k))
  Y : Over (Spec (.of k))
  D : LatticeReduction models.group Q models.U.X Y
  finite : LocallyOfFiniteType Q.X.hom
  compact : QuasiCompact Q.X.hom
  proper : IsProper Y.hom
  reduced : IsReduced Y.left
  components : letI : LocallyOfFiniteType models.group.X.hom := models.R.finiteType
               Group.FG (componentGroup k models.group)
  stabilizers : HasQuasiCompactGeometricStabilizers k models.group D.action
  compatible : ∀ V : CommAlgCat.{u} k, ∃ e : affinePoints models.group.toGrp V →* P.obj V,
    (∀ j, e j = models.R.points V j) ∧ (_root_.IsReduced V → Function.Bijective e) ∧
    ∀ j x, models.U.points V (D.action.act j x) =
      (a.action V).smul (e j) (models.U.points V x)

namespace SpringerLattice

variable {a : Picard.FunctorAction (k := CommRingCat.of k) P F} (A : SpringerLattice a)

/-- The reduced Picard model is smooth over the finite field. -/
theorem smooth_group : Smooth A.models.group.X.hom := by
  let : GrpObj (Over.mk A.models.group.X.hom) := A.models.grp
  have : LocallyOfFiniteType A.models.group.X.hom := A.models.R.finiteType
  have : IsReduced A.models.group.X.left := A.models.R.reduced
  exact smooth_of_grpObj_of_isReduced A.models.group.X.hom

/-- Smoothness descends through the étale group projection. -/
theorem smooth : Smooth A.Q.X.hom := by
  have := A.smooth_group
  obtain ⟨he, hs⟩ := A.D.projection_geometry
  exact smooth_target_of_surjective_flat_hom A.D.project

/-- The finite-index refinement for any given finite-type gluing target. -/
def refine {E : CommGroupScheme (Spec (.of k))} [LocallyOfFiniteType E.X.hom]
    [QuasiCompact E.X.hom] (f : A.models.group.toGrp ⟶ E.toGrp) : A.D.GluingRefinement f := by
  have : LocallyOfFiniteType A.models.group.X.hom := A.models.R.finiteType
  have : Group.FG (componentGroup k A.models.group) := A.components
  have : LocallyOfFiniteType A.models.U.X.hom := A.models.U.finiteType
  have := A.finite
  have := A.compact
  have := A.proper
  exact A.D.refineGluing f A.stabilizers

/-- The reduction gives multiplicative coordinates for the Picard group over
any reduced algebra. -/
def picard (V : CommAlgCat.{u} k) [_root_.IsReduced V] :
    P.obj V ≃* affinePoints A.models.group.toGrp V :=
  (MulEquiv.ofBijective (A.compatible V).choose
    ((A.compatible V).choose_spec.2.1 inferInstance)).symm

/-- Coordinates on the Springer reduction over any reduced algebra. -/
def springer (V : CommAlgCat.{u} k) [_root_.IsReduced V] :
    F.obj V ≃ ((algSpec (CommRingCat.of k)).obj (Opposite.op V) ⟶ A.models.U.X) :=
  (Equiv.ofBijective (A.models.U.points V) (A.models.points V)).symm

omit [Finite k] in
theorem equivariant (V : CommAlgCat.{u} k) [_root_.IsReduced V] (g : P.obj V) (x : F.obj V) :
    A.springer V ((a.action V).smul g x) = A.D.action.act (A.picard V g) (A.springer V x) := by
  apply (A.springer V).symm.injective
  rw [Equiv.symm_apply_apply]
  change _ = A.models.U.points V _
  rw [(A.compatible V).choose_spec.2.2]
  exact (congrArg₂ (a.action V).smul ((A.picard V).symm_apply_apply g)
    ((A.springer V).symm_apply_apply x)).symm

variable {E : CommGroupScheme (Spec (.of k))} [LocallyOfFiniteType E.X.hom]
  [QuasiCompact E.X.hom] (f : A.models.group.toGrp ⟶ E.toGrp)
  {K : Type u} [Field K] [Algebra k K]

local notation "b" => Spec.algebraMap k K
local notation "V₀" => CommAlgCat.of k K

/-- The refined space over the extension field is proper and reduced, and
the refined group is smooth. -/
theorem geometry (K : Type u) [Field K] [Algebra k K] :
    let R := A.refine f
    let d := Spec.algebraMap k K
    IsProper ((Over.pullback d).obj R.space).hom ∧
      IsReduced ((Over.pullback d).obj R.space).left ∧
      Smooth ((baseChange d).obj R.group.toGrp).X.hom := by
  have := A.smooth
  have := A.proper
  have := A.reduced
  have := (A.refine f).smooth
  have := (A.refine f).proper
  have := (A.refine f).reduced
  have : GeometricallyReduced (A.refine f).space.hom := .of_perfectField _
  exact ⟨inferInstanceAs (IsProper (Limits.pullback.snd (A.refine f).space.hom
      (Spec.algebraMap k K))),
    pullback_of_geometrically GeometricallyReduced.geometrically_isReduced K (Spec.algebraMap k K),
    inferInstanceAs (Smooth (Limits.pullback.snd (A.refine f).group.X.hom (Spec.algebraMap k K)))⟩

variable {k₀ : Type u} [Field k₀] {C : Over (Spec (.of k₀))} {B : Over C.left}
  {J : CommGroupScheme B.left} [Smooth J.X.hom] {t : Spec (CommRingCat.of K) ⟶ Spec (.of k₀)}
  {p : Parameter C B (Over.mk t)} {x : Over.mk t ⟶ C}
  (W : RigidifiedRepresentation C J p x)
  (j : (baseChange (Spec.algebraMap k K)).obj E.toGrp ⟶ W.group.toGrp)
  [IsAlgClosed K]

/-- Local quotient in the points of the original two functors. -/
def geometricQuotient :=
  letI : LocallyOfFiniteType A.models.group.X.hom := A.models.R.finiteType
  letI : LocallyOfFiniteType A.models.U.X.hom := A.models.U.finiteType
  letI := a.action V₀
  (A.refine f).geometricQuotient A.stabilizers b W j
    (A.picard V₀) (A.springer V₀) (A.equivariant V₀)

/-- The comparison evaluates the framed homomorphism on the unique point
of the original reduction representing the local Picard class. -/
theorem geometricQuotient_glue (g : P.obj V₀) :
    letI := a.action V₀
    (A.geometricQuotient f W j).groupMap g ≫
      ((A.refine f).geometricGluing b W j).hom.hom =
        OrbitReduction.liftGroup b E.toGrp (A.picard V₀ g ≫ f.hom.hom) ≫ j.hom.hom := by
  have : LocallyOfFiniteType A.models.group.X.hom := A.models.R.finiteType
  have : LocallyOfFiniteType A.models.U.X.hom := A.models.U.finiteType
  let := a.action V₀
  exact (A.refine f).geometricQuotient_glue A.stabilizers b W j
    (A.picard V₀) (A.springer V₀) (A.equivariant V₀) g

end SpringerLattice

section Twisted

variable {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
  {p : SplitPinning G} (hg : GoodCharacteristic k p.base)
  {X : Type u} [AddCommGroup X] {I : Type w} [Finite I] {Y : Type z} [AddCommGroup Y]
  {P' : RootDatum I X Y} {e : RootPairing.Equiv p.rootDatum P'}
  {S : Scheme.{u}} {f : S ⟶ Spec (CommRingCat.of k)} {D : Type v} [Group D]
  {ρ : EtaleRightTorsor S D} {α : D →* P'.Aut} {A : ToralTwist f ρ α}
  {β : D →* p.basedRootDatumAut}
  {B : TwistedGroup ρ (((GroupScheme.baseChange f).mapAut G).comp
    (p.basedRootDatumAutLift.comp β))}
  {V : RelativeVector G} {W : RelativeVector ((GroupScheme.baseChange f).obj G)}
  {U : RelativeVector B.bundle} {χ : vectorScheme G ⟶ toralBase k p.rootDatum}
  {ε : toralBase k p.rootDatum ⟶ vectorScheme G}
  (K : KostantPair p e A B V W U χ ε)
  {r : Spec (CommRingCat.of (PowerSeries k)) ⟶ S} (a : Over.mk r ⟶ A.base.bundle)

set_option maxHeartbeats 3600000 in
/-- Apply the twisted local quotient assertion and construct a group quotient
for the particular lattice giving the proper Springer quotient. -/
def twistedSpringerLattice (H : Local.TwistedSpringerQuotientStatement.{u,v,w,z})
    (hr : r ≫ f = Local.springerDiscStructure k k)
    (ha : (Spec.algebraMap (PowerSeries k) (LaurentSeries k) ≫ a.left) ⁻¹ᵁ A.regular = ⊤) :
    SpringerLattice ((SectionSymmetry.ofKostant K hg).action (k := CommRingCat.of k) a) := by
  apply Classical.choice
  obtain ⟨_, N, M, T, R, g, h, rest⟩ := H hg K a hr ha
  let := g
  let J : CommGroupScheme (Spec (.of k)) := { toGrp := Grp.mk R.X, comm := h }
  have : LocallyOfFiniteType J.X.hom := R.finiteType
  obtain ⟨b, hp, hn, hm, hs, ht, he, hf, hc, _, L, Z, π, hl, hz, hpr, ho, _, _⟩ := rest
  obtain ⟨Q, q, hq, hqc, hquot⟩ := latticeGroupExistence k J L hl
  let models : SpringerReductions ((SectionSymmetry.ofKostant K hg).action
      (k := CommRingCat.of k) a) := ⟨N, M, T, R, h, hp, hn, hm, hs, ht⟩
  exact ⟨⟨models, Q, Z, ⟨L, q, hquot, b, π, ho⟩, hq, hqc, hpr, hz, hf, hc, he⟩⟩

end Twisted
end Langlands.Ngo.Hitchin.DiscProduct
