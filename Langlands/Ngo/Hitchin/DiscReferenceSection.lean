import Langlands.Ngo.Hitchin.DiscFixedCoordinates
import Langlands.GroupScheme.IntegralTorsorPoint
import Langlands.CommutativeAlgebra.HenselianSimpleRoots
import Langlands.CommutativeAlgebra.HenselianSections
import Langlands.AlgebraicGeometry.PointTopology.AffineChartWeilRestrictionSurjective

/-! # Trivializing the reference pair on a geometric disc -/

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open Langlands.GroupScheme Langlands.GroupScheme.FppfTorsor Langlands.GroupScheme.Loop
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Langlands.Ngo.Hitchin.DiscLoop
open DiscFrames TwistBaseChange HiggsFiber
open scoped HiggsPair

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000

attribute [local instance] TwistBaseChange.action

/-- A smooth affine group torsor on a geometric power series disc has a section. -/
theorem smoothDiscSection (K : Type u) [Field K] [IsAlgClosed K]
    {H : GroupScheme (Spec (CommRingCat.of (PowerSeries K)))} [Smooth H.X.hom]
    [IsAffineHom H.X.hom] (Q : FppfTorsor H) : Nonempty (𝟙_ _ ⟶ Q.X) := by
  have := Q.affine
  have : Smooth Q.X.hom := IntegralTorsorPoint.smooth_of_isIso_leftSMul H Q.X Q.flat
    Q.surjective inferInstance Q.isIso_leftSMul
  let : Algebra (PowerSeries K) K := PowerSeries.constantCoeff.toAlgebra
  obtain ⟨y, hy⟩ := Q.surjective.surj (Spec.algebraMap (PowerSeries K) K (IsLocalRing.closedPoint K))
  obtain ⟨w⟩ := Langlands.AlgebraicGeometry.PointTopology.nonempty_ringPoint_of_isAlgClosed
    (PowerSeries K) Q.X K y hy
  obtain ⟨s, hs, -⟩ := Langlands.CommutativeAlgebra.HenselianSections.exists_section_of_smooth_of_surjective
    (R := PowerSeries K) (K := K) PowerSeries.constantCoeff_surj Q.X.hom w.left (Over.w w)
  exact ⟨Over.homMk s hs⟩

variable {k : CommRingCat.{u}} {A : CommAlgCat.{u} k}
    {B : Scheme.{u}} {X S : Over B} {V C : Over X.left}
    {G : GroupScheme X.left} [b : ModObj G.X V] {J : CommGroupScheme C.left}
    {χ : V ⟶ C} {h : HiggsPair.Invariant G χ} {a : Parameter X C S}
    (E : StabilizerEvaluation (G := G) b χ J.toGrp) (P : HiggsFiber X a χ h)
    {d : Spec (CommRingCat.of (PowerSeries k)) ⟶ (family X S).left}
    {u : (discSpec A).left ⟶ (family X S).left} (e : (discSpec A).hom ≫ d = u)
    (q : 𝟙_ _ ⟶ (P.pair.bundle.pullback d).X) (O : V.left.Opens)
    {U : Over (family X S).left} (i : Over.mk ((puncture A).left ≫ u) ⟶ U)

local notation "Z₀" => fieldSpace a χ h
local notation "j₀" => inclusion A u
local notation "σ" => Over.hom (discSpec A)

/-- The reference field in a frame defined on the full disc. -/
def referenceField : 𝟙_ _ ⟶ (Over.pullback d).obj Z₀ :=
  q ≫ (Over.pullback d).map P.liftField

/-- Restrict the disc frame to the puncture and view it in the open chart. -/
def punctureFrame : Over.mk i.left ⟶ ((restrictFixed U.hom a h).obj P).P.X :=
  (point U.hom P.pair.bundle.X _).symm (changeLeg j₀ i ≫
    restrictValue d σ u e P.pair.bundle.X q (Over.mk (puncture A).left))

theorem punctureFrame_point :
    P.referencePoint i j₀ (punctureFrame P e q i) =
      restrictValue d σ u e P.pair.bundle.X q (Over.mk (puncture A).left) := by
  unfold referencePoint punctureFrame
  rw [Equiv.apply_symm_apply, ← Category.assoc]
  have hi : changeLeg i j₀ ≫ changeLeg j₀ i = 𝟙 _ :=
    Over.OverMorphism.ext (Category.id_comp _)
  rw [hi, Category.id_comp]

/-- Both fields come from the same integral frame. -/
theorem punctureFrame_field :
    restrictValue d σ u e Z₀ (referenceField P q) (Over.mk (puncture A).left) =
      P.referencePoint i j₀ (punctureFrame P e q i) ≫ P.liftField := by
  rw [punctureFrame_point]
  unfold restrictValue referenceField
  rw [← Category.assoc (toUnit _), point_map, Category.assoc]

/-- Group coordinates obtained from a single frame of the reference pair. -/
abbrev coordinatesAtSection : Coordinates E P i (fixedCentralizer E (referenceField P q) O).hom :=
  fixedCoordinates E P e (referenceField P q) O i (punctureFrame P e q i) (punctureFrame_field P e q i)

/-- The field comparison in the same frame. -/
abbrev fieldsAtSection :
    (coordinatesAtSection E P e q O i).Fields (fixedDatum (referenceField P q) O) :=
  fixedFields E P e (referenceField P q) O i (punctureFrame P e q i) (punctureFrame_field P e q i)

theorem fibreAtSection : (fieldsAtSection E P e q O i).InvariantFibre (toUnit _) :=
  fixedInvariantFibre E P e (referenceField P q) O i (punctureFrame P e q i) (punctureFrame_field P e q i)

end Langlands.Ngo.Hitchin.DiscLoop
