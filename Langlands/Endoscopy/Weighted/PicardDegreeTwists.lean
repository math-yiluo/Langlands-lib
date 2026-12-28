import Langlands.Endoscopy.Weighted.RigidifiedPicardPoints
import Langlands.Endoscopy.Weighted.FiniteDegreeGroup

/-! # Degree-zero twists from Frobenius-stable Picard generators -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.AlgebraicGeometry
open Langlands.GroupScheme GaloisPoint GaloisPointComparison IdentityComponent
open Langlands.Ngo.Hitchin
open scoped CategoryTheory.MonObj
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 14000
universe u
open Nonstandard ToralMonodromy
namespace PicardFibre

variable {k : Type u} [Field k] [Finite k]
local notation "Ω" => AlgebraicClosure k
local notation "q" => baseMap k Ω
variable {B : Scheme.{u}} {s : Spec (CommRingCat.of k) ⟶ B}
    {X : Over B} {C : Over X.left} {J : CommGroupScheme C.left}
    {a : Parameter X C (Over.mk s)} {x : Over.mk s ⟶ X}
    (R : RigidifiedRepresentation X J a x)
local notation "t" => Over.mk (q)
local notation "Y" => testCurve X (Over.mk s) (t)
local notation "H" => testCentralizer X J a (t)

variable [Smooth J.X.hom] [GeometricallyConnected (markedGroup X J a x).X.hom]
variable [IsAffineHom J.X.hom]
attribute [local instance] testAffine testSmooth

variable {D : BasedDatum} {Γ : Type*} [Group Γ] {m : Γ →* D.datum.Aut}

/-- A full coinvariant calculation for the unframed geometric Picard group. -/
abbrev ComponentCoordinates (m : Γ →* D.datum.Aut) :=
  picardComponents (Y) (H) ≃+ ToralMonodromy.Classes m

variable (e : ComponentCoordinates (J := J) (a := a) m)
local notation "fr" => FiniteField.geometricFrobenius k Ω

/-- Full cocharacter coordinates on the geometric component quotient. -/
def componentEquiv : componentGroup k R.group ≃* Multiplicative (Classes m) :=
  (forget_frame_mul R).choose.trans e.toMultiplicative

omit [Finite k] in
theorem componentEquiv_apply (z : geometricPoints k R.group) :
    (componentEquiv R e (componentProjection k R.group z)).toAdd =
      e (picardCoordinate R z).toAdd := rfl

/-- It suffices to realize a generating set of cocharacters by framed torsors
whose underlying unframed torsors are isomorphic to their Frobenius pullbacks. -/
def StableGenerators : Prop :=
  ∃ S : Set D.Y, Submodule.span ℤ S = ⊤ ∧ ∀ y ∈ S,
    ∃ P : rigidifiedFiber X J a x (t),
      e (picardClass (Y) (H) P.torsor) = project m y ∧
      Nonempty (((rigidifiedRestrict X J a x (coefficientTest (fr))).obj P).torsor ≅ P.torsor)

private theorem fixed_of_generators {B : Type*} [CommGroup B]
    (f : B ≃* Multiplicative (Classes m)) (g : B ≃* B)
    (S : Set D.Y) (hs : Submodule.span ℤ S = ⊤)
    (h : ∀ y ∈ S, ∃ z, (f z).toAdd = project m y ∧ g z = z) : ∀ z, g z = z := by
  let l : D.Y →+ Additive B := f.symm.toAdditive.toAddMonoidHom.comp (project m).toAddMonoidHom
  have hh (y : D.Y) : g.toAdditive (l y) = l y := by
    have hm : y ∈ Submodule.span ℤ S := hs.symm ▸ Submodule.mem_top
    induction hm using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨z,hz,hg⟩ := h x hx
      have he : l x = Additive.ofMul z := by
        change Additive.ofMul (f.symm (Multiplicative.ofAdd (project m x))) = _
        rw [← hz]
        exact congrArg Additive.ofMul (f.symm_apply_apply z)
      rw [he]
      exact congrArg Additive.ofMul hg
    | zero => simp
    | add x y _ _ hx hy => rw [map_add, map_add, hx, hy]
    | smul n x _ hx => rw [map_zsmul, map_zsmul, hx]
  intro z
  obtain ⟨y,hy⟩ := project_surjective m (f z).toAdd
  have he : f.symm (Multiplicative.ofAdd (project m y)) = z := by rw [hy]; exact f.symm_apply_apply z
  have he' : g (f.symm (Multiplicative.ofAdd (project m y))) =
      f.symm (Multiplicative.ofAdd (project m y)) := congrArg Additive.toMul (hh y)
  rwa [he] at he'

variable (h : StableGenerators (x := x) e)

include h in
theorem projection_fixed (z : geometricPoints k R.group) :
    componentProjection k R.group (geometricFrobeniusOnPoints k R.group.toGrp z) =
      componentProjection k R.group z := by
  obtain ⟨S,hs,hg⟩ := h
  obtain ⟨_, ρ, _, hρ, _⟩ := (pointComponents k R.group).2.2
  refine (hρ (fr) z).trans (fixed_of_generators (componentEquiv R e) (ρ (fr)) S hs ?_ _)
  intro y hy
  obtain ⟨P,hP,⟨i⟩⟩ := hg y hy
  refine ⟨componentProjection k R.group (R.point P), ?_, ?_⟩
  · rw [componentEquiv_apply, picardCoordinate_point]
    exact hP
  · rw [← hρ]
    apply (componentEquiv R e).injective
    apply Multiplicative.toAdd.injective
    rw [componentEquiv_apply, componentEquiv_apply, picardCoordinate_point]
    exact congrArg e ((picardCoordinate_conjugate R (fr) P).trans (picardClass_iso (Y) (H) i))

/-- The finite type degree-zero part of the rigidified Picard group. -/
abbrev degreePicard (m : Γ →* D.datum.Aut) := degreeGroup R.group m

omit [Finite k] in
include e in
theorem quasiCompact : QuasiCompact (degreePicard R m).X.hom :=
  degreeGroup_quasiCompact R.group m (componentEquiv R e)

/-- Stable generators give the identity action on degree coordinates. -/
def presentation (h : StableGenerators (x := x) e) :
    TwistAverage.DegreePresentation m k (degreePicard R m) 1 :=
  degreePresentation R.group m (componentEquiv R e) 1 (by
    intro z y hy
    rw [projection_fixed R e h, show (1 : D.datum.Aut).coweightEquiv.symm y = y from
      (LinearEquiv.symm_apply_eq _).mpr rfl]
    exact hy)

private theorem trivial_difference (m : Γ →* D.datum.Aut) (y : D.Y) :
    y - (1 : D.datum.Aut).coweightEquiv.symm y ∈ centerRelations D m ∅ := by
  rw [show (1 : D.datum.Aut).coweightEquiv.symm y = y from
    (LinearEquiv.symm_apply_eq _).mpr rfl, sub_self]
  exact AddSubgroup.zero_mem _

/-- Index a twist by its component, of integral degree zero. -/
def twistIndex (h : StableGenerators (x := x) e) : TwistAverage.Classes k (degreePicard R m) ≃*
    Multiplicative (LinearMap.ker (degree m)) :=
  (presentation R e h).index (trivial_difference m)

include h in
theorem twistIndex_apply (z : geometricPoints k (degreePicard R m)) :
    (twistIndex R e h (Langlands.GroupTheory.twistClass
      (geometricFrobeniusOnPoints k (degreePicard R m).toGrp) z)).toAdd.val =
      e (picardCoordinate R (ComponentPower.points R.group (degreeOrder m) z)).toAdd := rfl

variable {I W : Type*} [PartialOrder I] [OrderBot I] [AddCommGroup W]
    {P : CenterPresentation I D.Y W} (E : P.EllipticRelations)

include e h in
theorem card_twists (he : centerRelations D m ∅ = E.equations) :
    Nat.card (TwistAverage.Classes k (degreePicard R m)) = E.order :=
  (presentation R e h).card (trivial_difference m) E he

end PicardFibre
end Langlands.Endoscopy.Weighted
