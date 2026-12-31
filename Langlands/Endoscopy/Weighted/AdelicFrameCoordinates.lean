import Langlands.Endoscopy.Weighted.AdelicFrameChange
import Langlands.Endoscopy.Weighted.GeometricPrincipalImage

/-! # Local coordinates on restricted transitions -/

noncomputable section
universe u v t
open CategoryTheory AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj CategoryTheory.Obj Classical
open Langlands.GroupScheme
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

namespace Langlands.Endoscopy.Weighted
namespace FrameDiagram
variable {Y : Scheme.{v}} {V : Type u} (L : FrameDiagram Y V) (H : GroupScheme Y)

/-- Restriction on a single disc. -/
def restrictAt (i : V) : (L.disc i ⟶ H.X) →* (L.puncture i ⟶ H.X) where
  toFun d := L.incl i ≫ d
  map_one' := MonObj.comp_one _
  map_mul' := MonObj.comp_mul _

/-- All integral transitions, viewed inside the restricted product. -/
def units : Subgroup (L.adelic H) := (L.integral H).range.comap (L.adelic H).subtype

theorem mem_units (a : L.adelic H) : a ∈ L.units H ↔ ∀ i, a.val i ∈ (L.restrictAt H i).range :=
  L.mem_integral H a.val

end FrameDiagram
namespace LangSubgroup.OrbitFamily

variable {V : Type u} {G : V → Type u} [∀ i, Group (G i)] {S : ∀ i, LangSubgroup (G i)}
  {J : V → Type u} [∀ i, CommGroup (J i)] {I : V → Type t} (R : OrbitFamily S J I)
  {Y : Scheme.{v}} (L : FrameDiagram Y V) (H : GroupScheme Y)

/-- Coordinates with the model subgroup agreeing with the integral image
away from finitely many places. -/
structure FrameCoordinates where
  localEquiv : ∀ i, J i ≃* (L.puncture i ⟶ H.X)
  integral : ∀ᶠ i in cofinite, ∀ a, a ∈ R.model i ↔ localEquiv i a ∈ (L.restrictAt H i).range

namespace FrameCoordinates
variable {R L H} (E : R.FrameCoordinates L H)

/-- Use the full disc image even at exceptional places. -/
def level (i : V) : Subgroup (J i) :=
  (L.restrictAt H i).range.comap (E.localEquiv i).toMonoidHom

theorem level_model : ∀ᶠ i in cofinite, E.level i = R.model i :=
  E.integral.mono fun _ h => SetLike.ext fun a => (h a).symm

theorem restricted_iff (a : ∀ i, J i) : (∀ᶠ i in cofinite, a i ∈ R.model i) ↔
    (fun i => E.localEquiv i (a i)) ∈ L.adelic H := by
  change _ ↔ ∀ᶠ i in cofinite, E.localEquiv i (a i) ∈ (L.restrictAt H i).range
  exact eventually_congr (E.integral.mono fun i h => h (a i))

/-- A tuple of local equivalences identifies the restricted products. -/
def equiv : R.center ≃* L.adelic H where
  toFun a := ⟨_,(E.restricted_iff (fun i => a i)).mp a.property⟩
  invFun a := RestrictedProduct.mk (fun i => (E.localEquiv i).symm (a.val i)) (by
    apply (E.restricted_iff _).mpr
    simp only [MulEquiv.apply_symm_apply]
    exact a.property)
  left_inv a := RestrictedProduct.ext _ _ fun i => (E.localEquiv i).symm_apply_apply _
  right_inv a := Subtype.ext (funext fun i => (E.localEquiv i).apply_symm_apply _)
  map_mul' a b := Subtype.ext (funext fun i => map_mul (E.localEquiv i) (a i) (b i))

theorem equiv_apply (a : R.center) (i : V) :
    (E.equiv a).val i = E.localEquiv i (a i) := rfl

theorem units_comap : (L.units H).comap E.equiv.toMonoidHom = R.productLevel E.level := by
  ext a
  exact L.mem_units H (E.equiv a)

theorem equiv_single (i : V) (a : J i) :
    (E.equiv (R.single i a)).val = Pi.mulSingle i (E.localEquiv i a) := by
  funext j
  rw [E.equiv_apply,single]
  by_cases h : j = i
  · subst j
    rw [RestrictedProduct.mulSingle_eq_same,Pi.mulSingle_eq_same]
  · rw [RestrictedProduct.mulSingle_eq_of_ne _ _ h,Pi.mulSingle_eq_of_ne h,map_one]

section Change
variable {B : Scheme.{v}} {T : Over B} {f : T ⟶ T} {L : FrameDiagram T.left V}
  {D : GroupScheme B} (E : R.FrameCoordinates L ((baseChange T.hom).obj D))
  (C : FrameDiagram.Change L f)

/-- Coefficient action read back in the local coordinates. -/
def localAction (i : V) : J i →* J i :=
  (E.localEquiv i).symm.toMonoidHom.comp
    ((FrameDiagram.Change.scalar D (C.puncture i)).comp (E.localEquiv i).toMonoidHom)

/-- Coefficient action on the center of the orbit family. -/
def action : R.center →* R.center :=
  E.equiv.symm.toMonoidHom.comp ((C.adeles D).comp E.equiv.toMonoidHom)

theorem action_apply (a : R.center) (i : V) : E.action C a i = E.localAction C i (a i) := rfl

theorem equiv_action (a : R.center) : E.equiv (E.action C a) = C.adeles D (E.equiv a) :=
  MulEquiv.apply_symm_apply _ _

theorem level_stable (i : V) (a : J i) (ha : a ∈ E.level i) :
    E.localAction C i a ∈ E.level i := by
  obtain ⟨d,hd⟩ := ha
  change L.incl i ≫ d = E.localEquiv i a at hd
  refine ⟨FrameDiagram.Change.scalar D (C.disc i) d,?_⟩
  change L.incl i ≫ _ = E.localEquiv i ((E.localEquiv i).symm _)
  rw [MulEquiv.apply_symm_apply,FrameDiagram.Change.scalar_comp _ _ _ _ (C.incl i),hd]
  rfl

end Change
end FrameCoordinates
end LangSubgroup.OrbitFamily
end Langlands.Endoscopy.Weighted
