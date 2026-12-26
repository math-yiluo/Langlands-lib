import Langlands.Ngo.Hitchin.RigidifiedGroupFunctor
import Langlands.Ngo.Hitchin.RigidifiedEvaluation

/-! # The commutative group scheme on a representation of framed classes -/

noncomputable section
universe u

open CategoryTheory AlgebraicGeometry Opposite
open CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj CategoryTheory.Obj
open Langlands.GroupScheme Langlands.AlgebraicGeometry.AlgebraicSpace

namespace Langlands.Ngo.Hitchin.RigidifiedRepresentation

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 700000

section Yoneda

variable {S : Scheme.{u}} {Y : Over S} (F : (Over S)ᵒᵖ ⥤ CommGrpCat.{u+1})
  (r : (F ⋙ forget _).RepresentableBy Y)

/-- The commutative group structure obtained by representing the point functor. -/
def representingGroup : CommGroupScheme S :=
  letI := CommGrpObj.ofRepresentableBy Y F r
  { X := Y }

/-- The representing equivalence respects multiplication even when the presheaf
of groups takes values in a higher universe than the hom types. -/
def representingEquiv (T : Over S) :
    (T ⟶ (representingGroup F r).X) ≃* F.obj (op T) where
  toEquiv := r.homEquiv'
  map_mul' p q := by
    change T ⟶ Y at p q
    change r.homEquiv' (lift p q ≫ r.homEquiv'.symm
      (r.homEquiv' (fst Y Y) * r.homEquiv' (snd Y Y))) = r.homEquiv' p * r.homEquiv' q
    rw [r.homEquiv'_comp, Equiv.apply_symm_apply, map_mul, ← r.homEquiv'_comp,
      ← r.homEquiv'_comp, lift_fst, lift_snd]

end Yoneda

variable {B : Scheme.{u}} (X : Over B) {A : Over B} {C : Over X.left}
  (J : CommGroupScheme C.left) (a : Parameter X C A) (x : A ⟶ X)
  [IsAffineHom J.X.hom] [Flat J.X.hom] [LocallyOfFinitePresentation J.X.hom]
  (P : Over A.left) (e : rigidifiedClasses X J a x ≅ (schemeYoneda A.left).obj P)

/-- The representation after forgetting the group structure of the class functor. -/
def classRepresentation : (rigidifiedGroups X J a x ⋙ forget _).RepresentableBy P :=
  (Functor.RepresentableBy.equivUliftYonedaIso _ P).symm
    (rigidifiedGroupsForget X J a x ≪≫ e).symm

/-- The scheme representing framed classes with its induced commutative group law. -/
def groupOfScheme : CommGroupScheme A.left :=
  representingGroup _ (classRepresentation X J a x P e)

local notation "G" => groupOfScheme X J a x P e

/-- The original representation takes any contracted product to multiplication
for the induced law on the representing scheme. -/
theorem value_product {T : Over A.left} (R L : rigidifiedFiber X J a x T)
    (D : FppfTorsor.ContractedProduct R.torsor L.torsor) :
    rigidifiedValue X J a x (P := G) e (R.product L D) =
      rigidifiedValue X J a x (P := G) e R * rigidifiedValue X J a x (P := G) e L := by
  let h := (representingEquiv _ (classRepresentation X J a x P e) T).symm
  exact (congrArg h (rigidifiedClass_product X J a x R L D)).trans (h.map_mul _ _)

/-- Build the rigidified group presentation from a smooth representing scheme
of the classes and injectivity of evaluation on all tests. -/
def ofScheme (hP : Smooth P.hom) (he : ∀ T, Function.Injective (markedEvaluation X J a x T)) :
    RigidifiedRepresentation X J a x :=
  ofEvaluation X J a x he G hP e fun _ R L =>
    ⟨rigidifiedContraction X J a x R L, value_product X J a x P e R L _⟩

/-- The two independent requirements for a rigidified presentation. -/
theorem nonempty_iff : Nonempty (RigidifiedRepresentation X J a x) ↔
    (∀ T, Function.Injective (markedEvaluation X J a x T)) ∧
    ∃ Y : Over A.left, Smooth Y.hom ∧
      Nonempty (rigidifiedClasses X J a x ≅ (schemeYoneda A.left).obj Y) := by
  constructor
  · rintro ⟨Q⟩
    exact ⟨fun T => (rigidified_thin_iff X J a x T).mp (Q.thin T), Q.group.X, Q.smooth,
      ⟨Q.represents⟩⟩
  · rintro ⟨he, Y, hY, ⟨i⟩⟩
    exact ⟨ofScheme X J a x Y i hY he⟩

end Langlands.Ngo.Hitchin.RigidifiedRepresentation
