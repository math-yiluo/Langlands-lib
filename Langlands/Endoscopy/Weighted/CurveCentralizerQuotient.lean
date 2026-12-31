import Langlands.Endoscopy.Weighted.AdelicFrameCoordinates
import Langlands.Endoscopy.Weighted.CurveFrameFrobenius

/-! # The centralizer quotient from a curve and its Picard group -/

noncomputable section
universe u t
open CategoryTheory AlgebraicGeometry Filter TopologicalSpace
open scoped CategoryTheory.MonObj CategoryTheory.Obj Classical
open Langlands.GroupScheme Langlands.GroupScheme.GaloisPoint
open Langlands.Ngo Langlands.Ngo.Hitchin Langlands.Ngo.FamilyDisc
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000
set_option synthInstance.maxHeartbeats 160000

namespace Langlands.Endoscopy.Weighted.CurveFrame
open LangSubgroup LangSubgroup.OrbitFamily

variable {k : Type u} [Field k] [Finite k] (X : Over (Spec (.of k)))
  [SmoothOfRelativeDimension 1 X.hom] [IsSeparated X.hom]
  [IsIntegral (geom X)] [NoetherianSpace (geom X)]
  (δ : ∀ x : Places X, Coordinate X x.val)

/-- The frame change for geometric Frobenius. -/
abbrev frobChange := change X (FiniteField.geometricFrobenius k (AlgebraicClosure k)) δ

theorem units_eq (H : GroupScheme (geom X)) :
    (frames X δ).units H = (integralAdeles X δ H).range := by
  ext a
  constructor
  · rintro ⟨d,hd⟩
    exact ⟨d,Subtype.ext hd⟩
  · rintro ⟨d,rfl⟩
    exact ⟨d,rfl⟩

variable {G : Places X → Type u} [∀ i, Group (G i)] {S : ∀ i, LangSubgroup (G i)}
  {J : Places X → Type u} [∀ i, CommGroup (J i)] {I : Places X → Type t}
  {R : OrbitFamily S J I} {H : CommGroupScheme X.left}
  [Smooth (familyGroup X H.toGrp (GeometricPicard.test k)).X.hom]
  (E : R.FrameCoordinates (frames X δ) (familyGroup X H.toGrp (GeometricPicard.test k)))

local notation "H₀" => familyGroup X H.toGrp (GeometricPicard.test k)

/-- The image of the geometric function field points in the chosen local coordinates. -/
def principal : Subgroup R.center :=
  (rationalAdeles X δ H₀).range.comap E.equiv.toMonoidHom

theorem principal_stable {a : R.center} (ha : a ∈ principal X δ E) :
    E.action (frobChange X δ) a ∈ principal X δ E := by
  change E.equiv a ∈ (rationalAdeles X δ H₀).range at ha
  change E.equiv _ ∈ (rationalAdeles X δ H₀).range
  obtain ⟨p,hp⟩ := ha
  rw [E.equiv_action, ← hp]
  exact ⟨_,(act_rational X _ δ H.toGrp p).symm⟩

variable (Z : Subgroup R.center) (hz : principal X δ E ≤ Z)
  (hf : Z ⊔ (MonoidHom.id R.center / E.action (frobChange X δ)).ker = ⊤)

/-- The centralizer with geometric coefficient action and the given degree kernel. -/
def centralizer : FrobeniusCentralizer R.center where
  frob := E.action (frobChange X δ)
  principal := principal X δ E
  stable := principal_stable X δ E
  zeroDegree := Z
  principal_zero := hz
  full := hf

variable (hl : ∀ i, ∀ a ∈ E.level i, ∃ b ∈ E.level i, a * E.localAction (frobChange X δ) i b = b)

/-- Integral Lang on disc sections gives the required cofinite Lang property. -/
def localFrobenius : R.LocalAction (centralizer X δ E Z hz hf) where
  F := E.localAction (frobChange X δ)
  apply := E.action_apply (frobChange X δ)
  lang := E.level_model.mono fun i hi => by rw [← hi]; exact hl i

variable [IsAffineHom (familyGroup X H.toGrp (GeometricPicard.test k)).X.hom]
  (Q : UnframedPicardRepresentation X H)
  (ht : IsTorus ((baseChange (generic X).hom).obj (familyGroup X H.toGrp (GeometricPicard.test k))))

attribute [local instance] UnframedPicardRepresentation.smooth

/-- Present the geometric points of the unframed Picard group by the restricted center. -/
def quotient : GeometricQuotient (localFrobenius X δ E Z hz hf hl) k Q.group where
  level := E.level
  lang i a ha := by
    obtain ⟨b,_,hb⟩ := hl i a ha
    exact ⟨b,hb⟩
  project := (classMap X δ Q).comp E.equiv.toMonoidHom
  onto := (classMap_surjective X δ Q ht).comp E.equiv.surjective
  kernel := by
    rw [← MonoidHom.comap_ker, classMap_ker,
      ← Subgroup.comap_sup_eq _ _ _ E.equiv.surjective, ← units_eq, E.units_comap]
    rfl
  equivariant a := by
    change classMap X δ Q (E.equiv (E.action (frobChange X δ) a)) = _
    rw [E.equiv_action]
    exact classMap_frobenius X δ Q (E.equiv a)

/-- A local class is computed by the component of any torsor with that single transition. -/
theorem localClass_eq (i : Places X) (a : J i) (F : FppfTorsor H₀)
    (h : FrameDiagram.Realizes (L := frames X δ) (Pi.mulSingle i (E.localEquiv i a)) F) :
    (quotient X δ E Z hz hf hl Q ht).localClass i
        ((localFrobenius X δ E Z hz hf hl).component i a) =
      Additive.ofMul (GroupTheory.twistClass (GeometricQuotient.onComponents k Q.group)
        (componentProjection k Q.group (Q.point F))) := by
  rw [GeometricQuotient.localClass_component]
  have he : classMap X δ Q (E.equiv (R.single i a)) = Q.point F := by
    apply classMap_eq
    rw [E.equiv_single]
    convert h using 1
    congr 1
    exact Subsingleton.elim _ _
  rw [← he]
  rfl

end Langlands.Endoscopy.Weighted.CurveFrame
