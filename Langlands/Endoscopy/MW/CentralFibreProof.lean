import Langlands.Endoscopy.MW.CentralFibre
import Langlands.Endoscopy.MW.PinnedTwistProof
import Langlands.GroupScheme.SchemeActionRationalPoints
import Langlands.AlgebraicGeometry.SmoothReducedProof

/-! # Central coordinates on the fibre of a pinned automorphism -/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.MW
open SimultaneousTransfer

universe u

namespace CentralFibre

section Geometric
variable {k : Type u} [Field k] [IsAlgClosed k]
  {G : GroupScheme (Spec (CommRingCat.of k))}
  [IsAffineHom G.X.hom] (p : SplitPinning G)

theorem pinned_rigid (a : p.Iso p) :
    a = p.isoOfBasedRootDatumAut (pinningProjection p (Aut.of a.groupIso)) := by
  have hb (χ : characterLattice p.torus) :
      χ ∈ p.rootDatum.root '' p.base.support ↔
        a.torusIso.inv ≫ χ ∈ p.rootDatum.root '' p.base.support := by
    change _ ↔ characterLattice.congr a.torusIso χ ∈ _
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact ⟨_, (a.simple_iff i).mp hi, (a.root_eq i).symm⟩
    · rintro ⟨i, hi, he⟩
      obtain ⟨j, rfl⟩ := a.indexEquiv.surjective i
      exact ⟨j, (a.simple_iff j).mpr hi,
        (characterLattice.congr a.torusIso).injective ((a.root_eq j).trans he)⟩
  have hw := pinningProjection.weights p a.groupIso a.torusIso a.square hb
  apply SplitPinning.eq_isoOfRootDatumEquiv
  · ext χ
    exact (hw χ).symm
  · ext i
    apply p.rootDatum.root.injective
    rw [← a.root_eq, ← (pinningProjection p (Aut.of a.groupIso)).val.root_weightMap_apply]
    exact (hw _).symm

variable [LocallyOfFiniteType G.X.hom] (α : G ≅ G)

theorem preserves (x : rationalPoints G) :
    (∀ g, x * rationalPoints.mapEquiv α g = pinned p α g * x) ↔
      adjointAt α x = (p.basedRootDatumAutLift (pinningProjection p (Aut.of α))).asIso := by
  let L := (p.basedRootDatumAutLift (pinningProjection p (Aut.of α))).asIso
  have h (g : rationalPoints G) :
      x * rationalPoints.mapEquiv α g = pinned p α g * x ↔
      g ≫ (adjointAt α x).hom.hom.hom = g ≫ L.hom.hom.hom := by
    rw [adjointAt, Iso.trans_hom, Grp.comp_hom_hom, ← Category.assoc,
      comp_innerIso_hom, constantPoint_self, mul_inv_eq_iff_eq_mul]
    rfl
  simp only [h]
  constructor
  · intro hx
    have : Smooth G.X.hom := p.isConnectedReductive.smooth
    have : IsReduced G.X.left :=
      Langlands.AlgebraicGeometry.SmoothReducedProof.isReduced_of_smooth_over_field k _ G.X.hom
    apply Iso.ext
    apply Grp.hom_ext
    exact hom_ext_rationalPoints hx
  · intro he g
    rw [he]

theorem fibre_iff (x : rationalPoints G) :
    (∀ g, x * rationalPoints.mapEquiv α g = pinned p α g * x) ↔
      ∃ a : p.Iso p, a.groupIso = adjointAt α x := by
  rw [preserves]
  constructor
  · intro hx
    exact ⟨p.isoOfBasedRootDatumAut _, hx.symm⟩
  · rintro ⟨a, ha⟩
    have h := congrArg SplitPinning.Iso.groupIso (pinned_rigid p a)
    rw [ha, adjointAt, pinningProjection.translate] at h
    exact h

theorem exists_fibre :
    Nonempty (Fibre (rationalPoints.mapEquiv α) (pinned p α)) := by
  obtain ⟨x, hx⟩ := (pinningProjection.correction p α _).mpr rfl
  exact ⟨x, (preserves p α x).mpr hx⟩

end Geometric

open scoped IsMulCommutative

variable {X : Type u} [Group X] {θ P : MulAut X}

def translate (z : Subgroup.center X) (x : Fibre θ P) : Fibre θ P :=
  ⟨z.val * x.val, fun g => by
    rw [mul_assoc, x.property, ← mul_assoc, ← Subgroup.mem_center_iff.mp z.property, mul_assoc]⟩

/-- Division on the left torsor. -/
def ratio (x e : Fibre θ P) : Subgroup.center X :=
  ⟨x.val * e.val⁻¹, Subgroup.mem_center_iff.mpr fun g => by
    obtain ⟨a, rfl⟩ := P.surjective g
    apply mul_right_cancel (b := e.val)
    rw [mul_assoc, inv_mul_cancel_right, mul_assoc _ (P a), ← e.property,
      ← mul_assoc, inv_mul_cancel_right, x.property]⟩

theorem ratio_translate (e x : Fibre θ P) (z : Subgroup.center X) :
    ratio (translate z x) e = z * ratio x e :=
  Subtype.ext (mul_assoc _ _ _)

def coordinate (e : Fibre θ P) : Fibre θ P ≃ Subgroup.center X where
  toFun x := ratio x e
  invFun z := translate z e
  left_inv _ := Subtype.ext (inv_mul_cancel_right _ _)
  right_inv _ := Subtype.ext (mul_inv_cancel_right _ _)

theorem related_iff (e x y : Fibre θ P) :
    Related θ P x y ↔ (ratio x e : Coinvariants θ) = ratio y e := by
  rw [eq_comm, QuotientGroup.eq_iff_div_mem]
  change (∃ z : Subgroup.center X, _ ) ↔ ∃ z, difference θ z = ratio y e / ratio x e
  apply exists_congr
  intro z
  rw [div_eq_mul_inv, eq_mul_inv_iff_mul_eq, ← ratio_translate]
  have hi : Function.Injective (fun x : Fibre θ P => ratio x e) := (coordinate e).injective
  rw [hi.eq_iff, Subtype.ext_iff]
  change _ ↔ (z.val / θ z.val) * x.val = y.val
  have h : x.val * (θ z.val)⁻¹ = (θ z.val)⁻¹ * x.val :=
    Subgroup.mem_center_iff.mp ((Subgroup.centerCongr θ z)⁻¹).property x.val
  rw [div_eq_mul_inv, mul_assoc, mul_assoc, h]

def quotientCoordinate (e : Fibre θ P) : Classes θ P ≃ Coinvariants θ :=
  let f : Classes θ P → Coinvariants θ :=
    Quot.lift (fun x => (ratio x e : Coinvariants θ)) (fun x y => (related_iff e x y).mp)
  Equiv.ofBijective f (by
    constructor
    · intro a b
      refine Quot.inductionOn a fun x => Quot.inductionOn b fun y h => ?_
      exact Quot.sound ((related_iff e x y).mpr h)
    · intro a
      obtain ⟨z, rfl⟩ := QuotientGroup.mk_surjective a
      exact ⟨classOf ((coordinate e).symm z),
        congrArg (fun t : Subgroup.center X => (t : Coinvariants θ))
          ((coordinate e).apply_symm_apply z)⟩)

theorem class_eq (x y : Fibre θ P) : classOf x = classOf y ↔ Related θ P x y := by
  rw [← (quotientCoordinate x).injective.eq_iff, related_iff x]
  rfl

private def pull {Y H : Type u} [Group H] (c : Y ≃ H) (s : MulAut H) :
    TwistedSpace H Y where
  nonempty := ⟨c.symm 1⟩
  left z x := c.symm (z * c x)
  right x z := c.symm (c x * s z)
  one_left x := by simp
  right_one x := by simp
  mul_left z w x := by simp [mul_assoc]
  right_mul x z w := by simp [mul_assoc]
  commute z x w := by simp [mul_assoc]
  left_bijective x := c.symm.bijective.comp (Equiv.mulRight (c x)).bijective
  right_bijective x :=
    c.symm.bijective.comp ((Equiv.mulLeft (c x)).bijective.comp s.bijective)

def fibreSpace (e : Fibre θ P) := pull (coordinate e) (Subgroup.centerCongr θ)
def classSpace (e : Fibre θ P) := pull (quotientCoordinate e) (MulEquiv.refl _)

theorem fibre_left (e x : Fibre θ P) (z : Subgroup.center X) :
    (fibreSpace e).left z x = translate z x := by
  apply (coordinate e).injective
  change coordinate e ((coordinate e).symm _) = _
  rw [Equiv.apply_symm_apply]
  exact (ratio_translate e x z).symm

theorem fibre_right (e x : Fibre θ P) (z : Subgroup.center X) :
    (fibreSpace e).right x z = translate (Subgroup.centerCongr θ z) x := by
  apply (coordinate e).injective
  change coordinate e ((coordinate e).symm _) = _
  rw [Equiv.apply_symm_apply, mul_comm]
  exact (ratio_translate e x _).symm

theorem class_left (e x : Fibre θ P) (z : Subgroup.center X) :
    (classSpace e).left z (classOf x) = classOf (translate z x) := by
  apply (quotientCoordinate e).injective
  change quotientCoordinate e ((quotientCoordinate e).symm _) = _
  rw [Equiv.apply_symm_apply]
  exact congrArg (fun t : Subgroup.center X => (t : Coinvariants θ)) (ratio_translate e x z).symm

theorem class_right (e x : Fibre θ P) (z : Subgroup.center X) :
    (classSpace e).right (classOf x) z = (classSpace e).left z (classOf x) := by
  change (quotientCoordinate e).symm (_ * (z : Coinvariants θ)) =
    (quotientCoordinate e).symm ((z : Coinvariants θ) * _)
  rw [mul_comm]

end CentralFibre

open CentralFibre

theorem centralFibre : CentralFibreStatement.{u} := by
  refine ⟨fun p α => ⟨exists_fibre p α, fibre_iff p α⟩, ?_⟩
  rintro X _ θ P ⟨e⟩
  refine ⟨class_eq, fibreSpace e, classSpace e, ?_⟩
  intro z x
  rw [fibre_left, fibre_right, class_right, class_left]
  refine ⟨rfl, (Subgroup.mem_center_iff.mp (Subgroup.centerCongr θ z).property x.val).symm,
    rfl, ?_, rfl⟩
  symm
  apply Quot.sound
  refine ⟨z, ?_⟩
  change z.val * (θ z.val * x.val) * (θ z.val)⁻¹ = z.val * x.val
  have h : x.val * θ z.val = θ z.val * x.val :=
    Subgroup.mem_center_iff.mp (Subgroup.centerCongr θ z).property x.val
  rw [← h, ← mul_assoc, mul_inv_cancel_right]

end Langlands.Endoscopy.MW
