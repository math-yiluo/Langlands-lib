import Langlands.Endoscopy.Weighted.StableLiftDescent
import Langlands.Endoscopy.Weighted.LiftInversionProof

/-! # Transport of the actual lift cosets and their center indices -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

universe u v w z
variable {T : Type u} {V : Type v} [CommGroup T] [CommGroup V]

/-- Only the intersection of the comparison subgroup with the moving
center matters. The map need not be injective on the torus. -/
structure CenterComparison (f : T →* V) (G M : Subgroup T) (G' M' : Subgroup V) : Prop where
  image : M.map f = M'
  test : ∀ x ∈ M, x ∈ G ↔ f x ∈ G'

namespace CenterComparison
variable {f : T →* V} {G M : Subgroup T} {G' M' : Subgroup V}
  (h : CenterComparison f G M G' M')

include h

theorem index : centerIndex G M = centerIndex G' M' := by
  have hi : G ⊓ M = G'.comap f ⊓ M := by
    ext x
    exact ⟨fun hx => ⟨(h.test x hx.2).mp hx.1, hx.2⟩,
      fun hx => ⟨(h.test x hx.2).mpr hx.1, hx.2⟩⟩
  rw [centerIndex, centerIndex, ← Subgroup.inf_relIndex_right G M, hi,
    Subgroup.inf_relIndex_right, Subgroup.relIndex_comap, h.image]

theorem image_subgroup (h₁ : G ≤ M) (h₂ : G' ≤ M') : G.map f = G' := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact (h.test x (h₁ hx)).mp hx
  · intro hy
    have hm := h₂ hy
    rw [← h.image] at hm
    obtain ⟨x, hx, rfl⟩ := hm
    exact ⟨x, (h.test x hx).mpr hy, rfl⟩

end CenterComparison

namespace LiftCoset

structure Transport (A : LiftCoset T) (B : LiftCoset V) where
  f : T →* V
  parameter : f A.s = B.s
  fixed : CenterComparison f A.fixedG A.fixedM B.fixedG B.fixedM

namespace Transport
variable {A : LiftCoset T} {B : LiftCoset V} (h : A.Transport B)

theorem ambient : A.fixedG.map h.f = B.fixedG :=
  h.fixed.image_subgroup A.fixed_le B.fixed_le

def quotient : T ⧸ A.fixedG →* V ⧸ B.fixedG :=
  QuotientGroup.map _ _ h.f (Subgroup.map_le_iff_le_comap.mp h.ambient.le)

def send (q : A.Lift) : B.Lift := by
  refine ⟨h.quotient q.val, ?_⟩
  obtain ⟨x, hx⟩ := q.property
  have hm : h.f x ∈ B.fixedM := h.fixed.image.le (Subgroup.mem_map_of_mem h.f x.property)
  refine ⟨⟨h.f x, hm⟩, ?_⟩
  rw [← hx, quotient, QuotientGroup.map_mk, map_mul, h.parameter]

theorem send_base : h.send A.base = B.base := by
  apply Subtype.ext
  change h.quotient (QuotientGroup.mk A.s) = QuotientGroup.mk B.s
  rw [quotient, QuotientGroup.map_mk, h.parameter]

theorem bijective : Function.Bijective h.send := by
  constructor
  · intro q r he
    obtain ⟨x, hx⟩ := q.property
    obtain ⟨y, hy⟩ := r.property
    have hq : h.quotient q.val = h.quotient r.val := congrArg Subtype.val he
    rw [← hx, ← hy, quotient, QuotientGroup.map_mk, QuotientGroup.map_mk,
      map_mul, map_mul, QuotientGroup.eq, mul_inv_rev, mul_assoc, inv_mul_cancel_left,
      ← map_inv, ← map_mul] at hq
    apply Subtype.ext
    rw [← hx, ← hy, QuotientGroup.eq, mul_inv_rev, mul_assoc, inv_mul_cancel_left]
    exact (h.fixed.test _ (A.fixedM.mul_mem (A.fixedM.inv_mem x.property) y.property)).mpr hq
  · intro r
    obtain ⟨y, hy⟩ := r.property
    have hm : y.val ∈ A.fixedM.map h.f := h.fixed.image.ge y.property
    obtain ⟨x, hx, he⟩ := hm
    refine ⟨⟨QuotientGroup.mk (A.s * x), ⟨x, hx⟩, rfl⟩, Subtype.ext ?_⟩
    change h.quotient (QuotientGroup.mk (A.s * x)) = r.val
    rw [quotient, QuotientGroup.map_mk, map_mul, h.parameter, he, hy]

def equiv : A.Lift ≃ B.Lift := Equiv.ofBijective h.send h.bijective

end Transport
end LiftCoset

namespace EndoscopicLifts

/-- Transport both fixed centers, the comparison at the Levi, and
the induced centers before testing ellipticity. -/
structure CenterTransport (A : EndoscopicLifts T) (B : EndoscopicLifts V) where
  coset : A.toLiftCoset.Transport B.toLiftCoset
  levi : CenterComparison coset.f A.M A.M' B.M B.M'
  induced : ∀ q, CenterComparison coset.f A.G (A.induced q) B.G (B.induced (coset.send q))

namespace CenterTransport
variable {A : EndoscopicLifts T} {B : EndoscopicLifts V} (h : A.CenterTransport B)

/-- In common coordinates there is no change to the lift coset. -/
def refl (D : EndoscopicLifts T) : D.CenterTransport D where
  coset := ⟨MonoidHom.id _, rfl, ⟨Subgroup.map_id _, fun _ _ => Iff.rfl⟩⟩
  levi := ⟨Subgroup.map_id _, fun _ _ => Iff.rfl⟩
  induced q := by
    have eq : (LiftCoset.Transport.send
        (⟨MonoidHom.id T, rfl, ⟨Subgroup.map_id _, fun _ _ => Iff.rfl⟩⟩ :
          D.toLiftCoset.Transport D.toLiftCoset) q) = q := by
      apply Subtype.ext
      obtain ⟨x, hx⟩ := q.property
      simp only [LiftCoset.Transport.send, LiftCoset.Transport.quotient, ← hx,
        QuotientGroup.map_mk, MonoidHom.id_apply]
    rw [eq]
    exact ⟨Subgroup.map_id _, fun _ _ => Iff.rfl⟩

def lifts : A.inducedElliptic ≃ B.inducedElliptic :=
  Equiv.subtypeEquiv (p := fun q => centerIndex A.G (A.induced q) ≠ 0)
    (q := fun q => centerIndex B.G (B.induced q) ≠ 0) h.coset.equiv fun q =>
      not_congr (congrArg (· = 0) (h.induced q).index |>.to_iff)

theorem ambient (q : A.inducedElliptic) : A.ambientIndex q = B.ambientIndex (h.lifts q) :=
  (h.induced q.val).index

theorem coefficient (q : A.inducedElliptic) : A.coefficient q = B.coefficient (h.lifts q) := by
  rw [EndoscopicLifts.coefficient, EndoscopicLifts.coefficient, h.ambient,
    show A.leviIndex = B.leviIndex from h.levi.index]

theorem inverse_coefficient (q : A.inducedElliptic) :
    A.coefficient q = B.inverse.coefficient (B.invertElliptic (h.lifts q)) :=
  (h.coefficient q).trans (B.coefficient_invertElliptic _).symm

/-- Transport the distinguished base and all proper-lift indices of
one row of stable subtraction. -/
def row {α : Type w} {H : StableTower.{w,z} α} {i : α} (R : TrivialLiftRow H i A) :
    TrivialLiftRow H i B where
  trivial := by rw [← h.coset.parameter, R.trivial, map_one]
  levi := by rw [← h.levi.image, R.levi, h.coset.fixed.image]
  ambient := by
    have he := (h.induced A.toLiftCoset.base).image
    rw [h.coset.send_base, R.ambient, h.coset.ambient] at he
    exact he.symm
  lifts := R.lifts.trans h.lifts
  base := by
    rw [Equiv.trans_apply, R.base]
    exact Subtype.ext h.coset.send_base
  index s := (h.ambient _).symm.trans (R.index s)

end CenterTransport
end EndoscopicLifts
end Langlands.Endoscopy.Weighted
