import Langlands.Endoscopy.MW.CentralClass

/-! # Detecting central classes in matrix coordinates -/

noncomputable section
namespace Langlands.Endoscopy.MW
open Nonstandard Generic Parameter

variable (D : BasedDatum.{0,0,0}) {W : Type} [Group W] [TopologicalSpace W]
  (s : W →* MulAut (dualCentre D))

lemma centralClass_eq_iff (a b : centralCocycles D s) :
    centralClass D s a = centralClass D s b ↔
      ∃ z : dualCentre D, ∀ w, b.val w = a.val w * (z * s w z⁻¹) := by
  rw [centralClass, QuotientGroup.mk'_apply, QuotientGroup.mk'_apply, QuotientGroup.eq]
  change (∃ z, coboundary D s z = a.val⁻¹ * b.val) ↔ _
  constructor
  · rintro ⟨z, hz⟩
    refine ⟨z, fun w => ?_⟩
    change b.val w = a.val w * coboundary D s z w
    rw [hz, Pi.mul_apply, Pi.inv_apply, mul_inv_cancel_left]
  · rintro ⟨z, hz⟩
    refine ⟨z, funext fun w => ?_⟩
    rw [Pi.mul_apply, Pi.inv_apply, hz, inv_mul_cancel_left]
    rfl

namespace CentreCoordinates
variable {D s} {L : MatrixLGroup W} (C : CentreCoordinates D s L)

/-- The central matrix representing a torus point. -/
def matrix : dualCentre D →* ComplexGL L.n :=
  (Data.center L).subtype.comp C.equiv.toMonoidHom

lemma injective : Function.Injective C.matrix :=
  fun _ _ h => C.equiv.injective (Subtype.ext h)

lemma act (x) (hx : x ∈ L.group) (z : dualCentre D) :
    C.matrix (s x.2 z) = x.1 * C.matrix z * x.1⁻¹ := C.action x hx z

lemma cocycle_iff (f : W → ComplexGL L.n) : Data.IsCocycle L f ↔
    ∃! a : centralCocycles D s, ∀ w, C.matrix (a.val w) = f w := by
  constructor
  · rintro ⟨hc, hz, h⟩
    let a := fun w => C.equiv.symm ⟨f w, hz w⟩
    have he (w) : C.matrix (a w) = f w := congrArg Subtype.val (C.equiv.apply_symm_apply _)
    have ha : a ∈ centralCocycles D s := by
      refine ⟨(C.topology a).mpr ?_, ?_⟩
      · change Continuous (fun w => C.matrix (a w))
        simp only [he]
        exact hc
      · intro v w
        obtain ⟨g, hg⟩ := C.onto v
        apply C.injective
        rw [map_mul, show C.matrix (s v (a w)) = g * C.matrix (a w) * g⁻¹ from C.act _ hg _,
          he, he, he]
        exact h _ hg w
    refine ⟨⟨a, ha⟩, he, fun b hb => Subtype.ext (funext fun w => ?_)⟩
    exact C.injective ((hb w).trans (he w).symm)
  · rintro ⟨a, ha, _⟩
    rw [← funext ha]
    refine ⟨(C.topology a.val).mp a.property.1, fun w => (C.equiv (a.val w)).property, ?_⟩
    intro x hx w
    dsimp only
    rw [a.property.2, map_mul, C.act x hx]

lemma cohomologous_iff (a b : centralCocycles D s) :
    centralClass D s a = centralClass D s b ↔
      Data.Cohomologous L (fun w => C.matrix (a.val w)) (fun w => C.matrix (b.val w)) := by
  rw [centralClass_eq_iff]
  constructor
  · rintro ⟨z, hz⟩
    refine ⟨C.matrix z, (C.equiv z).property, fun x hx => ?_⟩
    dsimp only
    rw [hz, map_mul, map_mul, C.act x hx, map_inv]
  · rintro ⟨g, hg, h⟩
    let z := C.equiv.symm ⟨g, hg⟩
    have he : C.matrix z = g := congrArg Subtype.val (C.equiv.apply_symm_apply _)
    refine ⟨z, fun w => ?_⟩
    obtain ⟨r, hr⟩ := C.onto w
    apply C.injective
    rw [map_mul, map_mul, show C.matrix (s w z⁻¹) = r * C.matrix z⁻¹ * r⁻¹ from C.act _ hr _,
      map_inv, he]
    exact h _ hr

end CentreCoordinates

theorem centralClass_spec : CentralClassStatement := by
  intro D W _ _ s
  exact ⟨QuotientGroup.mk'_surjective _, centralClass_eq_iff D s,
    fun _ C => ⟨C.cocycle_iff, C.cohomologous_iff⟩⟩

end Langlands.Endoscopy.MW
