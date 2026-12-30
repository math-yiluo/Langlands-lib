import Langlands.Endoscopy.Tempered.CriticalSimpleStatement
import Langlands.Endoscopy.Rigid.PairingKernelProof
import Langlands.Stabilization.Coefficient.DeltaProof

/-! # Cyclic images of the Galois actions on the two centre modules -/

noncomputable section
set_option autoImplicit false
open scoped Classical

namespace Langlands.Endoscopy.Tempered
open Data Parameter Multiplicative Langlands.Stabilization.Coefficient
open Langlands.Stabilization.StandardModel Langlands.Stabilization.Global

universe u
namespace CriticalTrace
variable {W : Type u} [Group W] {L : TwistedMatrixLGroup W}

/-- In either matrix model a subgroup of index one or two has lifts
centralizing the ambient dual. -/
private theorem smallLifts (h : ClassicalGLTwist L) :
    ∃ H : Subgroup W, (H.index = 1 ∨ H.index = 2) ∧
      ∀ w ∈ H, ∃ g : ComplexGL L.n, (g, w) ∈ L.group ∧
        ∀ z ∈ L.dual, g * z = z * g := by
  obtain ⟨n, _, split | quadratic⟩ := h
  · obtain ⟨e, _, hl, _⟩ := split
    refine ⟨⊤, Or.inl Subgroup.index_top, fun w _ => ?_⟩
    obtain ⟨g, hg, act⟩ := hl w
    refine ⟨g, hg, fun z hz => ?_⟩
    obtain ⟨x, hx⟩ := e.surjective ⟨z, hz⟩
    have eq : g * (e x).val * g⁻¹ = (e x).val := act x
    rw [hx] at eq
    exact mul_inv_eq_iff_eq_mul.mp eq
  · obtain ⟨H, hH, e, _, hl, _⟩ := quadratic
    refine ⟨H, Or.inr hH, fun w hw => ?_⟩
    obtain ⟨g, hg, act⟩ := hl w
    refine ⟨g, hg, fun z hz => ?_⟩
    obtain ⟨x, hx⟩ := e.surjective ⟨z, hz⟩
    have eq := act x
    simp only [hw, ↓reduceIte, hx] at eq
    exact mul_inv_eq_iff_eq_mul.mp eq

/-- Any two ambient lifts of the same element act identically on the
ambient dual centre. -/
private theorem allLifts {g : ComplexGL L.n} {w : W} (hg : (g,w) ∈ L.group)
    (hc : ∀ z ∈ L.dual, g * z = z * g) {b : ComplexGL L.n × W}
    (hb : b ∈ L.group) (hw : b.2 = w) {z : ComplexGL L.n}
    (hz : z ∈ center L.toMatrixLGroup) : b.1 * z = z * b.1 := by
  have h : b.1 * g⁻¹ ∈ L.dual := by
    change (b.1 * g⁻¹, (1 : W)) ∈ L.group
    have he : (b.1 * g⁻¹, (1 : W)) = b * (g, w)⁻¹ := Prod.ext rfl (by simp [hw])
    rw [he]
    exact L.group.mul_mem hb (L.group.inv_mem hg)
  have hd := Subgroup.mem_centralizer_iff.mp hz.2 _ h
  have hp := (show Commute (b.1 * g⁻¹) z from hd).mul_left (hc z hz.1)
  simpa only [inv_mul_cancel_right] using hp.eq

variable {F : Type} [Field F]
  {p : W →* Gal(AlgebraicClosure F/F)} {B : Subgroup (ComplexGL L.n × W)}
  {Z : Subgroup (ComplexGL L.n)}

private theorem cyclicCentre (C : CentreModel p B Z) (hd : DenseRange p)
    (hB : B ≤ L.group) (hl : ∀ w, ∃ b ∈ B, b.2 = w) (hz : Z ≤ center L.toMatrixLGroup)
    (gl : ClassicalGLTwist L) : IsCyclic (Gal(AlgebraicClosure F/F) ⧸ C.ρ.ker) := by
  obtain ⟨H, small, lifts⟩ := smallLifts gl
  let : H.Normal := small.elim Subgroup.normal_of_index_eq_one Subgroup.normal_of_index_eq_two
  let : IsCyclic (W ⧸ H) :=
    isCyclic_of_card_dvd_prime (p := 2) ((Nat.dvd_prime Nat.prime_two).mpr small)
  let q := (QuotientGroup.mk' C.ρ.ker).comp p
  have surj : Function.Surjective q := by
    intro y
    induction y using QuotientGroup.induction_on with
    | _ σ =>
      have ho := C.smooth.preimage (show Continuous (fun τ => σ⁻¹ * τ) from
        continuous_const.mul continuous_id)
      obtain ⟨w, hw⟩ := hd.exists_mem_open ho ⟨σ, by
        change σ⁻¹ * σ ∈ C.ρ.ker
        rw [inv_mul_cancel]
        exact C.ρ.ker.one_mem⟩
      exact ⟨w, (QuotientGroup.eq.mpr (show σ⁻¹ * p w ∈ C.ρ.ker from hw)).symm⟩
  have ker : H ≤ q.ker := by
    intro w hw
    obtain ⟨g, hg, hc⟩ := lifts w hw
    obtain ⟨b, hb, hbw⟩ := hl w
    refine MonoidHom.mem_ker.mpr ((QuotientGroup.eq_one_iff (p w)).mpr ?_)
    refine MonoidHom.mem_ker.mpr (LinearMap.ext fun m => ?_)
    change C.ρ (p w) m = m
    apply sub_eq_zero.mp
    apply Rigid.PairingKernel.eq_zero_of_forall_character
    intro χ
    obtain ⟨z, rfl⟩ := C.eval.surjective χ
    obtain ⟨y, hy, act⟩ := C.action b hb z
    have heq : y = z := Subtype.ext (by
      rw [hy, allLifts hg hc (hB hb) hbw (hz z.property), mul_inv_cancel_right])
    subst y
    rw [hbw] at act
    rw [ofAdd_sub, map_div, act, div_self']
  apply isCyclic_of_surjective (QuotientGroup.lift H q ker)
  intro y
  obtain ⟨w, rfl⟩ := surj y
  exact ⟨w, rfl⟩

end CriticalTrace

theorem criticalSimple : CriticalSimpleStatement.{u} := by
  intro W _ _ F _ _ L a D A gl hz fin
  obtain ⟨c, _, hsec⟩ := D.split
  have hl : ∀ w, ∃ b ∈ D.group, b.2 = w := fun w => ⟨c w, hsec w⟩
  refine ⟨gl, fun _ h => Delta.center_inf_fixedH_le D ⟨hz (Delta.fixedH_le_centreH D h), h⟩,
    CriticalTrace.cyclicCentre (L := L) A.G A.dense le_rfl ?_ le_rfl gl,
    CriticalTrace.cyclicCentre (L := L) A.H A.dense D.le hl hz gl, fin⟩
  exact fun w => ⟨c w, D.le (hsec w).1, (hsec w).2⟩

end Langlands.Endoscopy.Tempered
