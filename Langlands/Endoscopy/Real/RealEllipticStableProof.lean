import Langlands.Endoscopy.Real.RealEllipticStableStatement

/-! # Complex intertwiners of marked real elliptic embeddings -/

noncomputable section

namespace Langlands.Endoscopy.Real

open EvenOrthogonal EllipticCohomology EllipticPlanes

namespace EllipticPlanes

variable {m : ℕ}

private theorem cross_single (i : Half m) (w : ℂ × ℂ) (x : Pairs m) :
    cross (Pi.single i w) x = w.1 * (x i).2 + w.2 * (x i).1 := by
  unfold cross
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    simp [hji]
  · simp

variable (A : Pairs m ≃ₗ[ℂ] Pairs m)
    (hc : ∀ (a : Points m) (x : Pairs m), A (scale a x) = scale a (A x))

include hc in
private theorem image_axis (i : Half m) (u : ℂˣ) (w : ℂ × ℂ)
    (hw : pairScale u w = (2 : ℂ) • w) :
    ∃ z : ℂ × ℂ, A (Pi.single i w) = Pi.single i z ∧ pairScale u z = (2 : ℂ) • z := by
  let a : Points m := fun j => if j = i then u else 1
  have he : scale a (Pi.single i w) = (2 : ℂ) • (Pi.single i w : Pairs m) := by
    funext j
    by_cases h : j = i
    · subst j
      simpa [scale, a] using hw
    · simp [scale, a, h, pairScale]
  have h := hc a (Pi.single i w)
  rw [he, map_smul] at h
  refine ⟨A (Pi.single i w) i, ?_, ?_⟩
  · funext j
    by_cases hji : j = i
    · simp [hji]
    · have hj := congrFun h j
      rw [Pi.single_eq_of_ne hji]
      have hh : (2 : ℂ) • A (Pi.single i w) j = A (Pi.single i w) j := by
        simpa [scale, pairScale, a, hji] using hj
      rwa [two_smul, add_eq_right] at hh
  · simpa [scale, a] using (congrFun h i).symm

include hc in
private theorem scale_at (hp : ∀ x y, cross (A x) (A y) = cross x y) (i : Half m) :
    ∃ u : ℂˣ, ∀ x, A x i = pairScale u (x i) := by
  let b : ℂˣ := Units.mk0 2 (by norm_num)
  obtain ⟨p, hp₁, hp₂⟩ := image_axis A hc i b (1, 0) (by simp [pairScale, b])
  obtain ⟨q, hq₁, hq₂⟩ := image_axis A hc i b⁻¹ (0, 1) (by simp [pairScale, b])
  have hne : (b⁻¹).val ≠ 2 := by norm_num [b]
  have h₂ : p.2 = 0 := by
    have h : (b⁻¹).val * p.2 = 2 * p.2 := congrArg Prod.snd hp₂
    exact (mul_eq_mul_right_iff.mp h).resolve_left hne
  have h₁ : q.1 = 0 := by
    have h : (b⁻¹).val * q.1 = 2 * q.1 := congrArg Prod.fst hq₂
    exact (mul_eq_mul_right_iff.mp h).resolve_left hne
  have hm : p.1 * q.2 = 1 := by
    have h := hp (Pi.single i (1, 0)) (Pi.single i (0, 1))
    rw [hp₁, hq₁, cross_single, cross_single] at h
    simpa [h₂] using h
  refine ⟨⟨p.1, q.2, hm, (mul_comm _ _).trans hm⟩, ?_⟩
  intro x
  apply Prod.ext
  · have h := hp (Pi.single i (0, 1)) x
    rw [hq₁, cross_single, cross_single] at h
    have hx : q.2 * (A x i).1 = (x i).1 := by simpa [h₁] using h
    change (A x i).1 = p.1 * (x i).1
    rw [← hx, ← mul_assoc, hm, one_mul]
  · have h := hp (Pi.single i (1, 0)) x
    rw [hp₁, cross_single, cross_single] at h
    have hx : p.1 * (A x i).2 = (x i).2 := by simpa [h₂] using h
    change (A x i).2 = q.2 * (x i).2
    rw [← hx, ← mul_assoc, mul_comm q.2, hm, one_mul]

end EllipticPlanes

theorem realEllipticStable : RealEllipticStableStatement := by
  intro m d s t e f E F g hg
  let A := E.coord.symm.trans (g.val.trans F.coord)
  have hc (a : Points m) (x : Pairs m) : A (scale a x) = scale a (A x) := by
    obtain ⟨v, rfl⟩ := E.coord.surjective x
    change F.coord (g.val (E.coord.symm (scale a (E.coord v)))) =
      scale a (F.coord (g.val (E.coord.symm (E.coord v))))
    rw [← E.rotate_apply, E.coord.symm_apply_apply, E.coord.symm_apply_apply, ← F.rotate_apply]
    exact congrArg (fun k : full m (complexUnit d) => F.coord (k.val v)) (hg a)
  have hp (x y : Pairs m) : cross (A x) (A y) = cross x y := by
    change cross (F.coord (g.val (E.coord.symm x))) (F.coord (g.val (E.coord.symm y))) = _
    rw [F.isometry]
    have h : pairing m (complexUnit d) (g.val (E.coord.symm x)) (g.val (E.coord.symm y)) =
        pairing m (complexUnit d) (E.coord.symm x) (E.coord.symm y) := g.property _ _
    rw [h, ← E.isometry, E.coord.apply_symm_apply, E.coord.apply_symm_apply]
  choose a ha using scale_at A hc hp
  have he : g = E.transition F * E.rotate a := by
    apply Subtype.ext
    apply LinearEquiv.ext
    intro v
    apply F.coord.injective
    change F.coord (g.val v) = F.coord ((E.transition F).val ((E.rotate a).val v))
    rw [E.transition_apply, E.rotate_apply]
    have h : A (E.coord v) = scale a (E.coord v) := funext fun i => ha i (E.coord v)
    change F.coord (g.val (E.coord.symm (E.coord v))) = _ at h
    rwa [E.coord.symm_apply_apply] at h
  exact ⟨a, he, fun b hb => E.rotate_injective (mul_left_cancel (hb.symm.trans he))⟩

end Langlands.Endoscopy.Real
