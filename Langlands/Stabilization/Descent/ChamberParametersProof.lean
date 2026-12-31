import Langlands.Stabilization.Descent.ChamberParameters

/-! # Normalization by a unique Weyl correction -/

noncomputable section

namespace Langlands.Stabilization.Descent.StableParameters

open Field

variable {k : Type} [Field k] {C : Coordinates k} {p q r : Pair C}

theorem Related.refl (p : Pair C) : Related p p :=
  ⟨1, by simp, fun σ => ⟨1, (C.central p.mu).one_mem, by simp⟩⟩

theorem Related.symm (h : Related p q) : Related q p := by
  obtain ⟨w, hw, h⟩ := h
  have hi : C.act w⁻¹ q.mu = p.mu := by
    rw [← hw, ← Equiv.Perm.mul_apply, ← map_mul, inv_mul_cancel]
    simp
  refine ⟨w⁻¹, hi, fun σ => ?_⟩
  obtain ⟨a, ha, he⟩ := h σ
  refine ⟨w⁻¹ * a⁻¹ * (w⁻¹)⁻¹, hi ▸ C.conjugate q.mu w⁻¹ a⁻¹ (Subgroup.inv_mem _ ha), ?_⟩
  rw [he, inv_inv, map_inv]
  group

theorem Related.trans (h : Related p q) (g : Related q r) : Related p r := by
  obtain ⟨w, hw, h⟩ := h
  obtain ⟨v, hv, g⟩ := g
  refine ⟨v * w, by rw [map_mul, Equiv.Perm.mul_apply, hw, hv], fun σ => ?_⟩
  obtain ⟨a, ha, he⟩ := h σ
  obtain ⟨b, hb, hf⟩ := g σ
  refine ⟨b * (v * a * v⁻¹), (C.central r.mu).mul_mem hb (hv ▸ C.conjugate _ _ _ ha), ?_⟩
  rw [hf, he, mul_inv_rev, map_mul]
  group

theorem Pair.classOf_eq_iff (p q : Pair C) : p.classOf = q.classOf ↔ Related p q := by
  let test : Stab C → Prop := Quot.lift (Related p) (fun _ _ h =>
    propext ⟨fun g => g.trans h, fun g => g.trans h.symm⟩)
  refine ⟨fun h => ?_, Quot.sound⟩
  change test q.classOf
  rw [← h]
  exact Related.refl p

namespace Chambers

variable {H : Chambers C} {m n t : C.Mu} {w v : C.W}

theorem carries_one (H : Chambers C) (m : C.Mu) : H.Carries 1 m m := by
  simp [Carries]

theorem Carries.mul (hv : H.Carries v n t) (hw : H.Carries w m n) :
    H.Carries (v * w) m t := by
  refine ⟨by rw [map_mul, Equiv.Perm.mul_apply, hw.1, hv.1], ?_⟩
  rw [map_mul]
  change (H.weyl v ∘ H.weyl w) '' H.positive m = _
  rw [Set.image_comp, hw.2, hv.2]

theorem Carries.gal (hw : H.Carries w m n) (σ : absoluteGaloisGroup k) :
    H.Carries (C.gal σ w) (C.base σ m) (C.base σ n) := by
  refine ⟨by rw [← C.compatible, hw.1], ?_⟩
  have com : H.weyl (C.gal σ w) ∘ H.galois σ = H.galois σ ∘ H.weyl w :=
    funext fun i => (H.compatible σ w i).symm
  rw [← H.based σ m, ← H.based σ n, ← Set.image_comp, com, Set.image_comp, hw.2]

def correct (H : Chambers C) (n : C.Mu) (w : C.W) : C.W :=
  (H.adjust n w).exists.choose.val * w

theorem correct_mem (H : Chambers C) (n : C.Mu) (w : C.W) :
    H.correct n w * w⁻¹ ∈ C.central n := by
  rw [correct, mul_inv_cancel_right]
  exact (H.adjust n w).exists.choose.property

theorem correct_carries (H : Chambers C) (hw : C.act w m = n) :
    H.Carries (H.correct n w) m n := by
  subst n
  constructor
  · rw [correct, map_mul, Equiv.Perm.mul_apply]
    exact H.fixed _ _ (H.adjust (C.act w m) w).exists.choose.property
  · have h := (H.adjust (C.act w m) w).exists.choose_spec
    change H.weyl (H.correct (C.act w m) w) '' H.positive (C.act w⁻¹ (C.act w m)) =
      H.positive (C.act w m) at h
    rw [← Equiv.Perm.mul_apply, ← map_mul, inv_mul_cancel, map_one, Equiv.Perm.one_apply] at h
    exact h

theorem Carries.unique (hv : H.Carries v m n) (hw : C.act w m = n)
    (hc : v * w⁻¹ ∈ C.central n) : v = H.correct n w := by
  have hi : C.act w⁻¹ n = m := by
    rw [← hw, ← Equiv.Perm.mul_apply, ← map_mul, inv_mul_cancel]
    simp
  have e : (⟨v * w⁻¹, hc⟩ : C.central n) = (H.adjust n w).exists.choose := by
    apply (H.adjust n w).unique _ (H.adjust n w).exists.choose_spec
    change H.weyl (v * w⁻¹ * w) '' H.positive (C.act w⁻¹ n) = _
    rw [inv_mul_cancel_right, hi, hv.2]
  rw [correct, ← e]
  exact (inv_mul_cancel_right _ _).symm

theorem correction_cocycle (H : Chambers C) (p : Pair C) (σ τ : absoluteGaloisGroup k) :
    H.correct p.mu (p.omega (σ * τ)) =
      H.correct p.mu (p.omega σ) * C.gal σ (H.correct p.mu (p.omega τ)) := by
  have hσ := H.correct_carries (p.fixes σ)
  have hτ := (H.correct_carries (p.fixes τ)).gal σ
  have h := hσ.mul hτ
  rw [← Equiv.Perm.mul_apply, ← map_mul] at h
  symm
  apply h.unique (p.fixes (σ * τ))
  have h₁ := H.correct_mem p.mu (p.omega σ)
  have h₂ := H.equivariant σ _ _ (H.correct_mem p.mu (p.omega τ))
  have h₃ := C.conjugate _ (p.omega σ) _ h₂
  rw [p.fixes] at h₃
  rw [p.cocycle, mul_inv_rev, ← mul_assoc, mul_assoc (H.correct _ _), ← map_inv, ← map_mul]
  convert (C.central p.mu).mul_mem h₁ h₃ using 1
  group

def normalize (H : Chambers C) (p : Pair C) : Pair C where
  mu := p.mu
  omega σ := H.correct p.mu (p.omega σ)
  continuous := p.continuous.comp (H.correct p.mu)
  cocycle := H.correction_cocycle p
  fixes σ := (H.correct_carries (p.fixes σ)).1

theorem normalize_normalized (H : Chambers C) (p : Pair C) : H.Normalized (H.normalize p) :=
  fun σ => H.correct_carries (p.fixes σ)

theorem Normalized.eq_normalize (hq : H.Normalized q) (he : q.mu = p.mu)
    (ha : ∀ σ, q.omega σ * (p.omega σ)⁻¹ ∈ C.central p.mu) : q = H.normalize p := by
  have eq : q.omega = (H.normalize p).omega := by
    funext σ
    have h := hq σ
    rw [he] at h
    exact h.unique (p.fixes σ) (ha σ)
  cases p
  cases q
  simp only [normalize] at eq he ⊢
  cases he
  cases eq
  rfl

theorem normalize_classOf (H : Chambers C) (p : Pair C) : (H.normalize p).classOf = p.classOf := by
  symm
  apply Quot.sound
  refine ⟨1, by simp [normalize], fun σ => ⟨_, H.correct_mem p.mu (p.omega σ), ?_⟩⟩
  simp [normalize]

theorem central_fibre (H : Chambers C) (p : Pair C)
    (hf : ∀ w, C.act w p.mu = p.mu) (hc : C.central p.mu = ⊤) :
    H.fibre p.classOf = {H.normalize p} ∧ ∀ σ, (H.normalize p).omega σ = 1 := by
  constructor
  · ext q
    rw [Set.mem_singleton_iff]
    refine ⟨fun h => ?_, fun e => e.symm ▸ ⟨H.normalize_normalized p, H.normalize_classOf p⟩⟩
    obtain ⟨w, hw, _⟩ := (p.classOf_eq_iff q).mp h.2.symm
    exact h.1.eq_normalize ((hf w).symm.trans hw).symm (fun σ => by rw [hc]; exact Subgroup.mem_top _)
  · intro σ
    have he : C.base σ p.mu = p.mu := (C.act (p.omega σ)).injective
      ((p.fixes σ).trans (hf _).symm)
    have h := H.carries_one p.mu
    have h' : H.Carries 1 (C.base σ p.mu) p.mu := by rw [he]; exact h
    exact (h'.unique (p.fixes σ) (by rw [hc]; exact Subgroup.mem_top _)).symm

end Chambers

theorem chamberParameters : ChamberParametersStatement := by
  intro k _ C H
  refine ⟨Pair.classOf_eq_iff, fun p => ⟨H.normalize p,
    ⟨H.normalize_normalized p, rfl, fun σ => H.correct_mem _ _⟩,
    fun q h => h.1.eq_normalize h.2.1 h.2.2⟩, ?_, ?_⟩
  · intro z
    induction z using Quot.inductionOn with
    | _ p => exact ⟨H.normalize p, H.normalize_normalized p, H.normalize_classOf p⟩
  · intro p hf hc
    exact ⟨H.normalize p, (H.central_fibre p hf hc).1, rfl, (H.central_fibre p hf hc).2⟩

end Langlands.Stabilization.Descent.StableParameters
