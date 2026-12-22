import Langlands.Endoscopy.Weighted.RootTransversal

/-! # The norm of the parameter on opposite embeddings -/
noncomputable section
open scoped Classical
namespace Langlands.Endoscopy.Weighted.RootParameter
open LocalClassField Principal RootOrbitUnits RootCharacter

variable {F Ω K : Type} {W : Type*} [Field F] [Field Ω] [NormedField K]
  [Algebra F K] [Algebra F Ω] [Group W] {p : W →* Gal(Ω/F)} {j : K →ₐ[F] Ω}
  {τ : Gal(K/F)} {g : Gauge τ Ω}

theorem back_flip (w : W) (i : K →ₐ[F] Ω) :
    back p w (i.comp τ.toAlgHom) = (back p w i).comp τ.toAlgHom := rfl

theorem flip_flip (hτ : Function.Involutive τ) (i : K →ₐ[F] Ω) :
    (i.comp τ.toAlgHom).comp τ.toAlgHom = i := AlgHom.ext fun x => congrArg i (hτ x)

/-- The Weil group of the unordered pair. -/
def pairStabilizer (p : W →* Gal(Ω/F)) (j : K →ₐ[F] Ω) (hτ : Function.Involutive τ) : Subgroup W where
  carrier := {w | back p w j = j ∨ back p w j = j.comp τ.toAlgHom}
  one_mem' := Or.inl (back_one p j)
  mul_mem' {v w} hv hw := by
    change back p (v * w) j = j ∨ back p (v * w) j = j.comp τ.toAlgHom
    rw [back_mul]
    rcases hv with h|h
    · rw [h]; exact hw
    · rw [h, back_flip]
      rcases hw with h'|h' <;> simp [h', flip_flip hτ]
  inv_mem' {v} hv := by
    have he := back_mul p v v⁻¹ j
    rw [mul_inv_cancel, back_one] at he
    rcases hv with h|h
    · rw [h] at he
      exact Or.inl he.symm
    · rw [h, back_flip] at he
      exact Or.inr ((flip_flip hτ (back p v⁻¹ j)).symm.trans
        (congrArg (fun i => AlgHom.comp i τ.toAlgHom) he.symm))

namespace Signed
variable (t : Signed p j g) (hτ : Function.Involutive τ)

/-- The index-two transfer word for representatives `1` and `reversal`. -/
def word (v : W) : W :=
  if back p v j = j then v * t.reversal * v * t.reversal⁻¹ else v * v

theorem reversal_ne (g : Gauge τ Ω) (j : K →ₐ[F] Ω) : j.comp τ.toAlgHom ≠ j := by
  intro e
  have h := g.flip j
  rw [e] at h
  exact not_iff_self h.symm

private theorem step_pos (w : W) (i : K →ₐ[F] Ω) (hi : i ∈ g.pos)
    (hw : back p w i ∈ g.pos) :
    (t.step w i * t.step w (i.comp τ.toAlgHom) : stabilizer p j).val = t.word (t.step w i).val := by
  rw [word, ite_eq_left (show back p (t.step w i).val j = j from (t.step w i).property)]
  simp only [Transversal.step, Subgroup.coe_mul, back_flip, t.rep_flip _ hi, t.rep_flip _ hw]
  group

include hτ in
private theorem step_neg (w : W) (i : K →ₐ[F] Ω) (hi : i ∈ g.pos)
    (hw : back p w i ∉ g.pos) :
    (t.step w i * t.step w (i.comp τ.toAlgHom) : stabilizer p j).val =
      t.word ((t.step w i).val * t.reversal) := by
  have hr : back p ((t.step w i).val * t.reversal) j = j.comp τ.toAlgHom := by
    rw [back_mul, show back p (t.step w i).val j = j from (t.step w i).property, t.reverse]
  have he := t.rep_flip _ ((g.flip (back p w i)).mpr hw)
  rw [flip_flip hτ] at he
  rw [word, ite_eq_right (hr.trans_ne (reversal_ne g j))]
  simp only [Transversal.step, Subgroup.coe_mul, back_flip, t.rep_flip _ hi]
  rw [he]
  group

variable [TopologicalSpace W] [IsTopologicalGroup W]

/-- Reciprocity for the root field and the fixed field, with the quadratic
norm criterion and compatibility of inclusion with the two-coset transfer. -/
structure Quadratic where
  artin : Kˣ ≃ₜ* TopologicalAbelianization (stabilizer p j)
  below : pairStabilizer p j hτ →ₜ* fixedUnits τ.toRingEquiv
  norm : ∀ v, below v ∈ (relativeNorm τ.toRingEquiv hτ).range ↔ back p v.val j = j
  transfer : ∀ (v : pairStabilizer p j hτ) (x : stabilizer p j), x.val = t.word v.val →
    abelianizationProjection _ x = artin (below v).val

namespace Quadratic
variable {t hτ} (A : t.Quadratic hτ) (χ : Kˣ →ₜ* ℂˣ)
  (hk : ∀ a : fixedUnits τ.toRingEquiv, χ a.val = 1 ↔ a ∈ (relativeNorm τ.toRingEquiv hτ).range)

/-- Character on the stabilizer via inverse reciprocity. -/
def character : stabilizer p j →ₜ* ℂˣ :=
  χ.comp ((A.artin.symm : TopologicalAbelianization (stabilizer p j) →ₜ* Kˣ).comp (abelianizationProjection _))

theorem eval_artin (a : Kˣ) :
    abelianizationLift (A.character χ) (A.artin a) = χ a := by
  obtain ⟨v, hv⟩ := QuotientGroup.mk'_surjective _ (A.artin a)
  rw [← hv]
  change χ (A.artin.symm (QuotientGroup.mk' _ v)) = _
  rw [hv, A.artin.symm_apply_apply]

include hk in
theorem transfer_eval (v : pairStabilizer p j hτ) (x : stabilizer p j) (he : x.val = t.word v.val) :
    A.character χ x = if back p v.val j = j then 1 else -1 := by
  have hc : A.character χ x = χ (A.below v).val := by
    change χ (A.artin.symm (abelianizationProjection _ x)) = _
    rw [A.transfer v x he, A.artin.symm_apply_apply]
  rw [hc]
  split
  · exact (hk _).mpr ((A.norm _).mpr ‹_›)
  · rename_i hn
    have hne : χ (A.below v).val ≠ 1 := fun e => hn ((A.norm _).mp ((hk _).mp e))
    have hs : χ (A.below v).val ^ 2 = 1 := by
      rw [← map_pow]
      exact (hk (A.below v ^ 2)).mpr ⟨(A.below v).val, relativeNorm_fixed _ hτ _⟩
    have hc' : (χ (A.below v).val : ℂ) ^ 2 = 1 := by
      rw [← Units.val_pow_eq_pow_val, hs, Units.val_one]
    exact Units.val_eq_neg_one.mp ((sq_eq_one_iff.mp hc').resolve_left (fun e => hne (Units.ext e)))

include hk in
theorem opposite_product (w : W) (i : K →ₐ[F] Ω) (hi : i ∈ g.pos) :
    axis (t.cochain (A.character χ) w) i * axis (t.cochain (A.character χ) w) (i.comp τ.toAlgHom) =
      if back p w i ∈ g.pos then 1 else -1 := by
  change A.character χ (t.step w i) * A.character χ (t.step w (i.comp τ.toAlgHom)) = _
  rw [← map_mul]
  have hf : back p (t.step w i).val j = j := (t.step w i).property
  split
  · rename_i hw
    rw [A.transfer_eval χ hk ⟨_, Or.inl hf⟩ _ (t.step_pos w i hi hw), ite_eq_left hf]
  · rename_i hw
    have hr : back p ((t.step w i).val * t.reversal) j = j.comp τ.toAlgHom := by
      rw [back_mul, hf, t.reverse]
    rw [A.transfer_eval χ hk ⟨_, Or.inr hr⟩ _ (t.step_neg hτ w i hi hw), ite_eq_right (hr.trans_ne (reversal_ne g j))]

end Quadratic
end Signed
end Langlands.Endoscopy.Weighted.RootParameter
