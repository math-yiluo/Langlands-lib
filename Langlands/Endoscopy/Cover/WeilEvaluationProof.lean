import Langlands.Endoscopy.Cover.WeilEvaluation

/-! # The evaluation graph on a pseudo-universal torus cover -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Endoscopy.Cover

universe u v w

section
variable {Γ M : Type u} [Group Γ] [TopologicalSpace Γ] [AddCommGroup M]
  {W : Type v} [Group W] [TopologicalSpace W]
  {ρ : Representation ℤ Γ M} {q : W →ₜ* Γ}
  {S : Type w} [CommGroup S] [TopologicalSpace S]
  {L : ordinaryCocycles ρ q →* (S →ₜ* ℂˣ)} {hL : IsOrdinaryTorusLLC ρ q L}
  {p : UniversalTorusCover ρ q L hL}

private theorem value_unique {t a v v'} (hv : HasWeilValue p t a v)
    (hw : HasWeilValue p t a v') : v = v' := by
  obtain ⟨b, z, hb, hz, rfl⟩ := hv
  obtain ⟨b', z', hb', hz', rfl⟩ := hw
  let k : (negativeDifferential ρ q).ker :=
    ⟨b / b', by change negativeDifferential ρ q (b / b') = 1; rw [map_div, hb, hb', div_eq_mul_inv, mul_inv_cancel]⟩
  have hk : kernelCocycle ρ q k = z' / z := by
    apply Subtype.ext
    apply ContinuousMap.ext
    intro w
    change (BoundedPairs.rep ρ q b).val.2 w / (BoundedPairs.rep ρ q b').val.2 w =
      z'.val w / z.val w
    rw [div_eq_div_iff_mul_eq_mul, mul_comm (z'.val w)]
    exact (AnalyticDual.character ρ).injective ((hz w).symm.trans (hz' w))
  have he : Circle.toUnits (p.val.2 (b / b')) = L (kernelCocycle ρ q k) p.val.1 := by
    rw [show p.val.2 (b / b') = _ from p.property k]
    exact Units.ext rfl
  rw [hk, map_div, map_div, map_div] at he
  change _ = L z' p.val.1 / L z p.val.1 at he
  rw [div_eq_div_iff_mul_eq_mul, mul_comm (L z' p.val.1)] at he
  exact he

private theorem values_product {t t' a a' v v'} (hv : HasWeilValue p t a v)
    (hw : HasWeilValue p t' a' v') :
    HasWeilValue p (t * t') (a * a') (v * v') ∧ HasWeilValue p (t / t') (a / a') (v / v') := by
  obtain ⟨b, z, rfl, hz, rfl⟩ := hv
  obtain ⟨b', z', rfl, hz', rfl⟩ := hw
  constructor
  · refine ⟨b * b', z * z', map_mul _ _ _, fun w => ?_, ?_⟩
    · rw [Pi.mul_apply, hz, hz', ← map_mul]
      exact congrArg (AnalyticDual.character ρ) (mul_mul_mul_comm _ _ _ _)
    · rw [map_mul, map_mul, map_mul, ContinuousMonoidHom.mul_apply, mul_mul_mul_comm]
  · refine ⟨b / b', z / z', map_div _ _ _, fun w => ?_, ?_⟩
    · rw [Pi.div_apply, hz, hz']
      exact mul_div_mul_comm ((BoundedPairs.rep ρ q b).val.2 w) (z.val w)
        ((BoundedPairs.rep ρ q b').val.2 w) (z'.val w)
    · rw [map_div, map_div, map_div, mul_div_mul_comm]
      rfl

private theorem cochain_decomposition {t : TwoCocycle ρ} (c : ParameterCochain t q)
    (b : BoundedPairs ρ q) (hb : negativeDifferential ρ q b = t) :
    ∃ z : ordinaryCocycles ρ q, ∀ w, c.val w = (BoundedPairs.rep ρ q b).val.2 w * z.val w := by
  let d := (BoundedPairs.rep ρ q b).val.2
  refine ⟨⟨c.val / d, ?_⟩, ?_⟩
  · intro w v
    have h : d (w*v) = d w * (q w • d v) * lCocycle t (q w, q v) := by
      rw [← hb]
      exact (BoundedPairs.rep ρ q b).property.2 w v
    change c.val (w*v) / d (w*v) = c.val w / d w * (q w • (c.val v / d v))
    rw [c.property, h, mul_div_mul_right_eq_div, mul_div_mul_comm, smul_div']
  · intro w
    change c.val w = d w * (c.val w / d w)
    rw [mul_div_cancel]

private def evalCharacter (hL : IsOrdinaryTorusLLC ρ q L) (b : BoundedPairs ρ q)
    (z : ordinaryCocycles ρ q) : UniversalTorusCover ρ q L hL →ₜ* ℂˣ where
  toFun p := Circle.toUnits (p.val.2 b) * L z p.val.1
  map_one' := by change Circle.toUnits 1 * L z 1 = 1; rw [map_one, map_one, one_mul]
  map_mul' p p' := by
    change Circle.toUnits (p.val.2 b * p'.val.2 b) * L z (p.val.1 * p'.val.1) = _
    rw [map_mul, map_mul, mul_mul_mul_comm]
  continuous_toFun := by
    have hu : Continuous Circle.toUnits := Units.isEmbedding_val₀.continuous_iff.mpr continuous_subtype_val
    exact (hu.comp (dualEvaluation _ (unitaryCorrespondence ρ q L hL) b).continuous).mul
      ((L z).continuous.comp (continuous_fst.comp continuous_subtype_val))

end

/-- Compute the character on each cochain and its products on the common cover. -/
theorem weilEvaluation : WeilEvaluationStatement := by
  intro Γ M _ _ _ W _ _ ρ q S _ _ L hL hd U
  constructor
  · intro t c a
    obtain ⟨b, hb⟩ := hd t
    obtain ⟨z, hz⟩ := cochain_decomposition c b hb
    refine ⟨evalCharacter hL b z, fun p v => ?_, fun κ => ?_⟩
    · have h : HasWeilValue p t a (evalCharacter hL b z p) :=
        ⟨b, z, hb, fun w => congrArg (AnalyticDual.character ρ) (hz w), rfl⟩
      exact ⟨fun hv => value_unique hv h, fun he => he.symm ▸ h⟩
    · change Circle.toUnits (κ (negativeDifferential ρ q b)) * L z 1 = _
      rw [hb, map_one, mul_one]
  · intro p
    refine ⟨fun z => ?_, fun _ _ _ _ => value_unique, fun _ _ _ _ _ _ => values_product⟩
    refine ⟨1, z, map_one _, fun w => ?_, ?_⟩
    · change _ = AnalyticDual.character ρ (1 * z.val w)
      rw [one_mul]
    · rw [map_one, map_one, one_mul]
      rfl

end Langlands.Endoscopy.Cover
