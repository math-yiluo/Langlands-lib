import Langlands.Stabilization.Descent.ParticularDual

/-! # The full commuting subgroup as a maximal endoscopic datum -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Stabilization.Descent.ParticularDual

open GeometricCoefficients Endoscopy.Data Endoscopy.Parameter

private theorem semisimple_of_period {r n : ℕ} (t : ComplexGL r) (hn : 0 < n)
    (ht : t ^ n = 1) : Module.End.IsSemisimple (Matrix.toLin' t.val) := by
  have h := Polynomial.separable_X_pow_sub_C (1 : ℂ) (Nat.cast_ne_zero.mpr hn.ne') one_ne_zero
  apply Module.End.isSemisimple_of_squarefree_aeval_eq_zero h.squarefree
  rw [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, ← Matrix.toLin'_pow,
    ← Units.val_pow_eq_pow_val, ht, Units.val_one, Matrix.toLin'_one, map_one]
  exact sub_eq_zero.mpr rfl

variable {F : Type} [Field F] [NumberField F] (X : Triplet F)

private def commutingGroup : Subgroup (ComplexGL X.base.L.n × X.base.W) where
  carrier := {x | x ∈ X.base.L.group ∧ Commute X.dualTwist x.1}
  one_mem' := ⟨X.base.L.group.one_mem, Commute.one_right _⟩
  mul_mem' hx hy := ⟨X.base.L.group.mul_mem hx.1 hy.1, hx.2.mul_right hy.2⟩
  inv_mem' hx := ⟨X.base.L.group.inv_mem hx.1, hx.2.inv_right⟩

private theorem closed_commutingGroup :
    IsClosed {x : X.base.L.group | x.val ∈ commutingGroup X} := by
  have e : {x : X.base.L.group | x.val ∈ commutingGroup X} =
      {x : X.base.L.group | X.dualTwist * x.val.1 = x.val.1 * X.dualTwist} :=
    Set.ext fun x => and_iff_right x.property
  rw [e]
  exact isClosed_eq (continuous_const.mul continuous_subtype_val.fst)
    (continuous_subtype_val.fst.mul continuous_const)

/-- With connected fixed group, the whole centralizer in the L-group gives the
maximal datum and retains the prescribed Weil section. -/
theorem maximal : MaximalStatement := by
  intro F _ _ X ha hperiod σ hσ hmem hcomm hconn
  obtain ⟨n, hn, ht⟩ := hperiod
  have section_mem (w) : (σ w, w) ∈ commutingGroup X := ⟨hmem w, hcomm w⟩
  let E : EndoscopicDatum X.L X.a := {
    group := commutingGroup X
    le := fun _ hx => hx.1
    isClosed := closed_commutingGroup X
    s := X.dualTwist
    s_mem := by
      change X.dualTwist * X.dualTwist⁻¹ ∈ X.base.L.dual
      rw [mul_inv_cancel]
      exact X.base.L.dual.one_mem
    semisimple := semisimple_of_period _ hn ht
    dual_eq := by
      have h1 : 1 ∈ fixed X := ⟨X.base.L.dual.one_mem, by rw [mul_one, one_mul]⟩
      exact (hconn.isPreconnected.connectedComponentIn h1).symm
    split := ⟨σ.prod (MonoidHom.id _), hσ.prodMk continuous_id, fun w => ⟨section_mem w, rfl⟩⟩
    cocycle := 1
    isCocycle := by
      change IsCocycle X.base.L 1
      rw [← ha]
      exact X.cocycle
    cohomologous := by
      change Cohomologous X.base.L X.a 1
      rw [ha]
      exact ⟨1, Subgroup.one_mem _, fun _ _ => by simp⟩
    conj := by
      change ∀ x ∈ commutingGroup X, (X.dualTwist, (1 : X.base.W)) * x *
        (X.dualTwist, (1 : X.base.W))⁻¹ = (1 : ComplexGL X.base.L.n × X.base.W) * x
      intro x hx
      apply Prod.ext
      · change X.dualTwist * x.1 * X.dualTwist⁻¹ = 1 * x.1
        rw [hx.2.eq, mul_inv_cancel_right, one_mul]
      · simp }
  let D : X.Datum := GlobalEndoscopicDatum.ofDatum X.cocycle E X.base.localization
  exact ⟨⟨D, rfl, rfl, fun _ _ => Iff.rfl, fun _ => Iff.rfl⟩, section_mem⟩

end Langlands.Stabilization.Descent.ParticularDual
