import Langlands.Endoscopy.Global.PlaceTests

/-! # Integration over one joint infinite block and the finite places -/

open MeasureTheory Langlands.Global
open scoped Classical

set_option autoImplicit false

namespace Langlands.Stabilization.Ordinary.HeightRows

/-- Split a product integral at a set of places containing all infinite places.
The function on the infinite places can depend jointly on all its arguments. -/
theorem integral_blocks {F : Type} [Field F] [NumberField F] {V : Finset (Place F)}
    (harch : ∀ w, Sum.inl w ∈ V) {X : V → Type*} [∀ v, MeasurableSpace (X v)]
    (μ : ∀ v, Measure (X v)) [∀ v, SigmaFinite (μ v)]
    (g : (∀ w, X ⟨.inl w, harch w⟩) → ℂ)
    (f : ∀ p : V.toRight, X ⟨.inr p.val, Finset.mem_toRight.mp p.property⟩ → ℂ)
    (hg : Integrable g (Measure.pi fun w => μ ⟨.inl w, harch w⟩))
    (hf : ∀ p, Integrable (f p) (μ ⟨.inr p.val, Finset.mem_toRight.mp p.property⟩)) :
    let H := fun q : ∀ v, X v => g (fun w => q ⟨.inl w, harch w⟩) *
      ∏ p : V.toRight, f p (q ⟨.inr p.val, Finset.mem_toRight.mp p.property⟩)
    Integrable H (Measure.pi μ) ∧
      (∫ q, H q ∂Measure.pi μ) = (∫ t, g t ∂Measure.pi fun w => μ ⟨.inl w, harch w⟩) *
        ∏ p : V.toRight, ∫ t, f p t ∂μ ⟨.inr p.val, Finset.mem_toRight.mp p.property⟩ := by
  let e : NumberField.InfinitePlace F ⊕ ↥V.toRight ≃ ↥V :=
    { toFun := fun s => match s with
        | .inl w => ⟨.inl w, harch w⟩
        | .inr p => ⟨.inr p.1, Finset.mem_toRight.mp p.2⟩
      invFun := fun v => match v with
        | ⟨.inl w, _⟩ => .inl w
        | ⟨.inr p, hp⟩ => .inr ⟨p, Finset.mem_toRight.mpr hp⟩
      left_inv := by rintro (_ | p) <;> rfl
      right_inv := by rintro ⟨_ | p, hp⟩ <;> rfl }
  have hp := (measurePreserving_piCongrLeft μ e).symm.trans
    (measurePreserving_sumPiEquivProdPi (fun i => μ (e i)))
  let k := fun q : ∀ p : V.toRight, X ⟨.inr p.val, Finset.mem_toRight.mp p.property⟩ =>
    ∏ p, f p (q p)
  have hk : Integrable k (Measure.pi fun p : V.toRight =>
      μ ⟨.inr p.val, Finset.mem_toRight.mp p.property⟩) := Integrable.fintype_prod_dep hf
  constructor
  · exact hp.integrable_comp_of_integrable (hg.mul_prod hk)
  · refine (hp.integral_comp' (fun z => g z.1 * k z.2)).trans ?_
    rw [integral_prod_mul]
    exact congrArg (fun u : ℂ => (∫ t, g t ∂Measure.pi fun w => μ ⟨.inl w, harch w⟩) * u)
      (integral_fintype_prod_eq_prod
        (μ := fun p : V.toRight => μ ⟨.inr p.val, Finset.mem_toRight.mp p.property⟩) f)

end Langlands.Stabilization.Ordinary.HeightRows
