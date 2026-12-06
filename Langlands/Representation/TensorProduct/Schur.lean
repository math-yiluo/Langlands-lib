import Langlands.Representation.TensorProduct.MultiplicityCancellation
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-! # Schur's lemma for tensor products

Let `A, A'` carry families of operators `a i, a' i` and `B, B'` families `b j, b' j` over a
field. If every linear map `A → A'` intertwining the `a i` with the `a' i` is a multiple of one
map `φ₀`, and every linear map `B → B'` intertwining the `b j` with the `b' j` is a multiple of
one map `ψ₀`, then every linear map `A ⊗ B → A' ⊗ B'` intertwining the `a i ⊗ 1` and the
`1 ⊗ b j` is a multiple of `φ₀ ⊗ ψ₀`:

* `Langlands.TensorProductSchur.exists_eq_smul_map`.

See `TensorProductSchur.md`.
-/

noncomputable section

open scoped TensorProduct

set_option autoImplicit false

namespace Langlands.TensorProductSchur

variable {k : Type*} [Field k] {A A' B B' : Type*}
  [AddCommGroup A] [Module k A] [AddCommGroup A'] [Module k A']
  [AddCommGroup B] [Module k B] [AddCommGroup B'] [Module k B']

/-- The elements of `A' ⊗ B'` are separated by the maps `1 ⊗ β : A' ⊗ B' → A'` for the linear
forms `β` on `B'`. -/
theorem eq_zero_of_forall_rid_lTensor (x : A' ⊗[k] B')
    (hx : ∀ β : Module.Dual k B', TensorProduct.rid k A' (β.lTensor A' x) = 0) : x = 0 := by
  let b := Module.Free.chooseBasis k B'
  let e := TensorProduct.equivFinsuppOfBasisRight (M := A') b
  have key : ∀ y : A' ⊗[k] B', ∀ i, TensorProduct.rid k A' ((b.coord i).lTensor A' y) = e y i := by
    intro y i
    induction y using TensorProduct.inductionOn with
    | tmul a c =>
      rw [TensorProduct.equivFinsuppOfBasisRight_apply_tmul_apply, LinearMap.lTensor_tmul,
        TensorProduct.rid_tmul, Module.Basis.coord_apply]
    | add y z hy hz => rw [map_add, map_add, hy, hz, map_add, Finsupp.add_apply]
  apply e.injective
  ext i
  rw [← key, hx, map_zero, Finsupp.coe_zero, Pi.zero_apply]

/-- `1 ⊗ β` commutes with `u ⊗ 1`. -/
theorem rid_lTensor_rTensor (β : Module.Dual k B') (u : A' →ₗ[k] A') (x : A' ⊗[k] B') :
    TensorProduct.rid k A' (β.lTensor A' (u.rTensor B' x)) =
      u (TensorProduct.rid k A' (β.lTensor A' x)) := by
  induction x using TensorProduct.inductionOn with
  | tmul a c => simp
  | add x y hx hy => simp only [map_add, hx, hy]

/-- `α ⊗ 1` commutes with `1 ⊗ v`. -/
theorem lid_rTensor_lTensor (α : Module.Dual k A') (v : B' →ₗ[k] B') (x : A' ⊗[k] B') :
    TensorProduct.lid k B' (α.rTensor B' (v.lTensor A' x)) =
      v (TensorProduct.lid k B' (α.rTensor B' x)) := by
  induction x using TensorProduct.inductionOn with
  | tmul a c => simp
  | add x y hx hy => simp only [map_add, hx, hy]

/-- Both ways of evaluating `α ⊗ β` agree. -/
theorem dual_rid_lTensor (α : Module.Dual k A') (β : Module.Dual k B') (x : A' ⊗[k] B') :
    α (TensorProduct.rid k A' (β.lTensor A' x)) = β (TensorProduct.lid k B' (α.rTensor B' x)) := by
  induction x using TensorProduct.inductionOn with
  | tmul a c => simp [mul_comm]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- **Schur's lemma for tensor products.** If every intertwiner `A → A'` of the families `a`,
`a'` is a multiple of `φ₀` and every intertwiner `B → B'` of the families `b`, `b'` is a
multiple of `ψ₀`, then every linear map `f : A ⊗ B → A' ⊗ B'` with
`f ∘ (a i ⊗ 1) = (a' i ⊗ 1) ∘ f` and `f ∘ (1 ⊗ b j) = (1 ⊗ b' j) ∘ f` is a multiple of
`φ₀ ⊗ ψ₀`. -/
theorem exists_eq_smul_map {ιA ιB : Type*} (a : ιA → Module.End k A) (a' : ιA → Module.End k A')
    (b : ιB → Module.End k B) (b' : ιB → Module.End k B') (φ₀ : A →ₗ[k] A') (ψ₀ : B →ₗ[k] B')
    (hA : ∀ φ : A →ₗ[k] A', (∀ i, φ ∘ₗ a i = a' i ∘ₗ φ) → ∃ c : k, φ = c • φ₀)
    (hB : ∀ ψ : B →ₗ[k] B', (∀ j, ψ ∘ₗ b j = b' j ∘ₗ ψ) → ∃ c : k, ψ = c • ψ₀)
    (f : A ⊗[k] B →ₗ[k] A' ⊗[k] B')
    (hfa : ∀ i, f ∘ₗ (a i).rTensor B = (a' i).rTensor B' ∘ₗ f)
    (hfb : ∀ j, f ∘ₗ (b j).lTensor A = (b' j).lTensor A' ∘ₗ f) :
    ∃ c : k, f = c • TensorProduct.map φ₀ ψ₀ := by
  -- the slices `a ↦ (1 ⊗ β) (f (a ⊗ y))` intertwine the `a i`
  let h : B → Module.Dual k B' → (A →ₗ[k] A') := fun y β =>
    (TensorProduct.rid k A').toLinearMap ∘ₗ β.lTensor A' ∘ₗ f ∘ₗ (TensorProduct.mk k A B).flip y
  have h_apply : ∀ y β x, h y β x = TensorProduct.rid k A' (β.lTensor A' (f (x ⊗ₜ y))) :=
    fun _ _ _ => rfl
  have hh : ∀ y β, ∃ c : k, h y β = c • φ₀ := by
    intro y β
    refine hA _ fun i => LinearMap.ext fun x => ?_
    change TensorProduct.rid k A' (β.lTensor A' (f (a i x ⊗ₜ y))) =
      a' i (TensorProduct.rid k A' (β.lTensor A' (f (x ⊗ₜ y))))
    rw [← rid_lTensor_rTensor]
    congr 2
    exact LinearMap.congr_fun (hfa i) (x ⊗ₜ y)
  by_cases hφ : φ₀ = 0
  · refine ⟨0, TensorProduct.ext' fun x y => ?_⟩
    rw [zero_smul, LinearMap.zero_apply]
    refine eq_zero_of_forall_rid_lTensor _ fun β => ?_
    obtain ⟨c, hc⟩ := hh y β
    rw [← h_apply, hc, hφ, smul_zero, LinearMap.zero_apply]
  · obtain ⟨x₀, hx₀⟩ : ∃ x₀, φ₀ x₀ ≠ 0 := by
      by_contra hcon
      push Not at hcon
      exact hφ (LinearMap.ext hcon)
    obtain ⟨α₁, hα₁⟩ : ∃ α : Module.Dual k A', α (φ₀ x₀) ≠ 0 := by
      by_contra hcon
      push Not at hcon
      exact hx₀ ((Module.forall_dual_apply_eq_zero_iff k (φ₀ x₀)).mp hcon)
    obtain ⟨α, hα⟩ : ∃ α : Module.Dual k A', α (φ₀ x₀) = 1 :=
      ⟨(α₁ (φ₀ x₀))⁻¹ • α₁, by rw [LinearMap.smul_apply, smul_eq_mul, inv_mul_cancel₀ hα₁]⟩
    -- the slice `y ↦ (α ⊗ 1) (f (x₀ ⊗ y))` intertwines the `b j`
    let g : B →ₗ[k] B' :=
      (TensorProduct.lid k B').toLinearMap ∘ₗ α.rTensor B' ∘ₗ f ∘ₗ TensorProduct.mk k A B x₀
    have g_apply : ∀ y, g y = TensorProduct.lid k B' (α.rTensor B' (f (x₀ ⊗ₜ y))) :=
      fun _ => rfl
    obtain ⟨μ, hμ⟩ := hB g fun j => LinearMap.ext fun y => by
      change TensorProduct.lid k B' (α.rTensor B' (f (x₀ ⊗ₜ b j y))) =
        b' j (TensorProduct.lid k B' (α.rTensor B' (f (x₀ ⊗ₜ y))))
      rw [← lid_rTensor_lTensor]
      congr 2
      exact LinearMap.congr_fun (hfb j) (x₀ ⊗ₜ y)
    refine ⟨μ, TensorProduct.ext' fun x y => ?_⟩
    rw [← sub_eq_zero]
    refine eq_zero_of_forall_rid_lTensor _ fun β => ?_
    obtain ⟨c, hc⟩ := hh y β
    have hc' : c = μ * β (ψ₀ y) := by
      have e1 : α (h y β x₀) = c := by
        rw [hc, LinearMap.smul_apply, map_smul, hα, smul_eq_mul, mul_one]
      have e2 : α (h y β x₀) = β (g y) := by
        rw [h_apply, g_apply, dual_rid_lTensor]
      rw [← e1, e2, hμ, LinearMap.smul_apply, map_smul, smul_eq_mul]
    have hfx : TensorProduct.rid k A' (β.lTensor A' (f (x ⊗ₜ y))) = c • φ₀ x := by
      rw [← h_apply, hc, LinearMap.smul_apply]
    rw [map_sub, map_sub, hfx, LinearMap.smul_apply, TensorProduct.map_tmul, map_smul, map_smul,
      LinearMap.lTensor_tmul, TensorProduct.rid_tmul, hc', smul_smul, sub_self]

/-- Over a field, the tensor product of two linear maps is nonzero exactly when both are. -/
theorem map_ne_zero_iff (φ : A →ₗ[k] A') (ψ : B →ₗ[k] B') :
    TensorProduct.map φ ψ ≠ 0 ↔ φ ≠ 0 ∧ ψ ≠ 0 := by
  constructor
  · intro h
    refine ⟨fun hφ => h ?_, fun hψ => h ?_⟩
    · rw [hφ]
      exact TensorProduct.ext' fun x y => by simp
    · rw [hψ]
      exact TensorProduct.ext' fun x y => by simp
  · rintro ⟨hφ, hψ⟩ h0
    obtain ⟨x, hx⟩ : ∃ x, φ x ≠ 0 := by
      by_contra! H
      exact hφ (LinearMap.ext H)
    obtain ⟨y, hy⟩ : ∃ y, ψ y ≠ 0 := by
      by_contra! H
      exact hψ (LinearMap.ext H)
    have h := LinearMap.congr_fun h0 (x ⊗ₜ y)
    rw [TensorProduct.map_tmul, LinearMap.zero_apply] at h
    exact Langlands.TensorMultiplicity.tmul_ne_zero hx hy h

end Langlands.TensorProductSchur
