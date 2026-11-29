import Langlands.Representation.Archimedean.SmoothDerivative
import Mathlib.Topology.Algebra.Group.Basic

/-! # Smooth vectors fixed by an open subgroup of a commuting factor

Let `A` be a group containing the commuting images of a Lie group `B` and of a topological group
`C`, with `A = i(B) k(C)`. For a representation `ρ` of `A`, call a vector *smooth* when it is a
smooth vector of `ρ ∘ i` and is fixed by `ρ(k(L))` for an open subgroup `L` of `C`. Smooth vectors
are stable under `ρ(A)`, and their iterated derivatives along `B` are smooth and fixed by the
same `L`. -/

noncomputable section

open scoped Manifold ContDiff

set_option autoImplicit false

namespace Langlands.Archimedean

variable {𝔤 : Type*} [NormedAddCommGroup 𝔤] [NormedSpace ℝ 𝔤]
  {Hm : Type*} [TopologicalSpace Hm] (I : ModelWithCorners ℝ 𝔤 Hm)
  {A B C : Type*} [Group A] [Group B] [Group C] [TopologicalSpace B] [ChartedSpace Hm B]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem iteratedLieDerivative_append (π : B →* (E →L[ℂ] E)) (Xs Ys : List 𝔤) (v : E) :
    iteratedLieDerivative I π (Xs ++ Ys) v =
      iteratedLieDerivative I π Xs (iteratedLieDerivative I π Ys v) := by
  induction Xs with
  | nil => rfl
  | cons X Xs ih => simp only [List.cons_append, iteratedLieDerivative_cons, ih]

set_option backward.isDefEq.respectTransparency false in
/-- A bounded operator commuting with the action and fixing a smooth vector fixes its
derivative. -/
theorem lieDerivative_fixed (π : B →* (E →L[ℂ] E)) (T : E →L[ℂ] E)
    (hT : ∀ b w, T (π b w) = π b (T w)) (X : 𝔤) {v : E} (hv : IsSmoothVector I π v)
    (hfix : T v = v) : T (lieDerivative I π X v) = lieDerivative I π X v := by
  let A' := T.restrictScalars ℝ
  have hf : MDifferentiableAt I 𝓘(ℝ, E) (orbitMap π v) 1 :=
    hv.mdifferentiableAt (by simp)
  have hA : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) A' (orbitMap π v 1) :=
    A'.differentiableAt.mdifferentiableAt
  have he : orbitMap π v = A' ∘ orbitMap π v := by
    funext b
    change π b v = T (π b v)
    rw [hT, hfix]
  have h1 : lieDerivative I π X v = mfderiv I 𝓘(ℝ, E) (A' ∘ orbitMap π v) 1 X := by
    unfold lieDerivative
    exact congrArg (fun φ => mfderiv I 𝓘(ℝ, E) φ 1 X) he
  conv_rhs => rw [h1, mfderiv_comp 1 hA hf, ContinuousLinearMap.mfderiv_eq]
  rfl

theorem iteratedLieDerivative_fixed [LieGroup I ∞ B] (π : B →* (E →L[ℂ] E)) (T : E →L[ℂ] E)
    (hT : ∀ b w, T (π b w) = π b (T w)) (Xs : List 𝔤) {v : E} (hv : IsSmoothVector I π v)
    (hfix : T v = v) :
    IsSmoothVector I π (iteratedLieDerivative I π Xs v) ∧
      T (iteratedLieDerivative I π Xs v) = iteratedLieDerivative I π Xs v := by
  induction Xs with
  | nil => exact ⟨hv, hfix⟩
  | cons X Xs ih =>
    exact ⟨isSmoothVector_lieDerivative I π X ih.1, lieDerivative_fixed I π T hT X ih.1 ih.2⟩

variable [TopologicalSpace C] [IsTopologicalGroup C]

/-- Smooth fixed vectors are stable under the action of `A`. -/
theorem smooth_fixed_apply [LieGroup I ∞ B] (i : B →* A) (k : C →* A)
    (hcomm : ∀ b c, i b * k c = k c * i b) (hdec : ∀ a, ∃ b c, a = i b * k c)
    (ρ : A →* (E →L[ℂ] E)) {v : E} (hv : v ∈ smoothVectors I (ρ.comp i))
    (hL : ∃ L : Subgroup C, IsOpen (L : Set C) ∧ ∀ l ∈ L, ρ (k l) v = v) (a : A) :
    ρ a v ∈ smoothVectors I (ρ.comp i) ∧
      ∃ L : Subgroup C, IsOpen (L : Set C) ∧ ∀ l ∈ L, ρ (k l) (ρ a v) = ρ a v := by
  obtain ⟨b, c, rfl⟩ := hdec a
  obtain ⟨L, hLo, hLv⟩ := hL
  have hcv : ρ (k c) v ∈ smoothVectors I (ρ.comp i) := by
    have he : (fun g => (ρ.comp i) g (ρ (k c) v)) =
        (ρ (k c)).restrictScalars ℝ ∘ fun g => (ρ.comp i) g v := by
      funext g
      simp only [MonoidHom.comp_apply, Function.comp_apply,
        ContinuousLinearMap.coe_restrictScalars']
      rw [← mul_apply_eq_comp, ← mul_apply_eq_comp, ← map_mul, ← map_mul,
        hcomm]
    change ContMDiff I 𝓘(ℝ, E) ∞ (fun g => (ρ.comp i) g (ρ (k c) v))
    rw [he]
    exact ((ρ (k c)).restrictScalars ℝ).contDiff.comp_contMDiff hv
  refine ⟨?_, ?_⟩
  · have := isSmoothVector_apply I (ρ.comp i) hcv b
    simp only [MonoidHom.comp_apply] at this
    rw [map_mul, mul_apply_eq_comp]
    exact this
  · refine ⟨L.map (MulAut.conj c).toMonoidHom, ?_, ?_⟩
    · have : ((L.map (MulAut.conj c).toMonoidHom : Subgroup C) : Set C) =
          (fun x => c⁻¹ * x * c) ⁻¹' (L : Set C) := by
        ext x
        simp only [Subgroup.coe_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply, Set.mem_image,
          SetLike.mem_coe, Set.mem_preimage]
        constructor
        · rintro ⟨y, hy, rfl⟩
          simpa [mul_assoc] using hy
        · intro hx
          exact ⟨c⁻¹ * x * c, hx, by group⟩
      rw [this]
      exact hLo.preimage ((continuous_const.mul continuous_id).mul continuous_const)
    · rintro _ ⟨l, hl, rfl⟩
      simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
      have h1 : k (c * l * c⁻¹) * (i b * k c) = i b * k c * k l := by
        calc k (c * l * c⁻¹) * (i b * k c) = (k (c * l * c⁻¹) * i b) * k c :=
              (mul_assoc _ _ _).symm
          _ = (i b * k (c * l * c⁻¹)) * k c := by rw [← hcomm b]
          _ = i b * k (c * l * c⁻¹ * c) := by rw [mul_assoc (i b), ← map_mul]
          _ = i b * k c * k l := by
              rw [mul_assoc (i b), ← map_mul]
              congr 2
              group
      rw [← mul_apply_eq_comp, ← map_mul, h1, map_mul, mul_apply_eq_comp,
        hLv l hl]

end Langlands.Archimedean
