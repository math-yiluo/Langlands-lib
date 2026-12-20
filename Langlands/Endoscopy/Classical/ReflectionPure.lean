import Langlands.Endoscopy.Parameter.LClassOperations
import Mathlib.LinearAlgebra.JordanChevalley
import Mathlib.GroupTheory.IndexNormal

noncomputable section
namespace Langlands.Endoscopy.ClassicalReflection
open Parameter Parameter.LocalKind Matrix

private theorem semisimple_sq {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {f : Module.End ℂ V} (hu : IsUnit f) (h : (f ^ 2).IsSemisimple) : f.IsSemisimple := by
  obtain ⟨n, hn, s, hs, hn', hs', e⟩ := f.exists_isNilpotent_isSemisimple
  have hsf : Commute f s := Algebra.commute_of_mem_adjoin_singleton_of_commute hs (.refl _)
  have en : n = f-s := eq_sub_of_add_eq e.symm
  have hnfs : Commute n (f+s) := by
    rw [en]
    exact ((Commute.refl f).add_right hsf).sub_left (hsf.symm.add_right (.refl _))
  have hz : n * (f+s) = 0 := by
    have eq : n * (f+s) = f^2 - s^2 := by
      rw [en, sub_mul, mul_add, mul_add, hsf.eq, sq, sq]
      abel
    apply Module.End.eq_zero_of_isNilpotent_isSemisimple (hnfs.isNilpotent_mul_right hn')
    rw [eq]
    exact h.sub_of_commute ((hsf.pow_left _).pow_right _) (hs'.pow _)
  have hu' : IsUnit ((2 : ℂ) • f) := by
    rw [Algebra.smul_def]
    exact ((isUnit_iff_ne_zero.mpr (two_ne_zero : (2 : ℂ) ≠ 0)).map _).mul hu
  have hu'' : IsUnit (f+s) := by
    rw [show f+s = (2:ℂ) • f + -n by rw [two_smul ℂ f, e]; abel]
    exact hn'.neg.isUnit_add_left_of_commute hu' (by
      rw [en]
      exact ((Commute.refl f).sub_right hsf).smul_left _ |>.neg_right |>.symm)
  have hn0 := hu''.mul_right_cancel (hz.trans (zero_mul _).symm)
  rwa [e, hn0, zero_add]

variable {U W : Type*} [Group U] [Group W] [TopologicalSpace U] [TopologicalSpace W]
  {k n : ℕ}

/-- Descend the local parameter conditions from an open subgroup containing all squares. -/
theorem isL_of_squares [IsTopologicalGroup W] (ι : U →* W)
    (ho : Topology.IsOpenEmbedding ι) (hs : ∀ w, ∃ u, ι u = w ^ 2)
    (φ : LHom nonarchimedean W k) (ψ : LRep nonarchimedean U k)
    (h : ∀ u d, φ (ι u, d) = ψ.val (u, d)) : IsL φ := by
  let ρ := φ.comp (weilIn nonarchimedean W)
  have hr (u : U) : ρ (ι u) = lWeil ψ.val u := h u 1
  refine ⟨fun w => ?_, ?_, ?_⟩
  · obtain ⟨u, hu⟩ := hs w
    change Module.End.IsSemisimple (toLinAlgEquiv' (ρ w).val)
    apply semisimple_sq ((ρ w).isUnit.map toLinAlgEquiv')
    rw [← map_pow, ← Units.val_pow_eq_pow_val, ← map_pow, ← hu, hr]
    exact ψ.property.1 u
  · change Continuous ρ
    apply continuous_of_continuousAt_one
    rw [← map_one ι, ← ho.continuousAt_iff]
    exact (show Continuous (ρ ∘ ι) by rw [show ρ ∘ ι = lWeil ψ.val from funext hr]; exact ψ.property.2.1).continuousAt
  · intro i j
    obtain ⟨P, hP⟩ := ψ.property.2.2 i j
    refine ⟨P, fun d => ?_⟩
    change (φ (1,d)).val i j = _
    rw [← map_one ι, h]
    exact hP d

/-- Restriction to an invariant subspace in arbitrary coordinates. -/
theorem isL_of_embedding (φ : LHom nonarchimedean W k) (ψ : LRep nonarchimedean W n)
    (j : (Fin k → ℂ) →ₗ[ℂ] (Fin n → ℂ)) (hj : Function.Injective j)
    (h : ∀ x v, j ((φ x).val *ᵥ v) = (ψ.val x).val *ᵥ j v) : IsL φ := by
  obtain ⟨p,hp⟩ := j.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hj)
  have eq (x) : (φ x).val = LinearMap.toMatrix' p * (ψ.val x).val * LinearMap.toMatrix' j := by
    apply toLin'.injective
    rw [toLin'_mul, toLin'_mul, toLin'_toMatrix', toLin'_toMatrix']
    apply LinearMap.ext
    intro v
    change (φ x).val *ᵥ v = p ((ψ.val x).val *ᵥ j v)
    rw [← h]
    exact (LinearMap.congr_fun hp _).symm
  refine ⟨fun w => ?_, ?_, ?_⟩
  · let x := weilIn nonarchimedean W w
    let T : Module.End ℂ (Fin n → ℂ) := toLin' (ψ.val x).val
    have hs : LinearMap.range j ∈ Module.End.invtSubmodule T := by
      rw [Module.End.mem_invtSubmodule]
      rintro _ ⟨v, rfl⟩
      exact ⟨_, h x v⟩
    let e := LinearEquiv.ofInjective j hj
    apply (LinearEquiv.isSemisimple_iff _ _ e (show e.toLinearMap ∘ₗ toLin' (φ x).val =
      (LinearMap.restrict T (p := LinearMap.range j) (q := LinearMap.range j) ((Module.End.mem_invtSubmodule _).mp hs)) ∘ₗ e.toLinearMap from LinearMap.ext fun v => Subtype.ext (h x v))).mpr
    exact (ψ.property.1 w).restrict hs
  · apply Units.continuous_iff.mpr
    constructor
    · change Continuous fun w => (φ (weilIn nonarchimedean W w)).val
      simp only [eq]
      exact (continuous_const.matrix_mul (Units.continuous_val.comp ψ.property.2.1)).matrix_mul continuous_const
    · have e (x) : ((φ x)⁻¹).val = LinearMap.toMatrix' p * ((ψ.val x)⁻¹).val * LinearMap.toMatrix' j := by
        simpa only [map_inv] using eq x⁻¹
      simp only [lWeil, e]
      exact (continuous_const.matrix_mul (Units.continuous_coe_inv.comp ψ.property.2.1)).matrix_mul continuous_const
  · choose P hP using ψ.property.2.2
    intro a b
    refine ⟨∑ i, (∑ t, MvPolynomial.C (LinearMap.toMatrix' p a t) * P t i) *
      MvPolynomial.C (LinearMap.toMatrix' j i b), fun d => ?_⟩
    simp only [eq, Matrix.mul_apply, hP, map_sum, map_mul, MvPolynomial.eval_C]

/-- Write a linear action in fixed coordinates. -/
def coordinateHom {Γ : Type*} [Group Γ] {V : Type} [AddCommGroup V] [Module ℂ V]
    (e : V ≃ₗ[ℂ] (Fin k → ℂ)) (ρ : Representation ℂ Γ V) : Γ →* ComplexGL k :=
  MonoidHom.toHomUnits ((LinearMap.toMatrixAlgEquiv'.toMonoidHom.comp
    (e.conjAlgEquiv ℂ).toMonoidHom).comp ρ)

theorem coordinateHom_act {Γ : Type*} [Group Γ] {V : Type} [AddCommGroup V] [Module ℂ V]
    (e : V ≃ₗ[ℂ] (Fin k → ℂ)) (ρ : Representation ℂ Γ V) (x : Γ) (v : V) :
    e (ρ x v) = (coordinateHom e ρ x).val *ᵥ e v := by
  change _ = toLin' (LinearMap.toMatrix' (e.conj (ρ x))) (e v)
  rw [toLin'_toMatrix', LinearEquiv.conj_apply]
  simp

end Langlands.Endoscopy.ClassicalReflection
