import Langlands.Endoscopy.Weighted.PrimeFaceTheta

/-! # The coefficients of the inversion formula on a chamber and on a wall -/

noncomputable section

open scoped RealInnerProductSpace
open Classical

namespace Langlands.Endoscopy.Weighted

open GMFamily

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {R : Finset E} {a : Submodule ℝ E} {P Q : Finset E}

omit [FiniteDimensional ℝ E] in
/-- The quotient of two theta factors of nested subfamilies. -/
theorem thetaOf_mul_inv_thetaOf {b : Submodule ℝ E} {ι : Type*} [DecidableEq ι] (v : ι → b)
    {K L : Finset ι} (hKL : K ⊆ L) (μ : StrongDual ℝ b) (hμ : ∀ i ∈ K, μ (v i) ≠ 0) :
    thetaOf b (fun i : L => v i) μ * (thetaOf b (fun i : K => v i) μ)⁻¹ =
      ((gramVolume (fun i : K => (v i : E)) / gramVolume (fun i : L => (v i : E)) : ℝ) : ℂ) *
        ∏ i ∈ L \ K, (Complex.I * (μ (v i) : ℂ)) := by
  have hL : ∏ i : L, Complex.I * (μ (v i) : ℂ) =
      (∏ i ∈ L \ K, Complex.I * (μ (v i) : ℂ)) * ∏ i ∈ K, Complex.I * (μ (v i) : ℂ) := by
    rw [Finset.prod_coe_sort L (fun i => Complex.I * (μ (v i) : ℂ)), Finset.prod_sdiff hKL]
  have hK : ∏ i : K, (Complex.I * (μ (v i) : ℂ))⁻¹ = (∏ i ∈ K, Complex.I * (μ (v i) : ℂ))⁻¹ := by
    rw [Finset.prod_coe_sort K (fun i => (Complex.I * (μ (v i) : ℂ))⁻¹), Finset.prod_inv_distrib]
  have hne : ∏ i ∈ K, Complex.I * (μ (v i) : ℂ) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i hi =>
    mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr (hμ i hi))
  rw [thetaOf_inv]
  unfold thetaOf
  dsimp only
  rw [hL, hK, Complex.ofReal_div]
  by_cases hvol : (gramVolume (fun i : L => (v i : E)) : ℂ) = 0
  · rw [hvol]
    simp
  · field_simp

/-- The coefficient `θ_P θ_P^Q⁻¹` of the inversion formula, written for the face with vanishing
simple roots `K`: `vol(K) vol(Δ_P)⁻¹ ∏_{α ∈ Δ_P \ K} iΛ(α)`. -/
def chamberCoeff (P : Finset E) (K : Finset (simpleRoots a P)) (Λ : StrongDual ℝ a) : ℂ :=
  ((gramVolume (fun i : K => ((i.1 : a) : E)) /
      gramVolume (fun i : (Finset.univ : Finset (simpleRoots a P)) => ((i.1 : a) : E)) : ℝ) : ℂ) *
    ∏ i ∈ Finset.univ \ K, (Complex.I * (Λ (i : a) : ℂ))

theorem theta_eq_thetaOf_univ (hR : IsRootSet R) (hP : P ∈ parabolics R a) (Λ : StrongDual ℝ a) :
    theta a P Λ =
      thetaOf a (fun i : (Finset.univ : Finset (simpleRoots a P)) => (i.1 : a)) Λ := by
  have h := theta_inter_leviRoots hR hP (empty_mem_faces R a) (Finset.empty_subset P) Λ
  have hPR : P ⊆ R := Finset.mem_powerset.mp (Finset.mem_filter.mp hP).1
  rw [leviRoots_empty, Finset.inter_eq_left.mpr hPR, faceIndices_empty hR hP] at h
  exact h

/-- **The coefficients on a chamber.** -/
theorem theta_mul_inv_theta_inter (hR : IsRootSet R) (hP : P ∈ parabolics R a)
    (hQ : Q ∈ faces R a) (hQP : Q ⊆ P) (Λ : StrongDual ℝ a)
    (hΛ : ∀ i : simpleRoots a P, Λ (i : a) ≠ 0) :
    theta a P Λ * (theta a (P ∩ leviRoots R Q) Λ)⁻¹ = chamberCoeff P (faceIndices a P Q) Λ := by
  rw [theta_eq_thetaOf_univ hR hP, theta_inter_leviRoots hR hP hQ hQP Λ,
    thetaOf_mul_inv_thetaOf (fun i : simpleRoots a P => (i : a)) (Finset.subset_univ _) Λ
      (fun i _ => hΛ i)]
  rfl

section Wall

variable {γ : simpleRoots a P} {Q₁ : Finset E}

/-- On the wall face `Q₁` of the simple root `γ`, projection to the face space subtracts the
component along `γ`. -/
theorem coe_restrictedRoot_wall (hR : IsRootSet R) (hP : P ∈ parabolics R a)
    (hQ₁ : Q₁ ∈ faces R a) (hQ₁P : Q₁ ⊆ P) (hγ : faceIndices a P Q₁ = {γ}) {x : E} (hx : x ∈ a) :
    (restrictedRoot (faceSpace R a Q₁) x : E) = x - (ℝ ∙ ((γ : a) : E)).starProjection x := by
  have hspan : chamberSpan (faceIndices a P Q₁) = ℝ ∙ ((γ : a) : E) := by
    rw [hγ]
    unfold chamberSpan
    congr 1
    ext y
    simp [eq_comm]
  have hb : faceSpace R a Q₁ = a ⊓ (ℝ ∙ ((γ : a) : E))ᗮ := by
    rw [faceSpace_eq_chamberSpan_orthogonal hR hP hQ₁ hQ₁P, hspan]
  have hga : ((γ : a) : E) ∈ a := (γ : a).2
  have hpa : (ℝ ∙ ((γ : a) : E)).starProjection x ∈ a :=
    (Submodule.span_singleton_le_iff_mem _ _).mpr hga
      ((ℝ ∙ ((γ : a) : E)).orthogonalProjectionOnto x).2
  change (faceSpace R a Q₁).starProjection x = _
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
  · rw [hb]
    exact ⟨a.sub_mem hx hpa, Submodule.sub_starProjection_mem_orthogonal x⟩
  · intro w hw
    rw [hb] at hw
    rw [sub_sub_cancel]
    exact Submodule.inner_right_of_mem_orthogonal
      ((ℝ ∙ ((γ : a) : E)).orthogonalProjectionOnto x).2 hw.2

/-- **Gram volumes on a wall.** For simple roots `S ∋ γ`, `vol(S) = ‖γ‖ vol(S \ γ projected to the
wall)`. -/
theorem gramVolume_wall (hR : IsRootSet R) (ha : IsLeviSpace R a) (hP : P ∈ parabolics R a)
    (hQ₁ : Q₁ ∈ faces R a) (hQ₁P : Q₁ ⊆ P) (hγ : faceIndices a P Q₁ = {γ})
    (S : Finset (simpleRoots a P)) (hγS : γ ∈ S) :
    gramVolume (fun i : S => ((i.1 : a) : E)) = ‖((γ : a) : E)‖ *
      gramVolume (fun i : ↥(S \ {γ}) =>
        (restrictedRoot (faceSpace R a Q₁) ((i.1 : a) : E) : E)) := by
  let g : E := ((γ : a) : E)
  have hg0 : g ≠ 0 := by
    have h := (simpleRoots_independent hR ha hP).ne_zero γ
    exact fun hz => h (Subtype.ext hz)
  let p : S → Prop := fun i => i.1 = γ
  let u : {i : S // p i} → E := fun k => ((k.1.1 : a) : E)
  let w : {i : S // ¬ p i} → E := fun k => ((k.1.1 : a) : E)
  have hug (k : {i : S // p i}) : u k = g := by
    change ((k.1.1 : a) : E) = ((γ : a) : E)
    rw [k.2]
  have hu : ∀ k, u k ∈ ℝ ∙ g := fun k => by rw [hug k]; exact Submodule.mem_span_singleton_self g
  let _ : Unique {i : S // p i} :=
    ⟨⟨⟨⟨γ, hγS⟩, rfl⟩⟩, fun k => Subtype.ext (Subtype.ext k.2)⟩
  have hli : LinearIndependent ℝ u := LinearIndependent.of_subsingleton default (by rw [hug]; exact hg0)
  have hcard : Fintype.card {i : S // p i} = Module.finrank ℝ (ℝ ∙ g) := by
    rw [Fintype.card_unique, finrank_span_singleton hg0]
  have h := gramVolume_sumElim_sub_starProjection (ℝ ∙ g) u hu hli hcard w
  have h1 : gramVolume (fun i : S => ((i.1 : a) : E)) = gramVolume (Sum.elim u w) := by
    rw [← gramVolume_reindex (Equiv.sumCompl p).symm (Sum.elim u w)]
    congr 1
    funext i
    by_cases hi : p i
    · rw [Function.comp_apply, show (Equiv.sumCompl p).symm i = Sum.inl ⟨i, hi⟩ from
        (Equiv.symm_apply_eq _).mpr rfl]
      rfl
    · rw [Function.comp_apply, show (Equiv.sumCompl p).symm i = Sum.inr ⟨i, hi⟩ from
        (Equiv.symm_apply_eq _).mpr rfl]
      rfl
  have h2 : gramVolume u = ‖g‖ := by
    unfold gramVolume
    rw [show ‖g‖ = Real.sqrt ⟪u default, u default⟫ by
      rw [hug, real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg g)]]
    congr 1
    rw [show ⟪u default, u default⟫ =
      (Matrix.of fun i j : {i : S // p i} => ⟪u i, u j⟫) default default from rfl]
    convert Matrix.det_unique _
  let e' : ↥(S \ {γ}) ≃ {i : S // ¬ p i} :=
    { toFun := fun i => ⟨⟨i.1, (Finset.mem_sdiff.mp i.2).1⟩,
        fun h => (Finset.mem_sdiff.mp i.2).2 (Finset.mem_singleton.mpr h)⟩
      invFun := fun k => ⟨k.1.1, Finset.mem_sdiff.mpr ⟨k.1.2, fun h => k.2 (Finset.mem_singleton.mp h)⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have h3 : gramVolume (fun j => w j - (ℝ ∙ g).starProjection (w j)) =
      gramVolume (fun i : ↥(S \ {γ}) =>
        (restrictedRoot (faceSpace R a Q₁) ((i.1 : a) : E) : E)) := by
    rw [← gramVolume_reindex e' (fun j => w j - (ℝ ∙ g).starProjection (w j))]
    congr 1
    funext i
    rw [Function.comp_apply, coe_restrictedRoot_wall hR hP hQ₁ hQ₁P hγ (i.1 : a).2]
    rfl
  rw [h1, h, h2, h3]

/-- **The coefficients on a wall.** On the wall face `Q₁` of `γ`, a chamber of its own space, the
coefficients of the inversion formula are those of the chamber `P`, evaluated at the extended
parameter. -/
theorem theta_wall_mul_inv (hR : IsRootSet R) (ha : IsLeviSpace R a) (hP : P ∈ parabolics R a)
    (hQ₁ : Q₁ ∈ faces R a) (hQ₁P : Q₁ ⊆ P) (hγ : faceIndices a P Q₁ = {γ})
    (hQ : Q ∈ faces R a) (hQQ₁ : Q ⊆ Q₁) (μ : StrongDual ℝ (faceSpace R a Q₁))
    (hμ : ∀ i : simpleRoots a P, i ≠ γ →
      μ (restrictedRoot (faceSpace R a Q₁) ((i : a) : E)) ≠ 0) :
    theta (faceSpace R a Q₁) Q₁ μ * (theta (faceSpace R a Q₁) (Q₁ ∩ leviRoots R Q) μ)⁻¹ =
      chamberCoeff P (faceIndices a P Q) (extendParam (faceSpace R a Q₁) a μ) := by
  have hQ₁R : Q₁ ⊆ R := Finset.mem_powerset.mp (Finset.mem_filter.mp hQ₁).1
  have h1 := theta_face_leviRoots hR ha hP hQ₁ (empty_mem_faces R a) hQ₁P
    (Finset.empty_subset Q₁) μ
  rw [leviRoots_empty, Finset.inter_eq_left.mpr hQ₁R, faceIndices_empty hR hP, hγ] at h1
  have h2 := theta_face_leviRoots hR ha hP hQ₁ hQ hQ₁P hQQ₁ μ
  rw [hγ] at h2
  have hγK : γ ∈ faceIndices a P Q := by
    have := faceIndices_subset (a := a) (P := P) hQQ₁
    rw [hγ] at this
    exact this (Finset.mem_singleton_self γ)
  rw [h1, h2, thetaOf_mul_inv_thetaOf
    (fun i : simpleRoots a P => restrictedRoot (faceSpace R a Q₁) ((i : a) : E))
    (Finset.sdiff_subset_sdiff (Finset.subset_univ _) le_rfl) μ
    (fun i hi => hμ i (fun h => (Finset.mem_sdiff.mp hi).2 (Finset.mem_singleton.mpr h)))]
  unfold chamberCoeff
  have hvK := gramVolume_wall hR ha hP hQ₁ hQ₁P hγ (faceIndices a P Q) hγK
  have hvU := gramVolume_wall hR ha hP hQ₁ hQ₁P hγ Finset.univ (Finset.mem_univ γ)
  have hg : ‖((γ : a) : E)‖ ≠ 0 := by
    have h := (simpleRoots_independent hR ha hP).ne_zero γ
    exact norm_ne_zero_iff.mpr fun hz => h (Subtype.ext hz)
  have hset : (Finset.univ \ {γ}) \ (faceIndices a P Q \ {γ}) =
      Finset.univ \ faceIndices a P Q := by
    ext i
    simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_singleton, true_and]
    constructor
    · rintro ⟨hne, h⟩ hi
      exact h ⟨hi, hne⟩
    · intro hi
      exact ⟨fun he => hi (he ▸ hγK), fun h => hi h.1⟩
  rw [hset, hvK, hvU, mul_div_mul_left _ _ hg]
  rfl

end Wall

end Langlands.Endoscopy.Weighted
