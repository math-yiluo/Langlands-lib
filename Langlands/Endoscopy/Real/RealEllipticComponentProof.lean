import Langlands.Endoscopy.Real.RealEllipticComponentStatement

/-! # The reciprocal torus in an odd special orthogonal group -/

noncomputable section

namespace Langlands.Endoscopy.Real

open EllipticInvolution Langlands.QuadraticForm

namespace EllipticComponent

variable {I : Type}

/-- The two isotropic axes of each ordinary plane and the distinguished line. -/
private def axes (I : Type) : OddSpace I ≃ₗ[ℂ] (Option (I ⊕ I) → ℂ) where
  toFun x j := match j with
    | none => x.2
    | some (.inl i) => (x.1 i).1
    | some (.inr i) => (x.1 i).2
  invFun v := (fun i => (v (some (.inl i)), v (some (.inr i))), v none)
  left_inv _ := rfl
  right_inv _ := by funext j; rcases j with _ | (i | i) <;> rfl
  map_add' _ _ := by funext j; rcases j with _ | (i | i) <;> rfl
  map_smul' _ _ := by funext j; rcases j with _ | (i | i) <;> rfl

private def multiplier (a : I → ℂˣ) : Option (I ⊕ I) → ℂ
  | none => 1
  | some (.inl i) => (a i).val
  | some (.inr i) => ((a i)⁻¹).val

private theorem axes_diagonal (a : I → ℂˣ) (x : OddSpace I) (j : Option (I ⊕ I)) :
    axes I (diagonalAction a x) j = multiplier a j * axes I x j := by
  rcases j with _ | (i | i)
  · exact (one_mul _).symm
  · rfl
  · rfl

/-- Any two distinct axes can be separated by varying one torus coordinate. -/
private theorem separate_axes (i j : Option (I ⊕ I)) (hne : i ≠ j) :
    ∃ a : I → ℂˣ, multiplier a i ≠ multiplier a j := by
  classical
  let a (k l : I) : ℂˣ := if l = k then Units.mk0 2 (by norm_num) else 1
  rcases i with _ | (i | i)
  · rcases j with _ | (j | j)
    · exact (hne rfl).elim
    · exact ⟨a j, by norm_num [multiplier, a]⟩
    · exact ⟨a j, by norm_num [multiplier, a]⟩
  all_goals
    refine ⟨a i, ?_⟩
    rcases j with _ | (j | j)
    · norm_num [multiplier, a]
    all_goals
      by_cases h : j = i
      · subst j
        first | exact (hne rfl).elim | norm_num [multiplier, a]
      · norm_num [multiplier, a, h]

variable [Fintype I]

/-- In the axis coordinates commutation with every torus element kills each
entry between distinct weights. -/
private theorem commuting_diagonal (g : OddSpace I ≃ₗ[ℂ] OddSpace I)
    (hg : ∀ a, Function.Commute g (diagonalAction a)) :
    ∃ d : Option (I ⊕ I) → ℂ, ∀ x i, axes I (g x) i = d i * axes I x i := by
  classical
  let A := axes I
  let F := A.toLinearMap ∘ₗ g.toLinearMap ∘ₗ A.symm.toLinearMap
  let d := fun i => F (Pi.single i 1) i
  have hF : LinearMap.toMatrix' F = Matrix.diagonal d := by
    ext i j
    rw [LinearMap.toMatrix'_apply, Matrix.diagonal_apply]
    by_cases hij : i = j
    · subst j
      exact (ite_eq_left rfl).symm
    rw [ite_eq_right hij]
    obtain ⟨a, ha⟩ := separate_axes j i (Ne.symm hij)
    let x := A.symm (Pi.single j 1)
    have hx : axes I x = Pi.single j 1 := A.apply_symm_apply _
    have hv : diagonalAction a x = multiplier a j • x := by
      apply (axes I).injective
      rw [map_smul, hx]
      funext k
      rw [axes_diagonal, hx]
      by_cases h : k = j <;> simp [h]
    have he := hg a x
    rw [hv, map_smul] at he
    have h := congrArg (fun z => axes I z i) he
    simp only [map_smul, Pi.smul_apply, smul_eq_mul, axes_diagonal] at h
    exact (mul_eq_mul_right_iff.mp h).resolve_left ha
  refine ⟨d, fun x i => ?_⟩
  have h := Matrix.mulVec_diagonal d (A x) i
  rw [← hF, LinearMap.toMatrix'_mulVec] at h
  change A (g (A.symm (A x))) i = _ at h
  rwa [A.symm_apply_apply] at h

/-- Reciprocal pairs leave just the multiplier on the distinguished line in the determinant. -/
private theorem det_on_axes (g : OddSpace I ≃ₗ[ℂ] OddSpace I) (d : Option (I ⊕ I) → ℂ)
    (hg : ∀ x i, axes I (g x) i = d i * axes I x i)
    (hp : ∀ i, d (some (.inl i)) * d (some (.inr i)) = 1) :
    g.toLinearMap.det = d none := by
  classical
  let A := axes I
  have hm : LinearMap.toMatrix' (A.toLinearMap ∘ₗ g.toLinearMap ∘ₗ A.symm.toLinearMap) =
      Matrix.diagonal d := by
    ext i j
    rw [LinearMap.toMatrix'_apply, Matrix.diagonal_apply]
    change axes I (g ((axes I).symm (Pi.single j 1))) i = _
    rw [hg, LinearEquiv.apply_symm_apply]
    by_cases h : i = j <;> simp [h]
  rw [← LinearMap.det_conj _ A, ← LinearMap.det_toMatrix', hm, Matrix.det_diagonal,
    Fintype.prod_option, Fintype.prod_sum_type, ← Finset.prod_mul_distrib]
  simp [hp]

/-- Pair the two coordinate vectors on each hyperbolic plane. -/
private theorem reciprocal_of_isometry (c : ℂ) (g : OddSpace I ≃ₗ[ℂ] OddSpace I)
    (hb : g ∈ isometries (form c)) (d : Option (I ⊕ I) → ℂ)
    (hg : ∀ x i, axes I (g x) i = d i * axes I x i) (i : I) :
    d (some (.inl i)) * d (some (.inr i)) = 1 := by
  classical
  have h₁ (x : OddSpace I) (j : I) : ((g x).1 j).1 = d (some (.inl j)) * (x.1 j).1 :=
    hg x (some (.inl j))
  have h₂ (x : OddSpace I) (j : I) : ((g x).1 j).2 = d (some (.inr j)) * (x.1 j).2 :=
    hg x (some (.inr j))
  have h₀ (x : OddSpace I) : (g x).2 = d none * x.2 := hg x none
  simpa [form, h₁, h₂, h₀, Pi.single_apply, apply_ite Prod.fst, apply_ite Prod.snd,
    mul_ite, ite_mul] using hb (Pi.single i (1, 0), 0) (Pi.single i (0, 1), 0)

private theorem diagonal_proper (c : ℂ) (a : I → ℂˣ) :
    diagonalAction a ∈ properActions (quadratic I c) := by
  let g : OddSpace I ≃ₗ[ℂ] OddSpace I :=
    { toFun := diagonalAction a
      invFun := diagonalAction a⁻¹
      left_inv := by intro x; exact Prod.ext (funext fun i => by simp [diagonalAction, pairScale]) rfl
      right_inv := by intro x; exact Prod.ext (funext fun i => by simp [diagonalAction, pairScale]) rfl
      map_add' := by
        intro x y
        exact Prod.ext (funext fun i => by simp [diagonalAction, pairScale, mul_add]) rfl
      map_smul' := by
        intro z x
        exact Prod.ext (funext fun i => by simp [diagonalAction, pairScale, mul_left_comm]) rfl }
  have hb : g ∈ isometries (form c) := by
    intro x y
    unfold form
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    change ((a i).val * (x.1 i).1) * (((a i)⁻¹).val * (y.1 i).2) +
      (((a i)⁻¹).val * (x.1 i).2) * ((a i).val * (y.1 i).1) = _
    rw [mul_mul_mul_comm, mul_mul_mul_comm ((a i)⁻¹).val, Units.mul_inv, Units.inv_mul,
      one_mul, one_mul]
  have hd : g.toLinearMap.det = 1 :=
    det_on_axes g (multiplier a) (axes_diagonal a) (fun i => Units.mul_inv (a i))
  exact ⟨⟨⟨g, (preserves_iff c g).mp hb⟩, hd⟩, rfl⟩

end EllipticComponent

open EllipticComponent

/-- The reciprocal diagonal actions form their own centralizer in the special orthogonal group. -/
theorem realEllipticComponent : RealEllipticComponentStatement := by
  intro I _ c _
  ext f
  constructor
  · rintro ⟨⟨⟨g, hdet⟩, rfl⟩, hcomm⟩
    obtain ⟨d, hd⟩ := commuting_diagonal g.toLinearEquiv hcomm
    have hp := reciprocal_of_isometry c g.toLinearEquiv ((preserves_iff c _).mpr g.map_app) d hd
    have h₀ : d none = 1 := (det_on_axes g.toLinearEquiv d hd hp).symm.trans hdet
    let a : I → ℂˣ := fun i => Units.mkOfMulEqOne _ _ (hp i)
    refine ⟨a, ?_⟩
    funext x
    apply (axes I).injective
    funext i
    change axes I (diagonalAction a x) i = axes I (g.toLinearEquiv x) i
    rw [axes_diagonal, hd]
    rcases i with _ | (i | i)
    · rw [h₀]; rfl
    · rfl
    · rfl
  · rintro ⟨a, rfl⟩
    refine ⟨diagonal_proper c a, fun b x => ?_⟩
    apply (axes I).injective
    funext i
    simp only [axes_diagonal, mul_left_comm (multiplier a i) (multiplier b i)]

end Langlands.Endoscopy.Real
