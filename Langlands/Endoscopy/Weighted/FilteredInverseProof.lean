import Langlands.Endoscopy.Weighted.FilteredInverse
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-! # Proof of the uniform polynomial inverse of a filtered displacement -/

noncomputable section

namespace Langlands.Endoscopy.Weighted.Unramified

namespace FilteredInverse

open MvPolynomial Matrix

variable {F : Type*} [Field F] {n : ℕ}

section Algebra

variable {R S : Type*} [CommRing R] [Algebra F R] [CommRing S] [Algebra F S]

/-- The displacement `v ↦ p(-Av, v)` with coefficients in an `F`-algebra. -/
def disp (p : Fin n → MvPolynomial (Fin n ⊕ Fin n) F) (A : Matrix (Fin n) (Fin n) R)
    (v : Fin n → R) : Fin n → R :=
  fun i => aeval (Sum.elim (-(A *ᵥ v)) v) (p i)

/-- The correction step `v ↦ v + u • adj(1 - A) (w - p(-Av, v))`. -/
def step (p : Fin n → MvPolynomial (Fin n ⊕ Fin n) F) (A : Matrix (Fin n) (Fin n) R) (u : R)
    (w v : Fin n → R) : Fin n → R :=
  v + u • ((1 - A).adjugate *ᵥ (w - disp p A v))

/-- The `k`-th approximation, obtained from `0` by `k` correction steps. -/
def approx (p : Fin n → MvPolynomial (Fin n ⊕ Fin n) F) (A : Matrix (Fin n) (Fin n) R) (u : R)
    (w : Fin n → R) (k : ℕ) : Fin n → R :=
  (step p A u w)^[k] 0

theorem map_mulVec' (φ : R →ₐ[F] S) (M : Matrix (Fin n) (Fin n) R) (v : Fin n → R) :
    φ ∘ (M *ᵥ v) = M.map φ *ᵥ (φ ∘ v) :=
  funext fun i => RingHom.map_mulVec (φ : R →+* S) M v i

theorem map_disp (φ : R →ₐ[F] S) (p : Fin n → MvPolynomial (Fin n ⊕ Fin n) F)
    (A : Matrix (Fin n) (Fin n) R) (v : Fin n → R) :
    φ ∘ disp p A v = disp p (A.map φ) (φ ∘ v) := by
  funext i
  simp only [Function.comp_apply, disp]
  rw [← AlgHom.comp_apply, comp_aeval]
  have hf : (fun j => φ (Sum.elim (-(A *ᵥ v)) v j)) =
      Sum.elim (-(A.map φ *ᵥ (φ ∘ v))) (φ ∘ v) := by
    funext j
    cases j with
    | inl j =>
      simp only [Sum.elim_inl, Pi.neg_apply, map_neg]
      rw [← map_mulVec' φ A v]
      rfl
    | inr j => rfl
  rw [hf]

theorem map_step (φ : R →ₐ[F] S) (p : Fin n → MvPolynomial (Fin n ⊕ Fin n) F)
    (A : Matrix (Fin n) (Fin n) R) (u : R) (w v : Fin n → R) :
    φ ∘ step p A u w v = step p (A.map φ) (φ u) (φ ∘ w) (φ ∘ v) := by
  have hL : (1 - A).map φ = 1 - A.map φ := by
    ext i j
    simp [Matrix.one_apply, apply_ite φ]
  have hadj : (1 - A).adjugate.map φ = (1 - A.map φ).adjugate := by
    rw [← hL]
    exact RingHom.map_adjugate (φ : R →+* S) (1 - A)
  have hw : φ ∘ (w - disp p A v) = φ ∘ w - disp p (A.map φ) (φ ∘ v) := by
    rw [← map_disp]
    funext j
    simp
  have hM := map_mulVec' φ (1 - A).adjugate (w - disp p A v)
  rw [hadj, hw] at hM
  funext i
  have hi := congrFun hM i
  simp only [Function.comp_apply] at hi
  simp only [step, Function.comp_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, map_add,
    map_mul, hi]

theorem map_approx (φ : R →ₐ[F] S) (p : Fin n → MvPolynomial (Fin n ⊕ Fin n) F)
    (A : Matrix (Fin n) (Fin n) R) (u : R) (w : Fin n → R) (k : ℕ) :
    φ ∘ approx p A u w k = approx p (A.map φ) (φ u) (φ ∘ w) k := by
  induction k with
  | zero =>
    funext i
    simp [approx]
  | succ k ih =>
    simp only [approx, Function.iterate_succ_apply'] at ih ⊢
    rw [map_step, ih]

end Algebra

/-- The variables of the inverse: the entries of the matrix, the reciprocal of the
determinant of `1 - A` and the coordinates of the target. -/
abbrev Var (n : ℕ) := ((Fin n × Fin n) ⊕ Unit) ⊕ Fin n

/-- The generic matrix. -/
def genMatrix : Matrix (Fin n) (Fin n) (MvPolynomial (Var n) F) :=
  fun i j => X (Sum.inl (Sum.inl (i, j)))

/-- The variable standing for the reciprocal determinant. -/
def genInv : MvPolynomial (Var n) F :=
  X (Sum.inl (Sum.inr ()))

/-- The generic target vector. -/
def genTarget : Fin n → MvPolynomial (Var n) F :=
  fun j => X (Sum.inr j)

/-- The polynomial inverse: `d` correction steps with generic data. -/
def inversePoly (p : Fin n → MvPolynomial (Fin n ⊕ Fin n) F) (d : ℕ) :
    Fin n → MvPolynomial (Var n) F :=
  approx p genMatrix genInv genTarget d

theorem eval_inversePoly (p : Fin n → MvPolynomial (Fin n ⊕ Fin n) F) (d : ℕ)
    (A : Matrix (Fin n) (Fin n) F) (c : F) (w : Fin n → F) :
    (fun i => eval (Sum.elim (Sum.elim (Function.uncurry A) fun _ : Unit => c) w)
      (inversePoly p d i)) = approx p A c w d := by
  set x : Var n → F := Sum.elim (Sum.elim (Function.uncurry A) fun _ : Unit => c) w
  have h := map_approx (aeval x : MvPolynomial (Var n) F →ₐ[F] F) p genMatrix genInv
    genTarget d
  have hA : (genMatrix : Matrix (Fin n) (Fin n) (MvPolynomial (Var n) F)).map (aeval x) =
      A := by
    ext i j
    simp only [map_apply, genMatrix, aeval_X, x, Sum.elim_inl]
    rfl
  have hu : aeval x (genInv : MvPolynomial (Var n) F) = c := by
    simp [genInv, x]
  have hw : (aeval x) ∘ (genTarget : Fin n → MvPolynomial (Var n) F) = w := by
    funext j
    simp [genTarget, x]
  rw [hA, hu, hw] at h
  exact h

section Field

variable {L : Matrix (Fin n) (Fin n) F}

/-- An invertible matrix preserving a subspace maps it onto itself, so its inverse
preserves it too. -/
theorem inv_mulVec_mem (hdet : L.det ≠ 0) {W : Submodule F (Fin n → F)}
    (hW : ∀ s ∈ W, L *ᵥ s ∈ W) {r : Fin n → F} (hr : r ∈ W) : L⁻¹ *ᵥ r ∈ W := by
  have hinv : L⁻¹ * L = 1 := nonsing_inv_mul L (Ne.isUnit hdet)
  let f : W →ₗ[F] W := L.mulVecLin.restrict hW
  have hf : Function.Injective f := by
    intro a b hab
    have h : L *ᵥ (a : Fin n → F) = L *ᵥ b := congrArg Subtype.val hab
    apply Subtype.ext
    have h' := congrArg (L⁻¹ *ᵥ ·) h
    simpa only [mulVec_mulVec, hinv, one_mulVec] using h'
  obtain ⟨s, hs⟩ := (LinearMap.injective_iff_surjective.mp hf) ⟨r, hr⟩
  have hs' : L *ᵥ (s : Fin n → F) = r := congrArg Subtype.val hs
  rw [← hs', mulVec_mulVec, hinv, one_mulVec]
  exact s.2

/-- After `k` correction steps the residual lies in `W k`. -/
theorem residual_mem (Δ : (Fin n → F) → Fin n → F) (hdet : L.det ≠ 0)
    {W : ℕ → Submodule F (Fin n → F)} (hW0 : W 0 = ⊤)
    (hL : ∀ i, ∀ s ∈ W i, L *ᵥ s ∈ W i)
    (hΔ : ∀ i v, ∀ s ∈ W i, Δ (v + s) - Δ v - L *ᵥ s ∈ W (i + 1)) (w : Fin n → F) (k : ℕ) :
    w - Δ ((fun v => v + L⁻¹ *ᵥ (w - Δ v))^[k] 0) ∈ W k := by
  induction k with
  | zero =>
    rw [hW0]
    exact Submodule.mem_top
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    set v := (fun v => v + L⁻¹ *ᵥ (w - Δ v))^[k] 0
    have hs := inv_mulVec_mem hdet (hL k) ih
    have h := hΔ k v _ hs
    have hLs : L *ᵥ (L⁻¹ *ᵥ (w - Δ v)) = w - Δ v := by
      rw [mulVec_mulVec, mul_nonsing_inv L (Ne.isUnit hdet), one_mulVec]
    rw [hLs] at h
    have e : w - Δ (v + L⁻¹ *ᵥ (w - Δ v)) =
        -(Δ (v + L⁻¹ *ᵥ (w - Δ v)) - Δ v - (w - Δ v)) := by abel
    show w - Δ (v + L⁻¹ *ᵥ (w - Δ v)) ∈ W (k + 1)
    rw [e]
    exact (W (k + 1)).neg_mem h

/-- The filtration hypotheses force injectivity. -/
theorem injective_of_filtration (Δ : (Fin n → F) → Fin n → F) (hdet : L.det ≠ 0)
    {W : ℕ → Submodule F (Fin n → F)} {d : ℕ} (hW0 : W 0 = ⊤) (hWd : W d = ⊥)
    (hL : ∀ i, ∀ s ∈ W i, L *ᵥ s ∈ W i)
    (hΔ : ∀ i v, ∀ s ∈ W i, Δ (v + s) - Δ v - L *ᵥ s ∈ W (i + 1)) :
    Function.Injective Δ := by
  intro a b hab
  have key : ∀ k, b - a ∈ W k := by
    intro k
    induction k with
    | zero =>
      rw [hW0]
      exact Submodule.mem_top
    | succ k ih =>
      have h := hΔ k a (b - a) ih
      have e : a + (b - a) = b := by abel
      rw [e, hab, sub_self, zero_sub] at h
      have h' := inv_mulVec_mem hdet (hL (k + 1)) ((W (k + 1)).neg_mem h)
      rwa [neg_neg, mulVec_mulVec, nonsing_inv_mul L (Ne.isUnit hdet), one_mulVec] at h'
  have hd := key d
  rw [hWd, Submodule.mem_bot, sub_eq_zero] at hd
  exact hd.symm

end Field

end FilteredInverse

open Matrix FilteredInverse in
/-- The polynomial `inversePoly p d` inverts every admissible filtered displacement. -/
theorem filteredInverse : FilteredInverseStatement := by
  intro F _ n d p
  refine ⟨inversePoly p d, ?_⟩
  intro A L Δ y hdet W hW0 hWd _ hL hΔ
  have hΔeq : ∀ v, disp p A v = Δ v := fun v => rfl
  have hstep : step p A L.det⁻¹ = fun w v => v + L⁻¹ *ᵥ (w - Δ v) := by
    funext w v
    simp only [step, Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_mulVec, hΔeq]
    rfl
  have hy : ∀ w, y w = (fun v => v + L⁻¹ *ᵥ (w - Δ v))^[d] 0 := by
    intro w
    have h := eval_inversePoly p d A L.det⁻¹ w
    rw [approx, hstep] at h
    exact h
  have hinj := injective_of_filtration Δ hdet hW0 hWd hL hΔ
  have hright : ∀ w, Δ (y w) = w := by
    intro w
    have h := residual_mem Δ hdet hW0 hL hΔ w d
    rw [hWd, Submodule.mem_bot, sub_eq_zero] at h
    rw [hy]
    exact h.symm
  exact ⟨fun v => hinj (hright (Δ v)), hright⟩

end Langlands.Endoscopy.Weighted.Unramified
