import Langlands.Endoscopy.Data.OutFixedTorus
import Mathlib.Analysis.Matrix.Spectrum

/-! # Weights of a commutative family of skew-Hermitian matrices

A commutative real subspace `𝔱` of skew-Hermitian matrices is simultaneously diagonalized by a
unitary matrix. An invertible matrix `w` whose conjugation maps `𝔱` into itself permutes the
diagonal coordinates of the diagonalized family, and a choice of target coordinate for each
source coordinate determines the restriction of conjugation by `w` to `𝔱`. This gives a map
`GL_n(ℂ) → (Fin n → Fin n)` separating the restrictions to `𝔱` of such conjugations.
-/

noncomputable section
set_option autoImplicit false

open Matrix Langlands.LinearLieGroup Langlands.Endoscopy.Data.OutKernel

namespace Langlands.Stabilization.Elliptic.OutFiniteWeights

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

variable {n : ℕ}

local notation "𝕄" => Matrix (Fin n) (Fin n) ℂ

/-- A set of matrices all of whose elements are diagonal. -/
def IsDiagonalSet (S : Set 𝕄) : Prop :=
  ∀ X ∈ S, ∀ i j, i ≠ j → X i j = 0

/-- The coordinate `j` is a target of the coordinate `i` under conjugation by `w`: the `j`-th
diagonal entry of `w X w⁻¹` is the `i`-th diagonal entry of `X` for every `X ∈ S`. -/
def IsTarget (S : Set 𝕄) (w : GL (Fin n) ℂ) (i j : Fin n) : Prop :=
  ∀ X ∈ S, (conjLin w X) j j = X i i

/-- For a diagonal matrix `Y`, `(Y * M) j i = Y j j * M j i`. -/
theorem diag_mul_apply {Y : 𝕄} (hY : ∀ a b, a ≠ b → Y a b = 0) (M : 𝕄) (j i : Fin n) :
    (Y * M) j i = Y j j * M j i := by
  rw [mul_apply, Finset.sum_eq_single j]
  · intro b _ hb
    rw [hY j b (Ne.symm hb), zero_mul]
  · intro h
    exact absurd (Finset.mem_univ j) h

/-- For a diagonal matrix `Y`, `(M * Y) j i = M j i * Y i i`. -/
theorem mul_diag_apply {Y : 𝕄} (hY : ∀ a b, a ≠ b → Y a b = 0) (M : 𝕄) (j i : Fin n) :
    (M * Y) j i = M j i * Y i i := by
  rw [mul_apply, Finset.sum_eq_single i]
  · intro b _ hb
    rw [hY b i hb, mul_zero]
  · intro h
    exact absurd (Finset.mem_univ i) h

/-- A column of an invertible matrix is nonzero. -/
theorem exists_ne_zero_col (w : GL (Fin n) ℂ) (i : Fin n) : ∃ j, (w : 𝕄) j i ≠ 0 := by
  by_contra h
  simp only [not_exists, ne_eq, not_not] at h
  have hv : (w : 𝕄) *ᵥ Pi.single i 1 = 0 := by
    ext j
    rw [mulVec_single_one]
    exact h j
  have hinj := (Matrix.mulVec_injective_iff_isUnit.mpr w.isUnit)
  have h0 : (w : 𝕄) *ᵥ (0 : Fin n → ℂ) = 0 := mulVec_zero _
  have := hinj (hv.trans h0.symm)
  have h1 := congrFun this i
  simp at h1

/-- Every coordinate has a target. -/
theorem exists_isTarget {S : Set 𝕄} (hS : IsDiagonalSet S) {w : GL (Fin n) ℂ}
    (hw : ∀ X ∈ S, conjLin w X ∈ S) (i : Fin n) : ∃ j, IsTarget S w i j := by
  obtain ⟨j, hj⟩ := exists_ne_zero_col w i
  refine ⟨j, fun X hX => ?_⟩
  have hY := hS _ (hw X hX)
  have e : conjLin w X * (w : 𝕄) = (w : 𝕄) * X := by
    rw [conjLin_apply, mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, mul_one]
  have e2 := congrFun (congrFun e j) i
  rw [diag_mul_apply hY, mul_diag_apply (hS X hX)] at e2
  rw [mul_comm] at e2
  exact mul_left_cancel₀ hj e2

/-- Every coordinate is a target. -/
theorem exists_isTarget_of {S : Set 𝕄} (hS : IsDiagonalSet S) {w : GL (Fin n) ℂ}
    (hw : ∀ X ∈ S, conjLin w X ∈ S) (j : Fin n) : ∃ i, IsTarget S w i j := by
  obtain ⟨i, hi⟩ := exists_ne_zero_col w⁻¹ j
  refine ⟨i, fun X hX => ?_⟩
  have hY := hS _ (hw X hX)
  have e : ((w⁻¹ : GL (Fin n) ℂ) : 𝕄) * conjLin w X = X * ((w⁻¹ : GL (Fin n) ℂ) : 𝕄) := by
    rw [conjLin_apply, ← mul_assoc, ← mul_assoc, ← Units.val_mul, inv_mul_cancel,
      Units.val_one, one_mul]
  have e2 := congrFun (congrFun e i) j
  rw [mul_diag_apply hY, diag_mul_apply (hS X hX)] at e2
  rw [mul_comm (X i i)] at e2
  exact mul_left_cancel₀ hi e2

open Classical in
/-- A chosen target coordinate for each coordinate. -/
def target (S : Set 𝕄) (w : GL (Fin n) ℂ) (i : Fin n) : Fin n :=
  if h : ∃ j, IsTarget S w i j then h.choose else i

theorem isTarget_target {S : Set 𝕄} (hS : IsDiagonalSet S) {w : GL (Fin n) ℂ}
    (hw : ∀ X ∈ S, conjLin w X ∈ S) (i : Fin n) : IsTarget S w i (target S w i) := by
  have h := exists_isTarget hS hw i
  unfold target
  split_ifs
  exact h.choose_spec

/-- **The targets determine the conjugation.** Two invertible matrices whose conjugations map
the diagonal set `S` into itself, the first one onto `S`, and which have the same chosen
targets, act in the same way on `S`. -/
theorem conjLin_eq_of_target_eq {S : Set 𝕄} (hS : IsDiagonalSet S) {w w' : GL (Fin n) ℂ}
    (hw : ∀ X ∈ S, conjLin w X ∈ S) (hws : ∀ Y ∈ S, ∃ X ∈ S, conjLin w X = Y)
    (hw' : ∀ X ∈ S, conjLin w' X ∈ S) (h : target S w = target S w') :
    ∀ X ∈ S, conjLin w X = conjLin w' X := by
  intro X hX
  ext j k
  by_cases hjk : j = k
  · subst hjk
    obtain ⟨i, hi⟩ := exists_isTarget_of hS hw j
    set j₀ := target S w i with hj₀
    have h1 : IsTarget S w i j₀ := isTarget_target hS hw i
    have h2 : IsTarget S w' i j₀ := by
      rw [hj₀, h]
      exact isTarget_target hS hw' i
    have hc : ∀ Y ∈ S, Y j j = Y j₀ j₀ := by
      intro Y hY
      obtain ⟨X', hX', rfl⟩ := hws Y hY
      rw [hi X' hX', h1 X' hX']
    rw [hi X hX, hc _ (hw' X hX), h2 X hX]
  · rw [hS _ (hw X hX) j k hjk, hS _ (hw' X hX) j k hjk]

/-- `conjLin w` is injective. -/
theorem conjLin_injective (w : GL (Fin n) ℂ) : Function.Injective (conjLin w) := by
  intro X Y h
  have e : ∀ Z : 𝕄, conjLin w⁻¹ (conjLin w Z) = Z := fun Z => by
    rw [← conjLin_mul_left, inv_mul_cancel, conjLin_one]
  rw [← e X, ← e Y, h]

/-- An invertible matrix whose conjugation maps a real subspace into itself maps it onto
itself. -/
theorem conjLin_surjective_of_mapsTo (𝔱 : Submodule ℝ 𝕄) {w : GL (Fin n) ℂ}
    (hw : ∀ T ∈ 𝔱, conjLin w T ∈ 𝔱) : ∀ T ∈ 𝔱, ∃ T' ∈ 𝔱, conjLin w T' = T := by
  let f : 𝔱 →ₗ[ℝ] 𝔱 := (conjLin w).restrict hw
  have hf : Function.Injective f := by
    intro a b hab
    apply Subtype.ext
    have := congrArg Subtype.val hab
    exact conjLin_injective w this
  have hs : Function.Surjective f := LinearMap.injective_iff_surjective.mp hf
  intro T hT
  obtain ⟨⟨T', hT'⟩, he⟩ := hs ⟨T, hT⟩
  exact ⟨T', hT', congrArg Subtype.val he⟩

/-- **Simultaneous diagonalization.** A commutative real subspace of skew-Hermitian matrices is
diagonalized by a unitary change of basis. -/
theorem exists_unitary_diagonal (𝔱 : Submodule ℝ 𝕄) (hskew : ∀ T ∈ 𝔱, Tᴴ = -T)
    (hcomm : ∀ X ∈ 𝔱, ∀ Y ∈ 𝔱, Commute X Y) :
    ∃ U : 𝕄, star U * U = 1 ∧ U * star U = 1 ∧
      ∀ T ∈ 𝔱, ∀ i j, i ≠ j → (star U * T * U) i j = 0 := by
  obtain ⟨H₁, hH₁, hreg⟩ := exists_regular_of_commute (B := traceForm n)
    (fun X hX => traceForm_pos hX) 𝔱 hcomm
    (fun T hT X Y => traceForm_commutator_skew (hskew T hT) X Y)
  set A : 𝕄 := Complex.I • H₁ with hAdef
  have hA : A.IsHermitian := by
    rw [IsHermitian, hAdef, conjTranspose_smul, hskew H₁ hH₁, smul_neg, Complex.star_def,
      Complex.conj_I, neg_smul, neg_neg]
  set U : 𝕄 := (hA.eigenvectorUnitary : 𝕄) with hUdef
  have hUU : star U * U = 1 := Unitary.coe_star_mul_self _
  have hUU' : U * star U = 1 := Unitary.coe_mul_star_self _
  have hD := hA.conjStarAlgAut_star_eigenvectorUnitary
  rw [Unitary.conjStarAlgAut_star_apply, ← hUdef] at hD
  set D : 𝕄 := diagonal (RCLike.ofReal ∘ hA.eigenvalues) with hDdef
  refine ⟨U, hUU, hUU', fun T hT i j hij => ?_⟩
  -- the projection onto the `j`-th eigenvector commutes with `A`, hence with `H₁` and `T`
  set E : 𝕄 := U * single j j 1 * star U with hEdef
  have hAE : Commute A E := by
    have hA' : A = U * D * star U := by
      rw [← hD]
      simp only [← mul_assoc]
      rw [hUU', one_mul, mul_assoc, hUU', mul_one]
    have hDE : Commute D (single j j 1) := by
      rw [hDdef]
      ext a b
      simp only [diagonal_mul, mul_diagonal, single_apply]
      split_ifs with h
      · obtain ⟨rfl, rfl⟩ := h
        ring
      · ring
    rw [hA', hEdef]
    unfold Commute SemiconjBy
    calc U * D * star U * (U * single j j 1 * star U) =
          U * (D * single j j 1) * star U := by
            simp only [mul_assoc]
            rw [← mul_assoc (star U) U, hUU, one_mul]
      _ = U * (single j j 1 * D) * star U := by rw [hDE.eq]
      _ = U * single j j 1 * star U * (U * D * star U) := by
            simp only [mul_assoc]
            rw [← mul_assoc (star U) U, hUU, one_mul]
  have hHE : Commute H₁ E := by
    have e : H₁ = (-Complex.I) • A := by
      rw [hAdef, smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul]
    rw [e]
    exact hAE.smul_left _
  have hTE : Commute T E := hreg E hHE T hT
  have hTE' : Commute (star U * T * U) (single j j 1) := by
    have e1 : star U * E * U = single j j 1 := by
      rw [hEdef]
      simp only [← mul_assoc]
      rw [hUU, one_mul, mul_assoc, hUU, mul_one]
    rw [← e1]
    unfold Commute SemiconjBy
    calc star U * T * U * (star U * E * U) = star U * (T * E) * U := by
          simp only [mul_assoc]
          rw [← mul_assoc U (star U), hUU', one_mul]
      _ = star U * (E * T) * U := by rw [hTE.eq]
      _ = star U * E * U * (star U * T * U) := by
          simp only [mul_assoc]
          rw [← mul_assoc U (star U), hUU', one_mul]
  have e := congrFun (congrFun hTE'.eq i) j
  rw [mul_single_apply_same, single_mul_apply_of_ne _ _ _ _ _ hij, mul_one] at e
  exact e

/-- The unit of `GL_n(ℂ)` given by a unitary matrix. -/
def unitOf (U : 𝕄) (h₁ : star U * U = 1) (h₂ : U * star U = 1) : GL (Fin n) ℂ :=
  ⟨U, star U, h₂, h₁⟩

/-- **The weight map.** For a commutative real subspace `𝔱` of skew-Hermitian matrices there is a
map `Φ : GL_n(ℂ) → (Fin n → Fin n)` such that two invertible matrices whose conjugations map
`𝔱` into itself and which have the same image under `Φ` act in the same way on `𝔱`. -/
theorem exists_weight_map (𝔱 : Submodule ℝ 𝕄) (hskew : ∀ T ∈ 𝔱, Tᴴ = -T)
    (hcomm : ∀ X ∈ 𝔱, ∀ Y ∈ 𝔱, Commute X Y) :
    ∃ Φ : GL (Fin n) ℂ → (Fin n → Fin n), ∀ w w' : GL (Fin n) ℂ,
      (∀ T ∈ 𝔱, conjLin w T ∈ 𝔱) → (∀ T ∈ 𝔱, conjLin w' T ∈ 𝔱) → Φ w = Φ w' →
        ∀ T ∈ 𝔱, conjLin w T = conjLin w' T := by
  obtain ⟨U, h₁, h₂, hdiag⟩ := exists_unitary_diagonal 𝔱 hskew hcomm
  set V := unitOf U h₁ h₂ with hV
  have hVinv : ((V⁻¹ : GL (Fin n) ℂ) : 𝕄) = star U := rfl
  have hVval : ((V : GL (Fin n) ℂ) : 𝕄) = U := rfl
  set S : Set 𝕄 := conjLin V⁻¹ '' (𝔱 : Set 𝕄) with hSdef
  have hS : IsDiagonalSet S := by
    rintro _ ⟨T, hT, rfl⟩ i j hij
    rw [conjLin_apply, hVinv, inv_inv, hVval]
    exact hdiag T hT i j hij
  have key : ∀ (w : GL (Fin n) ℂ) (T : 𝕄),
      conjLin (V⁻¹ * w * V) (conjLin V⁻¹ T) = conjLin V⁻¹ (conjLin w T) := by
    intro w T
    rw [← conjLin_mul_left, ← conjLin_mul_left]
    congr 1
    group
  have hmaps : ∀ w : GL (Fin n) ℂ, (∀ T ∈ 𝔱, conjLin w T ∈ 𝔱) →
      ∀ X ∈ S, conjLin (V⁻¹ * w * V) X ∈ S := by
    rintro w hw _ ⟨T, hT, rfl⟩
    rw [key]
    exact ⟨_, hw T hT, rfl⟩
  refine ⟨fun w => target S (V⁻¹ * w * V), fun w w' hw hw' hΦ T hT => ?_⟩
  have hws : ∀ Y ∈ S, ∃ X ∈ S, conjLin (V⁻¹ * w * V) X = Y := by
    rintro _ ⟨T', hT', rfl⟩
    obtain ⟨T'', hT'', he⟩ := conjLin_surjective_of_mapsTo 𝔱 hw T' hT'
    exact ⟨conjLin V⁻¹ T'', ⟨T'', hT'', rfl⟩, by rw [key, he]⟩
  have h := conjLin_eq_of_target_eq hS (hmaps w hw) hws (hmaps w' hw') hΦ
    (conjLin V⁻¹ T) ⟨T, hT, rfl⟩
  rw [key, key] at h
  exact conjLin_injective _ h

end Langlands.Stabilization.Elliptic.OutFiniteWeights
