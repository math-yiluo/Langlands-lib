import Langlands.Representation.NormalizedIntertwining.Archimedean.Basic
import Langlands.Geometry.Manifold.SquareSumWordBound
import Langlands.Representation.Archimedean.AdmissibleStableFinite

/-!
# Uniform moderate growth of irreducible admissible blocks

For an irreducible admissible block `π` of `GL_n(F)`, `F = ℝ` or `ℂ`, there is one exponent
`N` such that every iterated right derivative of every `K`-finite function of `π` is bounded by
a constant times the `N`th power of the height `unitHeight`. See the paired Markdown.
-/

noncomputable section

open scoped Manifold ContDiff Matrix Matrix.Norms.Operator ComplexConjugate TensorProduct

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

attribute [local instance 100] LieRing.ofAssociativeRing

namespace Langlands.NormalizedIntertwining.Archimedean.BlockUniformGrowth

open Langlands.GeneralLinear Langlands.Archimedean

/-! ### Frame sums of bilinear maps -/

section Frame

variable {L : Type*} [AddCommGroup L] [Module ℝ L] {ι : Type*} [Fintype ι]
  {W : Type*} [AddCommGroup W] [Module ℝ W]

/-- Let `B` be a symmetric real bilinear form and `e` a finite family with
`Y = ∑ c, B Y (e c) • e c` for all `Y`. If `Φ` has a right inverse `Ψ` that is its adjoint for
`B`, then `∑ b, β (Φ (e b)) (Φ (e b)) = ∑ b, β (e b) (e b)` for every bilinear map `β`. -/
theorem sum_bilinear_frame_comp (B : L →ₗ[ℝ] L →ₗ[ℝ] ℝ) (hB : ∀ Y Z, B Y Z = B Z Y)
    (e : ι → L) (hrec : ∀ Y, ∑ c, B Y (e c) • e c = Y)
    (Φ Ψ : L →ₗ[ℝ] L) (hadj : ∀ Y Z, B (Φ Y) Z = B Y (Ψ Z)) (hΦΨ : ∀ Y, Φ (Ψ Y) = Y)
    (β : L →ₗ[ℝ] L →ₗ[ℝ] W) :
    ∑ b, β (Φ (e b)) (Φ (e b)) = ∑ b, β (e b) (e b) := by
  have hexp : ∀ Y Z, β Y Z = ∑ c, ∑ d, (B Y (e c) * B Z (e d)) • β (e c) (e d) := by
    intro Y Z
    conv_lhs => rw [← hrec Y, ← hrec Z]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, Finset.smul_sum,
      smul_smul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => by rw [mul_comm]
  have hpars : ∀ Y Z, ∑ b, B (e b) Y * B (e b) Z = B Y Z := by
    intro Y Z
    conv_rhs => rw [← hrec Z]
    rw [map_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [map_smul, smul_eq_mul, hB (e b) Y, hB (e b) Z, mul_comm]
  have hcoef : ∀ c d, ∑ b, B (Φ (e b)) (e c) * B (Φ (e b)) (e d) = B (e c) (e d) := by
    intro c d
    simp only [hadj]
    rw [hpars, ← hadj, hΦΨ]
  calc ∑ b, β (Φ (e b)) (Φ (e b))
      = ∑ b, ∑ c, ∑ d, (B (Φ (e b)) (e c) * B (Φ (e b)) (e d)) • β (e c) (e d) :=
        Finset.sum_congr rfl fun b _ => hexp _ _
    _ = ∑ c, ∑ d, (∑ b, B (Φ (e b)) (e c) * B (Φ (e b)) (e d)) • β (e c) (e d) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [Finset.sum_comm]
        simp only [Finset.sum_smul]
    _ = ∑ c, ∑ d, B (e c) (e d) • β (e c) (e d) := by simp only [hcoef]
    _ = ∑ c, β (e c) (e c) := by
        refine Finset.sum_congr rfl fun c _ => ?_
        have h := congrArg (β (e c)) (hrec (e c))
        rw [← h, map_sum]
        simp only [map_smul]

end Frame

/-! ### A real frame of `𝔤𝔩_n(F)` -/

variable {F : Type} [RCLike F] {n : ℕ}

/-- The real frame of `𝔤𝔩_n(F)`: the matrix units `E_pq` (`s = 0`) and `I • E_pq` (`s = 1`).
For `F = ℝ` the second kind vanishes. -/
def frame (b : Fin n × Fin n × Fin 2) : Matrix (Fin n) (Fin n) F :=
  Matrix.single b.1 b.2.1 (if b.2.2 = 0 then (1 : F) else RCLike.I)

/-- The real trace form `⟨Y, Z⟩ = Re tr(Y Zᴴ)` on `𝔤𝔩_n(F)`. -/
def traceForm : Matrix (Fin n) (Fin n) F →ₗ[ℝ] Matrix (Fin n) (Fin n) F →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun Y Z => RCLike.re (Matrix.trace (Y * Zᴴ)))
    (fun Y₁ Y₂ Z => by simp [Matrix.add_mul, Matrix.trace_add])
    (fun r Y Z => by simp [Matrix.trace_smul, RCLike.smul_re])
    (fun Y Z₁ Z₂ => by simp [Matrix.conjTranspose_add, Matrix.mul_add, Matrix.trace_add])
    (fun r Y Z => by simp [Matrix.conjTranspose_smul, Matrix.trace_smul, RCLike.smul_re])

theorem traceForm_apply (Y Z : Matrix (Fin n) (Fin n) F) :
    traceForm Y Z = RCLike.re (Matrix.trace (Y * Zᴴ)) := rfl

theorem traceForm_comm (Y Z : Matrix (Fin n) (Fin n) F) : traceForm Y Z = traceForm Z Y := by
  rw [traceForm_apply, traceForm_apply]
  have h := Matrix.trace_conjTranspose (Y * Zᴴ)
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose] at h
  rw [h]
  exact (RCLike.conj_re _).symm

theorem traceForm_apply_sum (Y Z : Matrix (Fin n) (Fin n) F) :
    traceForm Y Z = ∑ i, ∑ j, RCLike.re (Y i j * conj (Z i j)) := by
  rw [traceForm_apply]
  simp [Matrix.trace, Matrix.mul_apply, map_sum]

theorem traceForm_single (Y : Matrix (Fin n) (Fin n) F) (p q : Fin n) (c : F) :
    traceForm Y (Matrix.single p q c) = RCLike.re (Y p q * conj c) := by
  rw [traceForm_apply_sum, Finset.sum_eq_single p, Finset.sum_eq_single q]
  · rw [Matrix.single_apply_same]
  · intro j _ hj
    rw [Matrix.single_apply_of_col_ne _ _ (Ne.symm hj), map_zero, mul_zero, map_zero]
  · simp
  · intro i _ hi
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [Matrix.single_apply_of_row_ne (Ne.symm hi), map_zero, mul_zero, map_zero]
  · simp

theorem re_smul_one_add_re_smul_I (z : F) :
    RCLike.re (z * conj 1) • (1 : F) + RCLike.re (z * conj RCLike.I) • (RCLike.I : F) = z := by
  have h : RCLike.re (z * conj RCLike.I) = RCLike.im z := by
    rw [RCLike.conj_I, mul_neg, map_neg, RCLike.mul_re, RCLike.I_re, mul_zero, zero_sub,
      neg_neg, RCLike.I_im]
  rw [h, map_one, mul_one, RCLike.real_smul_eq_coe_mul, RCLike.real_smul_eq_coe_mul, mul_one]
  exact RCLike.re_add_im z

/-- The frame reconstructs every matrix from its trace-form coefficients. -/
theorem sum_traceForm_frame_smul (Y : Matrix (Fin n) (Fin n) F) :
    ∑ b, traceForm Y (frame b) • frame b = Y := by
  conv_rhs => rw [Matrix.matrix_eq_sum_single Y]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [Fin.sum_univ_two]
  simp only [frame, traceForm_single, Matrix.smul_single, ← Matrix.single_add]
  congr 1
  simpa using re_smul_one_add_re_smul_I (Y p q)

/-- The number of frame vectors. -/
abbrev frameCard (n : ℕ) : ℕ := Fintype.card (Fin n × Fin n × Fin 2)

/-- The frame, indexed by `Fin (frameCard n)`. -/
def frameDir (i : Fin (frameCard n)) : Matrix (Fin n) (Fin n) F :=
  frame ((Fintype.equivFin _).symm i)

theorem sum_traceForm_frameDir_smul (Y : Matrix (Fin n) (Fin n) F) :
    ∑ i, traceForm Y (frameDir i) • frameDir i = Y := by
  have h := Equiv.sum_comp (Fintype.equivFin (Fin n × Fin n × Fin 2)).symm
    (fun b => traceForm Y (frame b) • (frame b : Matrix (Fin n) (Fin n) F))
  exact h.trans (sum_traceForm_frame_smul Y)

theorem span_frameDir : Submodule.span ℝ (Set.range (frameDir (F := F) (n := n))) = ⊤ := by
  refine eq_top_iff.mpr fun Y _ => ?_
  rw [← sum_traceForm_frameDir_smul Y]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

/-- The real-linear map `Y ↦ a Y b`. -/
def conjMap (a b : Matrix (Fin n) (Fin n) F) :
    Matrix (Fin n) (Fin n) F →ₗ[ℝ] Matrix (Fin n) (Fin n) F where
  toFun Y := a * Y * b
  map_add' Y Z := by simp only [Matrix.mul_add, Matrix.add_mul]
  map_smul' r Y := by simp only [Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply]

theorem traceForm_conj {g : Langlands.GeneralLinear n F} (hg : g ∈ unitaryCompact F n)
    (Y Z : Matrix (Fin n) (Fin n) F) :
    traceForm ((g : Matrix (Fin n) (Fin n) F) * Y *
        ((g⁻¹ : Langlands.GeneralLinear n F) : Matrix (Fin n) (Fin n) F)) Z =
      traceForm Y (((g⁻¹ : Langlands.GeneralLinear n F) : Matrix (Fin n) (Fin n) F) * Z *
        (g : Matrix (Fin n) (Fin n) F)) := by
  have hg' : (g : Matrix (Fin n) (Fin n) F) ∈ Matrix.unitaryGroup (Fin n) F := hg
  have hstar : ((g⁻¹ : Langlands.GeneralLinear n F) : Matrix (Fin n) (Fin n) F) =
      star (g : Matrix (Fin n) (Fin n) F) :=
    Units.inv_eq_of_mul_eq_one_right (Matrix.mem_unitaryGroup_iff.mp hg')
  rw [traceForm_apply, traceForm_apply, hstar, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  congr 1
  rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.trace_mul_comm (g : Matrix (Fin n) (Fin n) F)]
  simp only [Matrix.mul_assoc]

theorem conjMap_conjMap {g : Langlands.GeneralLinear n F} (Y : Matrix (Fin n) (Fin n) F) :
    conjMap (g : Matrix (Fin n) (Fin n) F)
        ((g⁻¹ : Langlands.GeneralLinear n F) : Matrix (Fin n) (Fin n) F)
      (conjMap ((g⁻¹ : Langlands.GeneralLinear n F) : Matrix (Fin n) (Fin n) F)
        (g : Matrix (Fin n) (Fin n) F) Y) = Y := by
  have h1 : (g : Matrix (Fin n) (Fin n) F) *
      ((g⁻¹ : Langlands.GeneralLinear n F) : Matrix (Fin n) (Fin n) F) = 1 := by
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  change (g : Matrix (Fin n) (Fin n) F) *
      (((g⁻¹ : Langlands.GeneralLinear n F) : Matrix (Fin n) (Fin n) F) * Y *
        (g : Matrix (Fin n) (Fin n) F)) *
      ((g⁻¹ : Langlands.GeneralLinear n F) : Matrix (Fin n) (Fin n) F) = Y
  calc _ = ((g : Matrix (Fin n) (Fin n) F) *
          ((g⁻¹ : Langlands.GeneralLinear n F) : Matrix (Fin n) (Fin n) F)) * Y *
        ((g : Matrix (Fin n) (Fin n) F) *
          ((g⁻¹ : Langlands.GeneralLinear n F) : Matrix (Fin n) (Fin n) F)) := by
        simp only [Matrix.mul_assoc]
    _ = Y := by rw [h1, Matrix.one_mul, Matrix.mul_one]

/-! ### The frame Laplacian on functions -/

/-- `(Y, Z) ↦ R(Y) R(Z) h` as a real bilinear map, for a smooth function `h`. -/
def derivativePair {h : Langlands.GeneralLinear n F → ℂ}
    (hh : ContMDiff (matrixModel F n) 𝓘(ℝ, ℂ) ∞ h) :
    Matrix (Fin n) (Fin n) F →ₗ[ℝ] Matrix (Fin n) (Fin n) F →ₗ[ℝ]
      (Langlands.GeneralLinear n F → ℂ) :=
  LinearMap.mk₂ ℝ
    (fun Y Z => rightDerivative (matrixModel F n) Y (rightDerivative (matrixModel F n) Z h))
    (fun Y₁ Y₂ Z => rightDerivative_add_left Y₁ Y₂ _)
    (fun r Y Z => rightDerivative_smul_left r Y _)
    (fun Y Z₁ Z₂ => by
      rw [rightDerivative_add_left Z₁ Z₂ h]
      exact rightDerivative_add (contMDiff_rightDerivative hh Z₁)
        (contMDiff_rightDerivative hh Z₂) Y)
    (fun r Y Z => by
      rw [rightDerivative_smul_left r Z h]
      have hc : ∀ φ : Langlands.GeneralLinear n F → ℂ, r • φ = (r : ℂ) • φ := fun φ => by
        funext g
        simp [Complex.real_smul]
      rw [hc, hc, rightDerivative_smul (contMDiff_rightDerivative hh Z) (r : ℂ) Y])

/-- For `g ∈ K`, conjugating the frame by `g` does not change `∑ R(X_i)²`. -/
theorem sum_rightDerivative_conj {h : Langlands.GeneralLinear n F → ℂ}
    (hh : ContMDiff (matrixModel F n) 𝓘(ℝ, ℂ) ∞ h) {g : Langlands.GeneralLinear n F}
    (hg : g ∈ unitaryCompact F n) :
    ∑ i, rightDerivative (matrixModel F n)
        ((g : Matrix (Fin n) (Fin n) F) * frameDir i *
          ((g⁻¹ : Langlands.GeneralLinear n F) : Matrix (Fin n) (Fin n) F))
        (rightDerivative (matrixModel F n)
          ((g : Matrix (Fin n) (Fin n) F) * frameDir i *
            ((g⁻¹ : Langlands.GeneralLinear n F) : Matrix (Fin n) (Fin n) F)) h) =
      ∑ i, rightDerivative (matrixModel F n) (frameDir i)
        (rightDerivative (matrixModel F n) (frameDir i) h) :=
  sum_bilinear_frame_comp traceForm traceForm_comm frameDir sum_traceForm_frameDir_smul
    (conjMap (g : Matrix (Fin n) (Fin n) F)
      ((g⁻¹ : Langlands.GeneralLinear n F) : Matrix (Fin n) (Fin n) F))
    (conjMap ((g⁻¹ : Langlands.GeneralLinear n F) : Matrix (Fin n) (Fin n) F)
      (g : Matrix (Fin n) (Fin n) F))
    (traceForm_conj hg) conjMap_conjMap (derivativePair hh)

/-- Right translation by `g ∈ K` commutes with `∑ R(X_i)²`. -/
theorem rightTranslation_squareSum {h : Langlands.GeneralLinear n F → ℂ}
    (hh : ContMDiff (matrixModel F n) 𝓘(ℝ, ℂ) ∞ h) {g : Langlands.GeneralLinear n F}
    (hg : g ∈ unitaryCompact F n) :
    Whittaker.rightTranslation ℂ (Langlands.GeneralLinear n F) g
        (∑ i, rightDerivative (matrixModel F n) (frameDir i)
          (rightDerivative (matrixModel F n) (frameDir i) h)) =
      ∑ i, rightDerivative (matrixModel F n) (frameDir i)
        (rightDerivative (matrixModel F n) (frameDir i)
          (Whittaker.rightTranslation ℂ (Langlands.GeneralLinear n F) g h)) := by
  have hsm : ContMDiff (matrixModel F n) 𝓘(ℝ, ℂ) ∞
      (Whittaker.rightTranslation ℂ (Langlands.GeneralLinear n F) g h) :=
    hh.comp contMDiff_mul_right
  rw [map_sum, ← sum_rightDerivative_conj hsm hg]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [rightTranslation_rightDerivative (contMDiff_rightDerivative hh _),
    rightTranslation_rightDerivative hh]

/-! ### The frame Laplacian on a block -/

section Block

variable (π : Block F n)

theorem mem_space (f : π.KFinite) : (f : Langlands.GeneralLinear n F → ℂ) ∈ π.space :=
  (Submodule.mem_inf.mp f.2).1

/-- The real-linear action of `𝔤𝔩_n(F)` on the `K`-finite functions of a block by right
derivatives. -/
def blockDerivative : Matrix (Fin n) (Fin n) F →ₗ[ℝ] Module.End ℂ π.KFinite :=
  (π.gkLie.toLinearMap.restrictScalars ℝ).comp
    (TensorProduct.mk ℝ ℂ (Matrix (Fin n) (Fin n) F) 1)

theorem blockDerivative_apply_coe (Y : Matrix (Fin n) (Fin n) F) (f : π.KFinite) :
    ((blockDerivative π Y f : π.KFinite) : Langlands.GeneralLinear n F → ℂ) =
      rightDerivative (matrixModel F n) Y f :=
  kFiniteLie_one_tmul_apply_coe _ _ _ _ Y f

/-- The frame Laplacian `∑ R(X_i)²` on the `K`-finite functions of a block. -/
def blockLaplacian : Module.End ℂ π.KFinite :=
  ∑ i, blockDerivative π (frameDir i) ^ 2

theorem blockLaplacian_apply_coe (f : π.KFinite) :
    ((blockLaplacian π f : π.KFinite) : Langlands.GeneralLinear n F → ℂ) =
      ∑ i, rightDerivative (matrixModel F n) (frameDir i)
        (rightDerivative (matrixModel F n) (frameDir i) f) := by
  simp only [blockLaplacian, LinearMap.sum_apply, Submodule.coe_sum, pow_two,
    Module.End.mul_apply, blockDerivative_apply_coe]

theorem blockLaplacian_comm (k : Matrix.unitaryGroup (Fin n) F) :
    blockLaplacian π * π.gkRep k = π.gkRep k * blockLaplacian π := by
  refine LinearMap.ext fun f => Subtype.ext ?_
  have hk : (Unitary.toUnits k : Langlands.GeneralLinear n F) ∈ unitaryCompact F n := k.2
  rw [Module.End.mul_apply, Module.End.mul_apply, blockLaplacian_apply_coe, Block.gkRep,
    kFiniteRep_apply_coe, kFiniteRep_apply_coe, blockLaplacian_apply_coe]
  exact (rightTranslation_squareSum (π.smooth f (mem_space π f)) hk).symm

/-- In an admissible block every `K`-finite function is killed by a monic polynomial in the
frame Laplacian. -/
theorem exists_monic_blockLaplacian (hπ : π.IsIrreducibleAdmissible) (f : π.KFinite) :
    ∃ p : Polynomial ℂ, p.Monic ∧ Polynomial.aeval (blockLaplacian π) p f = 0 := by
  obtain ⟨U, hU, hfU, hTU⟩ := exists_finiteDimensional_stable_of_admissible π.gkRep hπ.2
    (fun v => kFiniteRep_isFiniteVector _ _ v) (fun v ℓ => kFiniteRep_continuous π.space π.smooth _ v ℓ)
    (blockLaplacian π) (blockLaplacian_comm π) f
  have := hU
  exact Langlands.Automorphic.UniformGrowthReduction.exists_monic_aeval_eq_zero _ U hTU f hfU

theorem coe_prod_map_blockDerivative (Xs : List (Matrix (Fin n) (Fin n) F)) (f : π.KFinite) :
    (((Xs.map (blockDerivative π)).prod f : π.KFinite) : Langlands.GeneralLinear n F → ℂ) =
      iteratedRightDerivative F Xs f := by
  induction Xs with
  | nil => rfl
  | cons Y Ys ih =>
    rw [List.map_cons, List.prod_cons, Module.End.mul_apply, blockDerivative_apply_coe, ih]
    rfl

/-- Every iterated right derivative grows at most like the `N`th power of the height. -/
def HasWordGrowth (N : ℕ) (f : Langlands.GeneralLinear n F → ℂ) : Prop :=
  ∀ Xs : List (Matrix (Fin n) (Fin n) F), ∃ C : ℝ, 0 ≤ C ∧ ∀ g : Langlands.GeneralLinear n F,
    ‖iteratedRightDerivative F Xs f g‖ ≤ C * unitHeight g ^ N

theorem unitHeight_nonneg (g : Langlands.GeneralLinear n F) : 0 ≤ unitHeight g :=
  zero_le_one.trans (one_le_unitHeight g)

/-- Each `K`-finite function of an irreducible admissible block has all its iterated
derivatives bounded by the power of the height that bounds the function itself. -/
theorem exists_hasWordGrowth (hπ : π.IsIrreducibleAdmissible) (f : π.KFinite) :
    ∃ k : ℕ, HasWordGrowth k (f : Langlands.GeneralLinear n F → ℂ) := by
  obtain ⟨p, hp, hpf⟩ := exists_monic_blockLaplacian π hπ f
  obtain ⟨C₀, k, hC₀⟩ := π.moderateGrowth f (mem_space π f)
  refine ⟨k, fun Xs => ?_⟩
  obtain ⟨K, C, hK, hC, hbound⟩ :=
    Langlands.Geometry.Manifold.SquareSumWordBound.exists_local_wordBound
      (E := Matrix (Fin n) (Fin n) F) (G := Langlands.GeneralLinear n F)
      frameDir (blockDerivative π) π.KFinite.subtype
      (fun Y v x => congrFun (blockDerivative_apply_coe π Y v).symm x)
      span_frameDir (fun v => π.smooth v (mem_space π v)) p hp Xs
  obtain ⟨S, hS⟩ := hK.exists_bound_of_continuousOn
    (continuous_unitHeight (A := Matrix (Fin n) (Fin n) F)).continuousOn
  refine ⟨C * (|C₀| * |S| ^ k), by positivity, fun x => ?_⟩
  have hM : ∀ g ∈ K, ‖(f : Langlands.GeneralLinear n F → ℂ) (x * g)‖ ≤
      |C₀| * |S| ^ k * unitHeight x ^ k := by
    intro g hg
    have hgS : unitHeight g ≤ |S| :=
      (Real.le_norm_self _).trans ((hS g hg).trans (le_abs_self S))
    calc ‖(f : Langlands.GeneralLinear n F → ℂ) (x * g)‖ ≤ C₀ * unitHeight (x * g) ^ k :=
          hC₀ (x * g)
      _ ≤ |C₀| * unitHeight (x * g) ^ k :=
          mul_le_mul_of_nonneg_right (le_abs_self _) (pow_nonneg (unitHeight_nonneg _) _)
      _ ≤ |C₀| * (unitHeight x * |S|) ^ k := by
          refine mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (unitHeight_nonneg _) ?_ k) (abs_nonneg _)
          exact (unitHeight_mul_le x g).trans
            (mul_le_mul_of_nonneg_left hgS (unitHeight_nonneg x))
      _ = |C₀| * |S| ^ k * unitHeight x ^ k := by ring
  have h := hbound f hpf x _ hM
  calc ‖iteratedRightDerivative F Xs (f : Langlands.GeneralLinear n F → ℂ) x‖
      ≤ C * (|C₀| * |S| ^ k * unitHeight x ^ k) := by
        rw [← coe_prod_map_blockDerivative]
        exact h
    _ = C * (|C₀| * |S| ^ k) * unitHeight x ^ k := by ring

/-- The `K`-finite functions of a block with word growth of order `N`. -/
def wordGrowthSubmodule (N : ℕ) : Submodule ℂ π.KFinite where
  carrier := {f | HasWordGrowth N (f : Langlands.GeneralLinear n F → ℂ)}
  zero_mem' := by
    intro Xs
    refine ⟨0, le_refl _, fun g => ?_⟩
    have h0 := iteratedRightDerivative_smul
      (contMDiff_const (c := (0 : ℂ)) (I := matrixModel F n)) 0 Xs
    have h : iteratedRightDerivative F Xs (0 : Langlands.GeneralLinear n F → ℂ) = 0 := by
      simpa using h0
    simp [h]
  add_mem' {f₁ f₂} hf₁ hf₂ := by
    intro Xs
    obtain ⟨C₁, hC₁, h₁⟩ := hf₁ Xs
    obtain ⟨C₂, hC₂, h₂⟩ := hf₂ Xs
    refine ⟨C₁ + C₂, add_nonneg hC₁ hC₂, fun g => ?_⟩
    rw [Submodule.coe_add, iteratedRightDerivative_add (π.smooth _ (mem_space π f₁))
      (π.smooth _ (mem_space π f₂)) Xs, Pi.add_apply, add_mul]
    exact (norm_add_le _ _).trans (add_le_add (h₁ g) (h₂ g))
  smul_mem' c f hf := by
    intro Xs
    obtain ⟨C, hC, h⟩ := hf Xs
    refine ⟨‖c‖ * C, mul_nonneg (norm_nonneg _) hC, fun g => ?_⟩
    rw [Submodule.coe_smul, iteratedRightDerivative_smul (π.smooth _ (mem_space π f)) c Xs,
      Pi.smul_apply, norm_smul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (h g) (norm_nonneg _)

theorem wordGrowthSubmodule_rep (N : ℕ) (k : Matrix.unitaryGroup (Fin n) F) :
    ∀ w ∈ wordGrowthSubmodule π N, π.gkRep k w ∈ wordGrowthSubmodule π N := by
  intro w hw Xs
  let g : Langlands.GeneralLinear n F := Unitary.toUnits k
  obtain ⟨C, hC, h⟩ := hw (Xs.map fun X =>
    ((g⁻¹ : Langlands.GeneralLinear n F) : Matrix (Fin n) (Fin n) F) * X *
      (g : Matrix (Fin n) (Fin n) F))
  refine ⟨C * unitHeight g ^ N, mul_nonneg hC (pow_nonneg (unitHeight_nonneg _) _), fun x => ?_⟩
  change ‖iteratedRightDerivative F Xs
    (Whittaker.rightTranslation ℂ (Langlands.GeneralLinear n F) g w) x‖ ≤ _
  rw [iteratedRightDerivative_rightTranslation (π.smooth _ (mem_space π w)) g Xs]
  calc _ ≤ C * unitHeight (x * g) ^ N := h (x * g)
    _ ≤ C * (unitHeight x * unitHeight g) ^ N :=
        mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (unitHeight_nonneg _) (unitHeight_mul_le x g) N) hC
    _ = C * unitHeight g ^ N * unitHeight x ^ N := by ring

theorem wordGrowthSubmodule_lie (N : ℕ) (X : ℂ ⊗[ℝ] Matrix (Fin n) (Fin n) F) :
    ∀ w ∈ wordGrowthSubmodule π N, π.gkLie X w ∈ wordGrowthSubmodule π N := by
  refine TensorProduct.inductionOn (motive := fun X =>
      ∀ w ∈ wordGrowthSubmodule π N, π.gkLie X w ∈ wordGrowthSubmodule π N) X ?_ ?_
  · intro z Y w hw
    have hz : z ⊗ₜ[ℝ] Y = z • ((1 : ℂ) ⊗ₜ[ℝ] Y) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [hz, map_smul, LinearMap.smul_apply]
    refine Submodule.smul_mem _ z ?_
    intro Xs
    obtain ⟨C, hC, h⟩ := hw (Xs ++ [Y])
    refine ⟨C, hC, fun g => ?_⟩
    have hY := blockDerivative_apply_coe π Y w
    change ‖iteratedRightDerivative F Xs
      ((blockDerivative π Y w : π.KFinite) : Langlands.GeneralLinear n F → ℂ) g‖ ≤ _
    rw [hY]
    have h' := h g
    rwa [iteratedRightDerivative_append] at h'
  · intro X₁ X₂ h₁ h₂ w hw
    rw [map_add, LinearMap.add_apply]
    exact Submodule.add_mem _ (h₁ w hw) (h₂ w hw)

/-- **Uniform moderate growth.** For an irreducible admissible block `π` there is one exponent
`N` such that every iterated right derivative of every `K`-finite function of `π` is bounded by
a constant times the `N`th power of the height. -/
theorem exists_uniform_hasWordGrowth (hπ : π.IsIrreducibleAdmissible) :
    ∃ N : ℕ, ∀ f ∈ π.KFinite, HasWordGrowth N f := by
  obtain ⟨hnt, hirr⟩ := hπ.1
  have := hnt
  obtain ⟨f₀, hf₀⟩ := exists_ne (0 : π.KFinite)
  obtain ⟨N, hN⟩ := exists_hasWordGrowth π hπ f₀
  refine ⟨N, fun f hf => ?_⟩
  rcases hirr (wordGrowthSubmodule π N) (wordGrowthSubmodule_rep π N)
      (fun X => wordGrowthSubmodule_lie π N X) with h | h
  · exact absurd ((Submodule.eq_bot_iff _).mp h f₀ hN) hf₀
  · have hmem : (⟨f, hf⟩ : π.KFinite) ∈ wordGrowthSubmodule π N := h ▸ Submodule.mem_top
    exact hmem

end Block

end Langlands.NormalizedIntertwining.Archimedean.BlockUniformGrowth
