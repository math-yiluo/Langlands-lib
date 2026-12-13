import Langlands.Algebra.CentralSimple.FiniteGaloisSplitting
import Langlands.Shimura.Coefficients.SplitChartBaseChange
import Langlands.Shimura.Unitary.CMEmbeddingIndices
import Langlands.Shimura.Unitary.ComplexMatrixCoefficients
import Mathlib.Algebra.Algebra.Hom.Rat
import Mathlib.LinearAlgebra.Matrix.Reindex

/-!
# A number-field splitting chart for the CM algebra with involution

A common number field inside `ℂ` contains the images of one finite Galois splitting field
under lifts of the embeddings of a CM section. The matrix chart on the other member of each
pair is obtained using the involution and reversed transpose.
-/

noncomputable section

open NumberField Algebra
open scoped TensorProduct Matrix

set_option autoImplicit false

namespace Langlands.Shimura

private abbrev Mat (n : ℕ) (S : Type) := Matrix (Fin n) (Fin n) S

section Coordinates

variable {F A B S : Type} [Field F] [Ring A] [Algebra F A] [Algebra ℚ A]
  [Field B] [Algebra F B] [Field S] [CharZero S] {n : ℕ}

private def splitCoordinate (χ : B ⊗[F] A ≃ₐ[B] Mat n B) (f : B →+* S) :
    S ⊗[ℚ] A →ₐ[S] Mat n S :=
  AlgHom.liftEquiv ℚ S A (Mat n S)
    (f.mapMatrix.comp (χ.toRingHom.comp
      (Algebra.TensorProduct.includeRight : A →ₐ[F] B ⊗[F] A).toRingHom)).toRatAlgHom

private theorem splitCoordinate_tmul (χ : B ⊗[F] A ≃ₐ[B] Mat n B) (f : B →+* S)
    (s : S) (a : A) :
    splitCoordinate χ f (s ⊗ₜ[ℚ] a) = s • (χ (1 ⊗ₜ[F] a)).map f := rfl

private theorem splitCoordinate_center (χ : B ⊗[F] A ≃ₐ[B] Mat n B) (f : B →+* S) (a : F) :
    splitCoordinate χ f (1 ⊗ₜ[ℚ] algebraMap F A a) =
      algebraMap S (Mat n S) (f (algebraMap F B a)) := by
  have h := (Algebra.TensorProduct.includeRight : A →ₐ[F] B ⊗[F] A).commutes a
  change (1 : B) ⊗ₜ[F] algebraMap F A a = algebraMap F (B ⊗[F] A) a at h
  rw [splitCoordinate_tmul, one_smul, h, IsScalarTower.algebraMap_apply F B, χ.commutes]
  change (f.mapMatrix : Mat n B →+* Mat n S) (Matrix.scalar (Fin n) (algebraMap F B a)) =
    Matrix.scalar (Fin n) (f (algebraMap F B a))
  ext i j
  by_cases hij : i = j <;> simp [hij]

private theorem splitCoordinate_surjective (χ : B ⊗[F] A ≃ₐ[B] Mat n B) (f : B →+* S) :
    Function.Surjective (splitCoordinate χ f) := by
  let R := LinearMap.range (splitCoordinate χ f).toLinearMap
  have hmem : ∀ x : B ⊗[F] A, (χ x).map f ∈ R := by
    intro x
    induction x using TensorProduct.inductionOn with
    | tmul b a =>
      refine ⟨f b ⊗ₜ[ℚ] a, ?_⟩
      have h : b ⊗ₜ[F] a = b • ((1 : B) ⊗ₜ[F] a) := by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      change splitCoordinate χ f (f b ⊗ₜ[ℚ] a) = _
      rw [splitCoordinate_tmul, h, map_smul, Matrix.map_smul' f _ _ (map_mul f)]
    | add x y hx hy =>
      rw [map_add, ← RingHom.mapMatrix_apply, map_add]
      exact add_mem hx hy
  intro M
  have hM : M ∈ R := by
    rw [M.matrix_eq_sum_single]
    refine Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ => ?_
    have h := hmem (χ.symm (Matrix.single i j 1))
    rw [χ.apply_symm_apply] at h
    have hsingle : (Matrix.single i j (1 : B)).map f = Matrix.single i j (1 : S) := by
      ext k l
      simp only [Matrix.map_apply, Matrix.single_apply]
      split_ifs <;> simp
    rw [hsingle] at h
    simpa only [Matrix.smul_single, smul_eq_mul, mul_one] using Submodule.smul_mem R (M i j) h
  exact hM

end Coordinates

section Pairing

variable {A S : Type} [Ring A] [Field S] [Algebra S A] {n : ℕ}

private def pairedCoordinate (σ : AlgebraInvolution S A) (f : A →ₐ[S] Mat n S) :
    A →ₐ[S] Mat n S where
  toFun x := Matrix.reindexAlgEquiv S S Fin.revPerm (f (σ x)).transpose
  map_one' := by rw [σ.apply_one, map_one, Matrix.transpose_one, map_one]
  map_zero' := by rw [σ.apply_zero, map_zero, Matrix.transpose_zero, map_zero]
  map_add' x y := by rw [σ.apply_add, map_add, Matrix.transpose_add, map_add]
  map_mul' x y := by rw [σ.apply_mul, map_mul, Matrix.transpose_mul, map_mul]
  commutes' s := by
    rw [σ.apply_algebraMap, f.commutes]
    change Matrix.reindexAlgEquiv S S Fin.revPerm (Matrix.diagonal (fun _ : Fin n => s)).transpose =
      algebraMap S (Mat n S) s
    rw [Matrix.diagonal_transpose]
    exact (Matrix.reindexAlgEquiv S S Fin.revPerm).commutes s

private theorem pairedCoordinate_apply (σ : AlgebraInvolution S A) (f : A →ₐ[S] Mat n S)
    (x : A) (i j : Fin n) : pairedCoordinate σ f x i j = f (σ x) j.rev i.rev := rfl

private theorem pairedCoordinate_surjective (σ : AlgebraInvolution S A) (f : A →ₐ[S] Mat n S)
    (hf : Function.Surjective f) : Function.Surjective (pairedCoordinate σ f) := by
  intro Y
  obtain ⟨x, hx⟩ := hf ((Matrix.reindexAlgEquiv S S Fin.revPerm).symm Y).transpose
  exact ⟨σ x, by
    change (Matrix.reindexAlgEquiv S S Fin.revPerm) (f (σ (σ x))).transpose = Y
    rw [σ.apply_apply, hx, Matrix.transpose_transpose, AlgEquiv.apply_symm_apply]⟩

private theorem surjective_pi_of_separates {J : Type} [Fintype J] (f : J → A →ₐ[S] Mat n S)
    (hf : ∀ j, Function.Surjective (f j))
    (hsep : ∀ j k, j ≠ k → ∃ z, f j z = 1 ∧ f k z = 0) :
    Function.Surjective (AlgHom.pi f) := by
  classical
  have exists_projection (j : J) (s : Finset J) (hj : j ∉ s) :
      ∃ z, f j z = 1 ∧ ∀ k ∈ s, f k z = 0 := by
    induction s using Finset.induction_on with
    | empty => exact ⟨1, map_one _, by simp⟩
    | insert k s _ ih =>
      have hj' : j ≠ k ∧ j ∉ s := by simpa using hj
      obtain ⟨z, hzj, hzk⟩ := hsep j k hj'.1
      obtain ⟨w, hwj, hw⟩ := ih hj'.2
      refine ⟨z * w, by simp [hzj, hwj], ?_⟩
      intro l hl
      rcases Finset.mem_insert.mp hl with rfl | hl
      · simp [hzk]
      · simp [hw l hl]
  have supports (j : J) : ∃ z, f j z = 1 ∧ ∀ k ≠ j, f k z = 0 := by
    obtain ⟨z, hz, hz'⟩ := exists_projection j (Finset.univ.erase j) (by simp)
    exact ⟨z, hz, fun k hk => hz' k (by simp [hk])⟩
  choose P hP hP' using supports
  intro Y
  choose X hX using fun j => hf j (Y j)
  refine ⟨∑ j, P j * X j, ?_⟩
  funext k
  change f k (∑ j, P j * X j) = Y k
  rw [map_sum, Finset.sum_eq_single k]
  · rw [map_mul, hP, hX, one_mul]
  · intro j _ hj
    rw [map_mul, hP' j k hj.symm, zero_mul]
  · simp

end Pairing

section CM

variable {E F A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  (Φ : (E →+* ℝ) → (F →+* ℂ))

private abbrev CMIndex (E : Type) [Field E] := (E →+* ℝ) × Bool

private def liftEmbedding {B : Type} [Field B] [Algebra F B] [FiniteDimensional F B]
    [CharZero B] (φ : F →+* ℂ) : B →ₐ[ℚ] ℂ :=
  letI : Algebra F ℂ := φ.toAlgebra
  (IsAlgClosed.lift : B →ₐ[F] ℂ).toRingHom.toRatAlgHom

omit [IsTotallyComplex F] in
private theorem liftEmbedding_apply {B : Type} [Field B] [Algebra F B] [FiniteDimensional F B]
    [CharZero B] (φ : F →+* ℂ) (z : F) :
    liftEmbedding φ (algebraMap F B z) = φ z := by
  let _ : Algebra F ℂ := φ.toAlgebra
  exact (IsAlgClosed.lift : B →ₐ[F] ℂ).commutes z

/-- A number field inside `ℂ` admits paired matrix charts whose central characters are the
embeddings indexed by the CM section and its conjugate. -/
def CMNumberFieldSplitChartStatement : Prop :=
  have := ‹IsScalarTower ℚ F A›;
  ∃ (K₀ : IntermediateField ℚ ℂ) (_ : NumberField K₀)
    (χ : AlgebraInvolution.SplitChart D.rationalInvolution K₀ ((E →+* ℝ) × Bool) n),
    (∀ p, χ.conj p = (p.1, !p.2)) ∧
      ∀ p z, (χ.equiv (1 ⊗ₜ[ℚ] algebraMap F A z) p).map (algebraMap K₀ ℂ) =
        Matrix.scalar (Fin n) (cmFactorEmbedding Φ p z)

variable [Module.Finite ℚ A]

omit [IsScalarTower E F A] in
theorem cmNumberFieldSplitChart (hΦ : IsCMSection E F Φ) :
    CMNumberFieldSplitChartStatement D Φ := by
  classical
  let _ := D.central
  let _ := D.simple
  let _ := D.finite
  obtain ⟨d, _, hd, B, _, _, hfin, _, ⟨χ⟩⟩ := CentralSimple.exists_finiteGalois_splitting F A
  have hdn : d = n := by
    have h : d * d = n * n := hd.symm.trans (by simpa only [pow_two] using D.dimension)
    nlinarith
  subst d
  let _ : CharZero B := charZero_of_injective_algebraMap (algebraMap F B).injective
  let _ : FiniteDimensional ℚ B := FiniteDimensional.trans ℚ F B
  let e (τ : E →+* ℝ) : B →ₐ[ℚ] ℂ := liftEmbedding (Φ τ)
  let S : IntermediateField ℚ ℂ := ⨆ τ, (e τ).fieldRange
  let _ (τ : E →+* ℝ) : FiniteDimensional ℚ (e τ).fieldRange :=
    (e τ).equivFieldRange.toLinearEquiv.finiteDimensional
  let _ : FiniteDimensional ℚ S := IntermediateField.finiteDimensional_iSup_of_finite
  let g (τ : E →+* ℝ) : B →ₐ[ℚ] S :=
    (IntermediateField.inclusion (le_iSup (fun τ => (e τ).fieldRange) τ)).comp
      (e τ).equivFieldRange.toAlgHom
  let f (τ : E →+* ℝ) : S ⊗[ℚ] A →ₐ[S] Mat n S := splitCoordinate χ (g τ).toRingHom
  let σ := D.rationalInvolution.baseChange S
  let γ (p : CMIndex E) : S ⊗[ℚ] A →ₐ[S] Mat n S :=
    if p.2 then f p.1 else pairedCoordinate σ (f p.1)
  let ω (p : CMIndex E) (z : F) : S :=
    g p.1 (algebraMap F B (if p.2 then z else cmConjugation E F z))
  have hω (p : CMIndex E) (z : F) :
      algebraMap S ℂ (ω p z) = cmFactorEmbedding Φ p z := by
    change e p.1 (algebraMap F B _) = _
    rcases p with ⟨τ, b⟩
    cases b
    · change e τ (algebraMap F B (cmConjugation E F z)) = star (Φ τ z)
      exact (liftEmbedding_apply (Φ τ) _).trans (embedding_cmConjugation E F (Φ τ) z)
    · simp [cmFactorEmbedding, e, liftEmbedding_apply]
  have hcenter (p : CMIndex E) (z : F) :
      γ p (1 ⊗ₜ[ℚ] algebraMap F A z) = algebraMap S (Mat n S) (ω p z) := by
    rcases p with ⟨τ, b⟩
    cases b
    · simp only [γ, Bool.false_eq_true, ite_false, ω]
      apply Matrix.ext
      intro i j
      rw [pairedCoordinate_apply, AlgebraInvolution.baseChange_tmul,
        D.toSecondKindInvolution.rationalInvolution_center]
      change splitCoordinate χ (g τ).toRingHom _ j.rev i.rev = _
      rw [splitCoordinate_center]
      change (Matrix.diagonal fun _ : Fin n => g τ (algebraMap F B (cmConjugation E F z)))
        j.rev i.rev = (Matrix.diagonal fun _ : Fin n => g τ (algebraMap F B (cmConjugation E F z))) i j
      simp [Matrix.diagonal_apply, Fin.rev_inj, eq_comm]
    · exact splitCoordinate_center χ (g τ).toRingHom z
  have hsurj (p : CMIndex E) : Function.Surjective (γ p) := by
    rcases p with ⟨τ, b⟩
    cases b
    · exact pairedCoordinate_surjective σ _ (splitCoordinate_surjective χ (g τ).toRingHom)
    · exact splitCoordinate_surjective χ (g τ).toRingHom
  have hsep (p q : CMIndex E) (hpq : p ≠ q) :
      ∃ x, γ p x = 1 ∧ γ q x = 0 := by
    have hφ : cmFactorEmbedding Φ p ≠ cmFactorEmbedding Φ q :=
      (cmFactorEmbeddingEquiv Φ hΦ).injective.ne hpq
    obtain ⟨z, hz⟩ : ∃ z : F, cmFactorEmbedding Φ p z ≠ cmFactorEmbedding Φ q z := by
      by_contra! h
      exact hφ (RingHom.ext h)
    have hdiff : ω p z - ω q z ≠ 0 := sub_ne_zero.mpr fun h => hz (by rw [← hω, ← hω, h])
    refine ⟨(ω p z - ω q z)⁻¹ • (1 ⊗ₜ[ℚ] algebraMap F A z -
      algebraMap S (S ⊗[ℚ] A) (ω q z)), ?_, ?_⟩
    · rw [map_smul, map_sub, hcenter, (γ p).commutes, ← map_sub,
        Algebra.algebraMap_eq_smul_one, smul_smul, inv_mul_cancel₀ hdiff, one_smul]
    · rw [map_smul, map_sub, hcenter, (γ q).commutes, sub_self, smul_zero]
  have hπ := surjective_pi_of_separates γ hsurj hsep
  have hdim : Module.finrank S (S ⊗[ℚ] A) = Module.finrank S (CMIndex E → Mat n S) := by
    rw [Module.finrank_baseChange, ← Module.finrank_mul_finrank ℚ F A, D.dimension,
      Module.finrank_pi_fintype]
    simp only [Module.finrank_matrix, Fintype.card_fin, Module.finrank_self, mul_one, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, pow_two]
    rw [Fintype.card_congr (cmFactorEmbeddingEquiv Φ hΦ), Embeddings.card]
    rfl
  let χS : AlgebraInvolution.SplitChart D.rationalInvolution S (CMIndex E) n :=
    { equiv := AlgEquiv.ofBijective (AlgHom.pi γ)
        ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
          (f := (AlgHom.pi γ).toLinearMap) hdim).mpr hπ, hπ⟩
      conj := fun p => (p.1, !p.2)
      involution_eq := by
        intro x p i j
        change γ p (σ x) i j = γ (p.1, !p.2) x j.rev i.rev
        rcases p with ⟨τ, b⟩
        cases b
        · change pairedCoordinate σ (f τ) (σ x) i j = f τ x j.rev i.rev
          rw [pairedCoordinate_apply, σ.apply_apply]
        · change f τ (σ x) i j = pairedCoordinate σ (f τ) x j.rev i.rev
          rw [pairedCoordinate_apply, Fin.rev_rev, Fin.rev_rev] }
  refine ⟨S, ⟨⟩, χS, fun _ => rfl, fun p z => ?_⟩
  change (γ p (1 ⊗ₜ[ℚ] algebraMap F A z)).map (algebraMap S ℂ) = _
  rw [hcenter]
  change (algebraMap S ℂ).mapMatrix (Matrix.scalar (Fin n) (ω p z)) = _
  rw [← hω]
  ext i j
  by_cases hij : i = j <;> simp [hij]

omit [IsScalarTower E F A] [IsScalarTower ℚ F A] [Module.Finite ℚ A] in
/-- In the first complex coordinate of a Harris chart, the coordinate with the same central
character in the CM-indexed chart is determined up to a change of basis. -/
theorem exists_cmChart_conjugation (hΦ : IsCMSection E F Φ)
    (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)
    {I : Type} [Fintype I] (b : Module.Basis I E A)
    (χ : ℂ ⊗[ℚ] A ≃ₐ[ℂ] (((E →+* ℝ) × Bool) → Mat n ℂ))
    (hcenter : ∀ p z, χ (1 ⊗ₜ[ℚ] algebraMap F A z) p =
      Matrix.scalar (Fin n) (cmFactorEmbedding Φ p z))
    (τ : E →+* ℝ) :
    ∃ P : (Mat n ℂ)ˣ, ∀ x, (C.scalarMatrixEquiv b ℂ x τ).1 =
      (P : Mat n ℂ) * χ x (τ, true) * (↑P⁻¹ : Mat n ℂ) := by
  have hn : 0 < n := Nat.zero_lt_of_lt D.rank_gt_one
  let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let Γ := (AlgHom.fst ℂ (Mat n ℂ) (Mat n ℂ)).comp
    (Pi.evalAlgHom ℂ (fun _ : E →+* ℝ => Mat n ℂ × Mat n ℂ) τ)
  let f := (Γ.comp (C.scalarMatrixEquiv b ℂ).toAlgHom).comp χ.symm.toAlgHom
  have hf : Function.Surjective f := by
    intro Y
    refine ⟨χ ((C.scalarMatrixEquiv b ℂ).symm (fun _ => (Y, 0))), ?_⟩
    change (C.scalarMatrixEquiv b ℂ (χ.symm (χ _)) τ).1 = Y
    rw [AlgEquiv.symm_apply_apply, AlgEquiv.apply_symm_apply]
  obtain ⟨p, P, hP⟩ := exists_factor_conjugation hn f hf
  have hcompare (x : ℂ ⊗[ℚ] A) : (C.scalarMatrixEquiv b ℂ x τ).1 =
      (P : Mat n ℂ) * χ x p * (↑P⁻¹ : Mat n ℂ) := by
    have h := hP (χ x)
    change (C.scalarMatrixEquiv b ℂ (χ.symm (χ x)) τ).1 = _ at h
    rwa [AlgEquiv.symm_apply_apply] at h
  have hp : p = (τ, true) := by
    apply (cmFactorEmbeddingEquiv Φ hΦ).injective
    apply RingHom.ext
    intro z
    change cmFactorEmbedding Φ p z = Φ τ z
    apply (Matrix.scalar_inj (n := Fin n)).mp
    have h := hcompare (1 ⊗ₜ[ℚ] algebraMap F A z)
    rw [C.scalarMatrixEquiv_tmul, C.evaluation_center, hcenter] at h
    have hcomm := Matrix.scalar_commute (cmFactorEmbedding Φ p z)
      (fun a => Commute.all _ a) (P : Mat n ℂ)
    rw [← hcomm.eq, mul_assoc, Units.mul_inv, mul_one] at h
    simpa using h.symm
  subst p
  exact ⟨P, hcompare⟩

end CM

end Langlands.Shimura
