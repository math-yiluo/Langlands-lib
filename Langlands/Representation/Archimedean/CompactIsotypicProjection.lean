import Langlands.Representation.Unitary.IsotypicPolynomialIdentity
import Langlands.Representation.Archimedean.CompactCyclicAveraging
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

/-!
# The isotypic projection of a compact group as an average

Let `K` be a compact group with a left-invariant Borel probability measure `ν` and let
`τ : K →* Matrix (Fin d) (Fin d) ℂ` be a continuous irreducible unitary matrix representation.

* `exists_eq_smul_one_of_commute` is Schur's lemma: a matrix commuting with every `τ k` is
  scalar.
* `integral_isotypicWeight_mul_apply` is the orthogonality relation
  `∫ d · conj (tr τ(k)) · τ(k)_{ab} dν(k) = δ_{ab}`.
* `compactAverage_isotypicWeight` identifies, for a unitary representation `π` of a group `G`
  containing `K` as a compact subgroup, the operator `x ↦ ∫ d · conj (tr τ(k)) • π(k) x dν(k)`
  with the orthogonal projection onto the closed `τ`-isotypic subspace
  `Langlands.Analysis.isotypicSubspace π K d τ`, provided `ν` is also inversion invariant.

This is the description of isotypic projections of compact groups by characters in the
Peter–Weyl theorem: Knapp, *Representation theory of semisimple groups*, 1986, Theorem 1.12(e),
printed p. 17, whose proof (printed p. 20) uses Schur orthogonality.
-/

noncomputable section

open MeasureTheory Matrix
open scoped InnerProductSpace

set_option autoImplicit false

namespace Langlands.Archimedean

section Schur

variable {K : Type*} [Group K] {d : ℕ} (τ : K →* Matrix (Fin d) (Fin d) ℂ)

/-- **Schur's lemma for matrix representations.** A matrix commuting with every value of an
irreducible complex matrix representation is a scalar matrix. -/
theorem exists_eq_smul_one_of_commute
    (hτi : ∀ W : Submodule ℂ (Fin d → ℂ), (∀ k, ∀ x ∈ W, τ k *ᵥ x ∈ W) → W = ⊥ ∨ W = ⊤)
    (M : Matrix (Fin d) (Fin d) ℂ) (hM : ∀ k, τ k * M = M * τ k) :
    ∃ c : ℂ, M = c • (1 : Matrix (Fin d) (Fin d) ℂ) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact ⟨0, Subsingleton.elim _ _⟩
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue (Matrix.toLin' M)
  refine ⟨c, ?_⟩
  let W := Module.End.eigenspace (Matrix.toLin' M) c
  have hW : ∀ k, ∀ x ∈ W, τ k *ᵥ x ∈ W := by
    intro k x hx
    rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply] at hx ⊢
    rw [Matrix.mulVec_mulVec, ← hM k, ← Matrix.mulVec_mulVec, hx, Matrix.mulVec_smul]
  rcases hτi W hW with h | h
  · obtain ⟨v, hv⟩ := hc.exists_hasEigenvector
    have hv0 : v ∈ W := hv.1
    rw [h, Submodule.mem_bot] at hv0
    exact absurd hv0 hv.2
  · ext i j
    have hx : (Pi.single j 1 : Fin d → ℂ) ∈ W := h ▸ Submodule.mem_top
    rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply] at hx
    have := congrFun hx i
    rw [Matrix.mulVec_single_one] at this
    simpa [Matrix.one_apply, Pi.single_apply, eq_comm] using this

/-- The values of a unitary matrix representation at inverses are conjugate transposes. -/
theorem map_inv_eq_star (hτu : ∀ k, τ k ∈ unitaryGroup (Fin d) ℂ) (k : K) :
    τ k⁻¹ = star (τ k) := by
  calc
    τ k⁻¹ = τ k⁻¹ * (τ k * star (τ k)) := by rw [mem_unitaryGroup_iff.mp (hτu k), mul_one]
    _ = star (τ k) := by rw [← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul]

end Schur

section Orthogonality

variable {K : Type*} [Group K] [TopologicalSpace K] [CompactSpace K]
  [MeasurableSpace K] [BorelSpace K] (ν : Measure K) [IsProbabilityMeasure ν]
  {d : ℕ} (τ : K →* Matrix (Fin d) (Fin d) ℂ)

omit [Group K] in
private theorem integrable_of_continuous {f : K → ℂ} (hf : Continuous f) : Integrable f ν :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- Entrywise integral of a matrix-valued function. -/
private def matrixIntegral (F : K → Matrix (Fin d) (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ :=
  Matrix.of fun a b => ∫ k, F k a b ∂ν

omit [Group K] in
private theorem mul_matrixIntegral (X : Matrix (Fin d) (Fin d) ℂ)
    {F : K → Matrix (Fin d) (Fin d) ℂ} (hF : Continuous F) :
    X * matrixIntegral ν F = matrixIntegral ν fun k => X * F k := by
  ext a b
  simp only [matrixIntegral, Matrix.mul_apply, Matrix.of_apply]
  rw [integral_finsetSum _ fun c _ => integrable_of_continuous ν (f := fun k => X a c * F k c b)
    (continuous_const.mul (hF.matrix_elem c b))]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [integral_const_mul]

omit [Group K] in
private theorem matrixIntegral_mul (X : Matrix (Fin d) (Fin d) ℂ)
    {F : K → Matrix (Fin d) (Fin d) ℂ} (hF : Continuous F) :
    matrixIntegral ν F * X = matrixIntegral ν fun k => F k * X := by
  ext a b
  simp only [matrixIntegral, Matrix.mul_apply, Matrix.of_apply]
  rw [integral_finsetSum _ fun c _ => integrable_of_continuous ν (f := fun k => F k a c * X c b)
    ((hF.matrix_elem a c).mul continuous_const)]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [integral_mul_const]

/-- The average `∫ τ(k) A τ(k)⋆ dν(k)` of a matrix over the conjugation action. -/
private def averagedConj (A : Matrix (Fin d) (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ :=
  matrixIntegral ν fun k => τ k * A * star (τ k)

variable [IsTopologicalGroup K] [ν.IsMulLeftInvariant]

private theorem averagedConj_commute (hτc : Continuous τ)
    (hτu : ∀ k, τ k ∈ unitaryGroup (Fin d) ℂ) (A : Matrix (Fin d) (Fin d) ℂ) (h : K) :
    τ h * averagedConj ν τ A = averagedConj ν τ A * τ h := by
  have hF : Continuous fun k => τ k * A * star (τ k) :=
    (hτc.matrix_mul continuous_const).matrix_mul (continuous_star.comp hτc)
  rw [averagedConj, mul_matrixIntegral ν _ hF, matrixIntegral_mul ν _ hF]
  ext a b
  simp only [matrixIntegral, Matrix.of_apply]
  let f : K → ℂ := fun k => (τ k * A * star (τ (h⁻¹ * k))) a b
  have hl : (fun k => (τ h * (τ k * A * star (τ k))) a b) = fun k => f (h * k) := by
    funext k
    simp only [f, inv_mul_cancel_left]
    simp only [map_mul, Matrix.mul_assoc]
  have hr : (fun k => (τ k * A * star (τ k) * τ h) a b) = f := by
    funext k
    simp only [f, map_mul, map_inv_eq_star τ hτu, star_mul, star_star, Matrix.mul_assoc]
  rw [hl, hr, integral_mul_left_eq_self f h]

omit [IsTopologicalGroup K] [ν.IsMulLeftInvariant] in
private theorem trace_averagedConj (hτc : Continuous τ)
    (hτu : ∀ k, τ k ∈ unitaryGroup (Fin d) ℂ) (A : Matrix (Fin d) (Fin d) ℂ) :
    trace (averagedConj ν τ A) = trace A := by
  have hF : Continuous fun k => τ k * A * star (τ k) :=
    (hτc.matrix_mul continuous_const).matrix_mul (continuous_star.comp hτc)
  simp only [averagedConj, matrixIntegral, trace, Matrix.diag_apply, Matrix.of_apply]
  rw [← integral_finsetSum _ fun a _ => integrable_of_continuous ν (hF.matrix_elem a a)]
  have h (k : K) : ∑ a, (τ k * A * star (τ k)) a a = ∑ a, A a a := by
    change trace (τ k * A * star (τ k)) = trace A
    rw [Matrix.trace_mul_cycle, mem_unitaryGroup_iff'.mp (hτu k), Matrix.one_mul]
  simp only [h, integral_const, probReal_univ, one_smul]

private theorem averagedConj_eq (hτc : Continuous τ)
    (hτu : ∀ k, τ k ∈ unitaryGroup (Fin d) ℂ)
    (hτi : ∀ W : Submodule ℂ (Fin d → ℂ), (∀ k, ∀ x ∈ W, τ k *ᵥ x ∈ W) → W = ⊥ ∨ W = ⊤)
    (hd : d ≠ 0) (A : Matrix (Fin d) (Fin d) ℂ) :
    averagedConj ν τ A = (trace A / d) • (1 : Matrix (Fin d) (Fin d) ℂ) := by
  obtain ⟨c, hc⟩ := exists_eq_smul_one_of_commute τ hτi (averagedConj ν τ A)
    (averagedConj_commute ν τ hτc hτu A)
  have ht := trace_averagedConj ν τ hτc hτu A
  rw [hc, trace_smul, trace_one, Fintype.card_fin, smul_eq_mul] at ht
  have hd' : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd
  rw [hc, ← ht, mul_div_cancel_right₀ _ hd']

end Orthogonality

section Weight

variable {K : Type*} [Group K] [TopologicalSpace K] {d : ℕ} (τ : K →* Matrix (Fin d) (Fin d) ℂ)

/-- The weight `k ↦ d · conj (tr τ(k))`, the dimension times the conjugate character. -/
def isotypicWeight (hτc : Continuous τ) : C(K, ℂ) :=
  ⟨fun k => (d : ℂ) * star (trace (τ k)),
    continuous_const.mul (continuous_star.comp hτc.matrix_trace)⟩

@[simp]
theorem isotypicWeight_apply (hτc : Continuous τ) (k : K) :
    isotypicWeight τ hτc k = (d : ℂ) * star (trace (τ k)) := rfl

theorem isotypicWeight_inv (hτc : Continuous τ) (hτu : ∀ k, τ k ∈ unitaryGroup (Fin d) ℂ)
    (k : K) : isotypicWeight τ hτc k = star (isotypicWeight τ hτc k⁻¹) := by
  have htr : trace (star (τ k)) = star (trace (τ k)) := by
    rw [Matrix.star_eq_conjTranspose, Matrix.trace_conjTranspose]
  rw [isotypicWeight_apply, isotypicWeight_apply, map_inv_eq_star τ hτu, htr, star_star, star_mul',
    star_natCast]

variable [CompactSpace K] [MeasurableSpace K] [BorelSpace K] [IsTopologicalGroup K]
  (ν : Measure K) [IsProbabilityMeasure ν] [ν.IsMulLeftInvariant]

/-- **Orthogonality of the character with the matrix coefficients.** For a continuous
irreducible unitary representation `τ` of dimension `d`,
`∫ d · conj (tr τ(k)) · τ(k)_{ab} dν(k) = δ_{ab}`. -/
theorem integral_isotypicWeight_mul_apply (hτc : Continuous τ)
    (hτu : ∀ k, τ k ∈ unitaryGroup (Fin d) ℂ)
    (hτi : ∀ W : Submodule ℂ (Fin d → ℂ), (∀ k, ∀ x ∈ W, τ k *ᵥ x ∈ W) → W = ⊥ ∨ W = ⊤)
    (a b : Fin d) :
    ∫ k, isotypicWeight τ hτc k * τ k a b ∂ν = if a = b then 1 else 0 := by
  have hd : d ≠ 0 := by
    rintro rfl
    exact a.elim0
  have hd' : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd
  have hent (i : Fin d) :
      ∫ k, star (τ k i i) * τ k a b ∂ν = (averagedConj ν τ (Matrix.single b i 1)) a i := by
    simp only [averagedConj, matrixIntegral, Matrix.of_apply]
    congr 1
    funext k
    simp [Matrix.mul_apply, Matrix.single_apply, ite_and]
    ring
  have hint (i : Fin d) : Integrable (fun k => star (τ k i i) * τ k a b) ν :=
    integrable_of_continuous ν
      ((continuous_star.comp (hτc.matrix_elem i i)).mul (hτc.matrix_elem a b))
  calc
    ∫ k, isotypicWeight τ hτc k * τ k a b ∂ν =
        ∫ k, (d : ℂ) * ∑ i, star (τ k i i) * τ k a b ∂ν := by
      congr 1
      funext k
      simp only [isotypicWeight_apply, trace, Matrix.diag_apply, star_sum, Finset.sum_mul,
        mul_assoc, Finset.mul_sum]
    _ = (d : ℂ) * ∑ i, (averagedConj ν τ (Matrix.single b i 1)) a i := by
      rw [integral_const_mul, integral_finsetSum _ fun i _ => hint i]
      simp only [hent]
    _ = if a = b then 1 else 0 := by
      simp only [averagedConj_eq ν τ hτc hτu hτi hd, Matrix.smul_apply, Matrix.one_apply,
        smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      by_cases hab : a = b
      · subst hab
        simp [Matrix.trace_single_eq_same, hd']
      · simp [Ne.symm hab, Matrix.trace_single_eq_of_ne, hab]

end Weight

section Projection

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  (π : G →* (E →L[ℂ] E)) (K : Subgroup G) [CompactSpace K] [SecondCountableTopology K]
  [MeasurableSpace K] [BorelSpace K] (ν : Measure K) [IsProbabilityMeasure ν]
  (hπ : Continuous fun p : K × E => π p.1.val p.2)
  {d : ℕ} (τ : K →* Matrix (Fin d) (Fin d) ℂ)

omit [CompleteSpace E] in
include hπ in
private theorem integrable_smul_orbit {f : K → ℂ} (hf : Continuous f) (x : E) :
    Integrable (fun k => f k • π k.val x) ν :=
  (hf.smul (hπ.comp (continuous_id.prodMk continuous_const))).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

omit [IsTopologicalGroup G] in
/-- A compact average applied to the image of an intertwiner. -/
private theorem compactAverage_apply_intertwiner (hτc : Continuous τ) (φ : C(K, ℂ))
    {T : (Fin d → ℂ) →ₗ[ℂ] E} (hT : T ∈ intertwiners π K d τ) (e : Fin d → ℂ) :
    compactAverage ν (A := fun k : K => π k.val) hπ φ (T e) =
      T ((Matrix.of fun a b => ∫ k, φ k * τ k a b ∂ν) *ᵥ e) := by
  let v (a : Fin d) : E := T fun j => if a = j then 1 else 0
  have hTe (y : Fin d → ℂ) : T y = ∑ a, y a • v a := LinearMap.pi_apply_eq_sum_univ T y
  have hent (a : Fin d) : Continuous fun k : K => φ k * (τ k *ᵥ e) a := by
    simp only [Matrix.mulVec, dotProduct]
    exact φ.continuous.mul (continuous_finsetSum _ fun b _ =>
      (hτc.matrix_elem a b).mul continuous_const)
  rw [compactAverage_apply]
  calc
    (∫ k, φ k • π k.val (T e) ∂ν) = ∫ k, ∑ a, (φ k * (τ k *ᵥ e) a) • v a ∂ν := by
      congr 1
      funext k
      rw [← hT k e, hTe, Finset.smul_sum]
      simp only [smul_smul]
    _ = ∑ a, (∫ k, φ k * (τ k *ᵥ e) a ∂ν) • v a := by
      rw [integral_finsetSum _ fun a _ => (integrable_of_continuous ν (hent a)).smul_const _]
      simp only [integral_smul_const]
    _ = T ((Matrix.of fun a b => ∫ k, φ k * τ k a b ∂ν) *ᵥ e) := by
      rw [hTe]
      refine Finset.sum_congr rfl fun a _ => ?_
      congr 1
      simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Finset.mul_sum]
      rw [integral_finsetSum (f := fun b k => φ k * (τ k a b * e b)) _ fun b _ =>
        integrable_of_continuous ν (φ.continuous.mul ((hτc.matrix_elem a b).mul continuous_const))]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [← integral_mul_const]
      congr 1
      funext k
      ring

variable [ν.IsMulLeftInvariant]

/-- The vectors `u j i = ∫ d · conj τ(k)_{ji} • π(k) x dν(k)`. -/
private def coefficientVector (x : E) (j i : Fin d) : E :=
  ∫ k, ((d : ℂ) * star (τ k j i)) • π k.val x ∂ν

include hπ in
private theorem map_coefficientVector (hτc : Continuous τ)
    (hτu : ∀ k, τ k ∈ unitaryGroup (Fin d) ℂ) (x : E) (h : K) (l i : Fin d) :
    π h.val (coefficientVector π K ν τ x l i) =
      ∑ j, τ h j l • coefficientVector π K ν τ x j i := by
  have hc (j i : Fin d) : Continuous fun k : K => (d : ℂ) * star (τ k j i) :=
    continuous_const.mul (continuous_star.comp (hτc.matrix_elem j i))
  rw [coefficientVector, ← (π h.val).integral_comp_comm
    (integrable_smul_orbit π K ν hπ (hc l i) x)]
  let f : K → E := fun k => ((d : ℂ) * star (τ (h⁻¹ * k) l i)) • π k.val x
  have hf : (fun k : K => π h.val (((d : ℂ) * star (τ k l i)) • π k.val x)) =
      fun k => f (h * k) := by
    funext k
    simp only [f]
    rw [inv_mul_cancel_left]
    simp only [map_smul, Subgroup.coe_mul, map_mul, mul_apply_eq_comp]
  rw [hf, integral_mul_left_eq_self f h]
  have hf' : f = fun k => ∑ j, τ h j l • (((d : ℂ) * star (τ k j i)) • π k.val x) := by
    funext k
    simp only [f, map_mul, map_inv_eq_star τ hτu, Matrix.mul_apply, Matrix.star_apply,
      star_sum, star_mul', star_star, Finset.mul_sum, Finset.sum_smul, smul_smul]
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1
    ring
  simp only [hf']
  rw [integral_finsetSum (f := fun j k => τ h j l • (((d : ℂ) * star (τ k j i)) • π k.val x)) _
    fun j _ => (integrable_smul_orbit π K ν hπ (hc j i) x).smul (τ h j l)]
  simp only [integral_smul, coefficientVector]

/-- The image of a compact average with the isotypic weight lies in the sum of the ranges
of the intertwiners. -/
private theorem compactAverage_isotypicWeight_mem (hτc : Continuous τ)
    (hτu : ∀ k, τ k ∈ unitaryGroup (Fin d) ℂ) (x : E) :
    compactAverage ν (A := fun k : K => π k.val) hπ (isotypicWeight τ hτc) x ∈
      ⨆ T ∈ intertwiners π K d τ, LinearMap.range T := by
  let u := coefficientVector π K ν τ x
  let T (i : Fin d) : (Fin d → ℂ) →ₗ[ℂ] E :=
    ∑ j, (LinearMap.proj j : (Fin d → ℂ) →ₗ[ℂ] ℂ).smulRight (u j i)
  have hT (i : Fin d) (e : Fin d → ℂ) : T i e = ∑ j, e j • u j i := by
    simp [T]
  have hTi (i : Fin d) : T i ∈ intertwiners π K d τ := by
    intro h e
    rw [hT, hT, map_sum]
    simp only [map_smul, u, map_coefficientVector π K ν hπ τ hτc hτu x h, Finset.smul_sum,
      smul_smul, Matrix.mulVec, dotProduct, Finset.sum_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun j _ => ?_
    rw [mul_comm]
  have hc (i : Fin d) : Continuous fun k : K => (d : ℂ) * star (τ k i i) :=
    continuous_const.mul (continuous_star.comp (hτc.matrix_elem i i))
  have hsum : compactAverage ν (A := fun k : K => π k.val) hπ (isotypicWeight τ hτc) x =
      ∑ i, T i (Pi.single i 1) := by
    rw [compactAverage_apply]
    simp only [hT, Pi.single_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true, u, coefficientVector]
    rw [← integral_finsetSum _ fun i _ => integrable_smul_orbit π K ν hπ (hc i) x]
    congr 1
    funext k
    simp only [isotypicWeight_apply, trace, Matrix.diag_apply, star_sum, Finset.mul_sum,
      Finset.sum_smul]
  rw [hsum]
  exact Submodule.sum_mem _ fun i _ => Submodule.mem_iSup_of_mem (T i)
    (Submodule.mem_iSup_of_mem (hTi i) (LinearMap.mem_range_self (T i) _))

variable [ν.IsInvInvariant]

/-- **The isotypic projection as a compact average.** If `π` is unitary on the compact
subgroup `K` with jointly continuous action, `ν` is a left- and inversion-invariant
probability measure on `K` and `τ` is a continuous irreducible unitary representation of
dimension `d`, then `x ↦ ∫ d · conj (tr τ(k)) • π(k) x dν(k)` is the orthogonal projection onto
`Langlands.Analysis.isotypicSubspace π K d τ`. -/
theorem compactAverage_isotypicWeight (hu : ∀ (k : K) x y, ⟪π k.val x, π k.val y⟫_ℂ = ⟪x, y⟫_ℂ)
    (hτc : Continuous τ) (hτu : ∀ k, τ k ∈ unitaryGroup (Fin d) ℂ)
    (hτi : ∀ W : Submodule ℂ (Fin d → ℂ), (∀ k, ∀ x ∈ W, τ k *ᵥ x ∈ W) → W = ⊥ ∨ W = ⊤) :
    compactAverage ν (A := fun k : K => π k.val) hπ (isotypicWeight τ hτc) =
      (Langlands.Analysis.isotypicSubspace π K d τ).starProjection := by
  let Q := compactAverage ν (A := fun k : K => π k.val) hπ (isotypicWeight τ hτc)
  have hadj : Q.adjoint = Q :=
    adjoint_compactAverage ν (π.comp K.subtype) hπ hu _ _ (isotypicWeight_inv τ hτc hτu)
  have hfix {T : (Fin d → ℂ) →ₗ[ℂ] E} (hT : T ∈ intertwiners π K d τ) (e : Fin d → ℂ) :
      Q (T e) = T e := by
    have hM : (Matrix.of fun a b => ∫ k, isotypicWeight τ hτc k * τ k a b ∂ν) = 1 := by
      ext a b
      rw [Matrix.of_apply, integral_isotypicWeight_mul_apply τ ν hτc hτu hτi, Matrix.one_apply]
    rw [compactAverage_apply_intertwiner π K ν hπ τ hτc _ hT, hM, Matrix.one_mulVec]
  ext x
  symm
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
  · exact Submodule.le_topologicalClosure _
      (compactAverage_isotypicWeight_mem π K ν hπ τ hτc hτu x)
  · intro w hw
    have hle : Langlands.Analysis.isotypicSubspace π K d τ ≤ (ℂ ∙ (x - Q x))ᗮ := by
      refine Submodule.topologicalClosure_minimal _ (iSup₂_le fun T hT => ?_)
        (Submodule.isClosed_orthogonal _)
      rintro _ ⟨e, rfl⟩
      rw [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_sub_left,
        ← ContinuousLinearMap.adjoint_inner_right, hadj, hfix hT, sub_self]
    exact Submodule.mem_orthogonal_singleton_iff_inner_right.mp (hle hw)

end Projection

end Langlands.Archimedean
