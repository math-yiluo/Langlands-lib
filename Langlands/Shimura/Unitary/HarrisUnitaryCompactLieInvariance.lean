import Langlands.Shimura.Unitary.HarrisUnitaryDomainGeometry
import Langlands.Shimura.Unitary.HarrisUnitaryLieRealForm
import Langlands.Representation.Archimedean.CircleDifferentialInvariant
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

/-! # Lie-invariant subspaces of the Harris compact group -/

noncomputable section

open Matrix Module Langlands.Archimedean
open scoped ComplexOrder

set_option autoImplicit false

namespace Langlands.Shimura

section Linear

variable {m : Type*} [Fintype m] [DecidableEq m]

/-- The vectors supported on the indices of a given block. -/
def blockSubmodule (β : m → Bool) (b : Bool) : Submodule ℂ (m → ℂ) where
  carrier := {x | ∀ j, β j ≠ b → x j = 0}
  add_mem' hx hy j hj := by simp [hx j hj, hy j hj]
  zero_mem' _ _ := rfl
  smul_mem' c x hx j hj := by simp [hx j hj]

private theorem star_mulVec_dotProduct_mulVec {u : Matrix m m ℂ} (hu : u * star u = 1)
    (x y : m → ℂ) : star (u *ᵥ x) ⬝ᵥ (u *ᵥ y) = star x ⬝ᵥ y := by
  have hu' : star u * u = 1 := mul_eq_one_comm.mp hu
  rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]
  change star x ⬝ᵥ ((star u * u) *ᵥ y) = _
  rw [hu', Matrix.one_mulVec]

omit [DecidableEq m] in
private theorem mulVec_mem_blockSubmodule {u : Matrix m m ℂ} {β : m → Bool}
    (hβ : ∀ a b, β a ≠ β b → u a b = 0) {b : Bool} {x : m → ℂ}
    (hx : x ∈ blockSubmodule β b) : u *ᵥ x ∈ blockSubmodule β b := by
  intro a ha
  simp only [Matrix.mulVec, dotProduct]
  apply Finset.sum_eq_zero
  intro k _
  by_cases hk : β k = b
  · rw [hβ a k (by rw [hk]; exact ha), zero_mul]
  · rw [hx k hk, mul_zero]

/-- A block-diagonal unitary matrix different from the identity has a unit eigenvector in one
block, with an eigenvalue of absolute value one different from one. -/
theorem exists_block_eigenvector_ne_one {u : Matrix m m ℂ} (hu : u * star u = 1) {β : m → Bool}
    (hβ : ∀ a b, β a ≠ β b → u a b = 0) (hne : u ≠ 1) :
    ∃ (v : m → ℂ) (b : Bool) (z : ℂ), star v ⬝ᵥ v = 1 ∧ v ∈ blockSubmodule β b ∧
      ‖z‖ = 1 ∧ z ≠ 1 ∧ u *ᵥ v = z • v := by
  have hiso := star_mulVec_dotProduct_mulVec hu
  -- some block is moved
  obtain ⟨b, x, hx, hux⟩ : ∃ (b : Bool) (x : m → ℂ), x ∈ blockSubmodule β b ∧ u *ᵥ x ≠ x := by
    by_contra hcon
    push Not at hcon
    apply hne
    ext a j
    have hj : Pi.single j (1 : ℂ) ∈ blockSubmodule β (β j) := by
      intro k hk
      rw [Pi.single_apply, ite_eq_right_iff]
      rintro rfl
      exact absurd rfl hk
    have h := congrFun (hcon (β j) _ hj) a
    rw [Matrix.mulVec_single_one] at h
    simpa [Matrix.one_apply, Pi.single_apply, eq_comm] using h
  let L : (m → ℂ) →ₗ[ℂ] (m → ℂ) := Matrix.toLin' u - LinearMap.id
  let R : Submodule ℂ (m → ℂ) := (blockSubmodule β b).map L
  have hRb : R ≤ blockSubmodule β b := by
    rintro _ ⟨y, hy, rfl⟩
    exact (blockSubmodule β b).sub_mem (mulVec_mem_blockSubmodule hβ hy) hy
  have hRu : ∀ y ∈ R, u *ᵥ y ∈ R := by
    rintro _ ⟨y, hy, rfl⟩
    refine ⟨u *ᵥ y, mulVec_mem_blockSubmodule hβ hy, ?_⟩
    simp only [L, LinearMap.sub_apply, Matrix.toLin'_apply, LinearMap.id_apply,
      Matrix.mulVec_sub]
  have hfix : ∀ y ∈ R, u *ᵥ y = y → y = 0 := by
    rintro _ ⟨y, _, rfl⟩ hfy
    set w := L y with hw
    have hw' : w = u *ᵥ y - y := rfl
    have h0 : star w ⬝ᵥ w = 0 := by
      calc star w ⬝ᵥ w = star (u *ᵥ y) ⬝ᵥ w - star y ⬝ᵥ w := by
            rw [hw', star_sub, sub_dotProduct, ← hw']
        _ = star (u *ᵥ y) ⬝ᵥ (u *ᵥ w) - star y ⬝ᵥ w := by rw [hfy]
        _ = 0 := by rw [hiso, sub_self]
    exact dotProduct_star_self_eq_zero.mp h0
  have hRne : R ≠ ⊥ := by
    intro hR
    apply hux
    have : L x ∈ R := ⟨x, hx, rfl⟩
    rw [hR, Submodule.mem_bot] at this
    simpa [L, sub_eq_zero] using this
  have : Nontrivial R := Submodule.nontrivial_iff_ne_bot.mpr hRne
  let f : Module.End ℂ R := (Matrix.toLin' u).restrict (fun y hy => hRu y hy)
  obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue f
  obtain ⟨y, hy⟩ := hc.exists_hasEigenvector
  have hyv : u *ᵥ (y : m → ℂ) = c • (y : m → ℂ) := by
    have h2 : (Matrix.toLin' u (y : m → ℂ)) = c • (y : m → ℂ) :=
      congrArg Subtype.val hy.apply_eq_smul
    simpa [Matrix.toLin'_apply] using h2
  have hy0 : (y : m → ℂ) ≠ 0 := fun h => hy.2 (Subtype.ext h)
  have hc1 : c ≠ 1 := by
    rintro rfl
    exact hy0 (hfix y y.2 (by rw [hyv, one_smul]))
  have hpos : star (y : m → ℂ) ⬝ᵥ (y : m → ℂ) ≠ 0 := fun h =>
    hy0 (dotProduct_star_self_eq_zero.mp h)
  have hcc : star c * c = 1 := by
    have h := hiso y y
    rw [hyv, star_smul, smul_dotProduct, dotProduct_smul, smul_smul, smul_eq_mul] at h
    exact (mul_eq_right₀ hpos).mp (by simpa [mul_comm] using h)
  have hcnorm : ‖c‖ = 1 := by
    have h : Complex.normSq c = 1 := by
      have := congrArg Complex.re hcc
      rw [Complex.star_def, mul_comm, Complex.mul_conj] at this
      exact_mod_cast this
    rw [Complex.normSq_eq_norm_sq] at h
    nlinarith [norm_nonneg c, sq_nonneg (‖c‖ - 1)]
  -- normalize
  obtain ⟨r, hr0, hr⟩ : ∃ r : ℝ, 0 < r ∧ star (y : m → ℂ) ⬝ᵥ (y : m → ℂ) = (r : ℂ) := by
    refine ⟨∑ j, Complex.normSq ((y : m → ℂ) j), ?_, ?_⟩
    · apply lt_of_le_of_ne (Finset.sum_nonneg fun j _ => Complex.normSq_nonneg _)
      intro h
      apply hpos
      have hj : ∀ j, star ((y : m → ℂ) j) * (y : m → ℂ) j =
          ((Complex.normSq ((y : m → ℂ) j) : ℝ) : ℂ) := fun j =>
        (Complex.normSq_eq_conj_mul_self).symm
      simp only [dotProduct, Pi.star_apply, hj]
      exact_mod_cast h.symm
    · simp only [dotProduct, Pi.star_apply, Complex.ofReal_sum]
      exact Finset.sum_congr rfl fun j _ => (Complex.normSq_eq_conj_mul_self).symm
  let s : ℂ := ((Real.sqrt r)⁻¹ : ℝ)
  refine ⟨s • (y : m → ℂ), b, c, ?_, (blockSubmodule β b).smul_mem s (hRb y.2), hcnorm, hc1, ?_⟩
  · rw [star_smul, smul_dotProduct, dotProduct_smul, hr, smul_smul, smul_eq_mul]
    have hs : star s * s * (r : ℂ) = 1 := by
      simp only [s, Complex.star_def, Complex.conj_ofReal]
      rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_one]
      congr 1
      rw [← mul_inv, Real.mul_self_sqrt hr0.le, inv_mul_cancel₀ hr0.ne']
    exact hs
  · rw [Matrix.mulVec_smul, hyv, smul_comm]

end Linear

section RankOne

variable {n : ℕ}

local notation "Mat" => Matrix (Fin n) (Fin n) ℂ

private theorem vecMulVec_star_idem {v : Fin n → ℂ} (hv : star v ⬝ᵥ v = 1) :
    vecMulVec v (star v) * vecMulVec v (star v) = vecMulVec v (star v) := by
  rw [vecMulVec_mul_vecMulVec, hv, one_smul]

private theorem star_vecMulVec_star (v : Fin n → ℂ) :
    star (vecMulVec v (star v)) = vecMulVec v (star v) := by
  change (vecMulVec v (star v))ᴴ = _
  rw [conjTranspose_vecMulVec, star_star]

/-- The rank-one unitary circle `z ↦ 1 + (z - 1) v v^*` of a unit vector `v`. -/
def rankOneCircle {v : Fin n → ℂ} (hv : star v ⬝ᵥ v = 1) : Circle →* Mat where
  toFun z := 1 + ((z : ℂ) - 1) • vecMulVec v (star v)
  map_one' := by simp
  map_mul' z w := by
    simp only [add_mul, mul_add, one_mul, mul_one, Matrix.smul_mul, Matrix.mul_smul,
      vecMulVec_star_idem hv, smul_smul, Circle.coe_mul]
    module

theorem rankOneCircle_apply {v : Fin n → ℂ} (hv : star v ⬝ᵥ v = 1) (z : Circle) :
    rankOneCircle hv z = 1 + ((z : ℂ) - 1) • vecMulVec v (star v) :=
  rfl

theorem star_rankOneCircle {v : Fin n → ℂ} (hv : star v ⬝ᵥ v = 1) (z : Circle) :
    star (rankOneCircle hv z) = rankOneCircle hv z⁻¹ := by
  rw [rankOneCircle_apply, rankOneCircle_apply, star_add, star_one, star_smul,
    star_vecMulVec_star, star_sub, star_one, Circle.coe_inv_eq_conj]
  rfl

theorem rankOneCircle_mul_star {v : Fin n → ℂ} (hv : star v ⬝ᵥ v = 1) (z : Circle) :
    rankOneCircle hv z * star (rankOneCircle hv z) = 1 := by
  rw [star_rankOneCircle, ← map_mul, mul_inv_cancel, map_one]

theorem rankOneCircle_mulVec {v : Fin n → ℂ} (hv : star v ⬝ᵥ v = 1) (z : Circle) (x : Fin n → ℂ) :
    rankOneCircle hv z *ᵥ x = x + (((z : ℂ) - 1) * (star v ⬝ᵥ x)) • v := by
  rw [rankOneCircle_apply, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
    vecMulVec_mulVec, op_smul_eq_smul, smul_smul]

private theorem vecMulVec_commute_signature {r : ℕ} {v : Fin n → ℂ} {b : Bool}
    (hb : v ∈ blockSubmodule (fun a : Fin n => decide (a.val < r)) b) :
    Commute (vecMulVec v (star v)) (signatureMatrix n r) := by
  change vecMulVec v (star v) * signatureMatrix n r = signatureMatrix n r * vecMulVec v (star v)
  ext a c
  simp only [signatureMatrix, Matrix.mul_diagonal, Matrix.diagonal_mul, vecMulVec_apply,
    Pi.star_apply]
  by_cases ha : v a = 0
  · simp [ha]
  by_cases hc : v c = 0
  · simp [hc]
  have ha' : decide (a.val < r) = b := by
    by_contra h
    exact ha (hb a h)
  have hc' : decide (c.val < r) = b := by
    by_contra h
    exact hc (hb c h)
  have hac : (a.val < r ↔ c.val < r) := by
    rw [← decide_eq_decide, ha', hc']
  by_cases h : a.val < r
  · simp [h, hac.mp h]
  · simp [h, mt hac.mpr h]

private theorem mul_signatureAdjoint_of_commute {r : ℕ} {P : Mat} (hP : P * star P = 1)
    (hJ : Commute P (signatureMatrix n r)) : P * signatureAdjoint n r P = 1 := by
  change P * (signatureMatrix n r * star P * signatureMatrix n r) = 1
  have hJ' : star P * signatureMatrix n r = signatureMatrix n r * star P := by
    have h := congrArg star hJ.eq
    rw [star_mul, star_mul, signatureMatrix_star] at h
    exact h.symm
  rw [← hJ', mul_assoc (star P), signatureMatrix_sq, mul_one, hP]

private theorem rankOneCircle_commute {r : ℕ} {v : Fin n → ℂ} (hv : star v ⬝ᵥ v = 1) {b : Bool}
    (hb : v ∈ blockSubmodule (fun a : Fin n => decide (a.val < r)) b) (z : Circle) :
    Commute (rankOneCircle hv z) (signatureMatrix n r) := by
  rw [rankOneCircle_apply]
  exact (Commute.one_left _).add_left ((vecMulVec_commute_signature hb).smul_left _)

variable {I : Type*} [DecidableEq I] (d : I)

/-- The signature block predicate at the factor `i`: an index lies in the positive block. -/
def harrisSignatureBlock (i : I) (a : Fin n) : Bool :=
  decide (a.val < if i = d then n - 1 else n)

private def rankOneFamily (i : I) {v : Fin n → ℂ} (hv : star v ⬝ᵥ v = 1) :
    Circle →* (I → Mat) :=
  (MonoidHom.mulSingle (fun _ : I => Mat) i).comp (rankOneCircle hv)

private theorem rankOneFamily_apply (i : I) {v : Fin n → ℂ} (hv : star v ⬝ᵥ v = 1) (z : Circle)
    (j : I) : rankOneFamily i hv z j = (Pi.mulSingle i (rankOneCircle hv z) : I → Mat) j :=
  rfl

private theorem rankOneFamily_mem_unitary (i : I) {v : Fin n → ℂ} (hv : star v ⬝ᵥ v = 1)
    {b : Bool} (hb : v ∈ blockSubmodule (harrisSignatureBlock d i) b) (z : Circle) :
    (rankOneFamily i hv).toHomUnits z ∈ (harrisArchimedeanInvolution n I d).unitary := by
  rw [AlgebraInvolution.mem_unitary_iff]
  funext j
  change rankOneFamily i hv z j *
    signatureAdjoint n (if j = d then n - 1 else n) (rankOneFamily i hv z j) = 1
  rw [rankOneFamily_apply]
  by_cases hj : j = i
  · subst hj
    rw [Pi.mulSingle_eq_same]
    exact mul_signatureAdjoint_of_commute (rankOneCircle_mul_star hv z)
      (rankOneCircle_commute hv hb z)
  · rw [Pi.mulSingle_eq_of_ne hj]
    exact mul_signatureAdjoint_of_commute (by simp) (Commute.one_left _)

private def unitaryRankOneCircle (i : I) {v : Fin n → ℂ} (hv : star v ⬝ᵥ v = 1)
    {b : Bool} (hb : v ∈ blockSubmodule (harrisSignatureBlock d i) b) :
    Circle →* HarrisUnitaryGroup n I d :=
  (rankOneFamily i hv).toHomUnits.codRestrict _ (rankOneFamily_mem_unitary d i hv hb)

/-- The rank-one circle `z ↦ 1 + (z - 1) v v^*` at the factor `i`, for a unit vector `v` in one
signature block, as a circle subgroup of the Harris compact group. -/
def harrisUnitaryCompactRankOneCircle (i : I) {v : Fin n → ℂ} (hv : star v ⬝ᵥ v = 1)
    {b : Bool} (hb : v ∈ blockSubmodule (harrisSignatureBlock d i) b) :
    Circle →* harrisUnitaryCompact n I d :=
  (unitaryRankOneCircle d i hv hb).codRestrict _ fun z => by
    apply (mem_harrisUnitaryCompact_iff _).mpr
    intro j
    change rankOneFamily i hv z j * star (rankOneFamily i hv z j) = 1
    rw [rankOneFamily_apply]
    by_cases hj : j = i
    · subst hj
      rw [Pi.mulSingle_eq_same]
      exact rankOneCircle_mul_star hv z
    · rw [Pi.mulSingle_eq_of_ne hj]
      simp

theorem harrisUnitaryCompactRankOneCircle_apply_matrix (i : I) {v : Fin n → ℂ}
    (hv : star v ⬝ᵥ v = 1) {b : Bool} (hb : v ∈ blockSubmodule (harrisSignatureBlock d i) b)
    (z : Circle) (j : I) :
    ((harrisUnitaryCompactRankOneCircle d i hv hb z).val.val : I → Mat) j =
      (Pi.mulSingle i (rankOneCircle hv z) : I → Mat) j :=
  rfl

/-- The tangent of the rank-one circle at the identity is `I` times the rank-one projection. -/
theorem isHarrisUnitaryTangent_rankOneCircle (i : I) {v : Fin n → ℂ} (hv : star v ⬝ᵥ v = 1)
    {b : Bool} (hb : v ∈ blockSubmodule (harrisSignatureBlock d i) b) :
    IsHarrisUnitaryTangent
      (fun t => (harrisUnitaryCompactRankOneCircle d i hv hb (Circle.exp t)).val)
      (Complex.I • HarrisUnitaryLieAlgebra.mk (Pi.single i (vecMulVec v (star v)))) := by
  constructor
  · change (harrisUnitaryCompactRankOneCircle d i hv hb (Circle.exp 0)).val = 1
    rw [Circle.exp_zero, map_one]
    rfl
  intro j a c
  simp only [harrisUnitaryCompactRankOneCircle_apply_matrix,
    HarrisUnitaryLieAlgebra.matrices_smul, HarrisUnitaryLieAlgebra.matrices_mk, Pi.smul_apply,
    Matrix.smul_apply]
  by_cases hj : j = i
  · subst hj
    simp only [Pi.mulSingle_eq_same, Pi.single_eq_same, smul_eq_mul]
    have hexp : HasDerivAt (fun t : ℝ => ((Circle.exp t : Circle) : ℂ)) Complex.I 0 := by
      have h := ((hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const Complex.I).cexp
      simpa [Circle.coe_exp] using h
    have h2 := ((hexp.sub_const 1).mul_const (vecMulVec v (star v) a c)).const_add
      ((1 : Mat) a c)
    refine h2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)
    simp [rankOneCircle_apply]
  · simp only [Pi.mulSingle_eq_of_ne hj, Pi.single_eq_of_ne hj, Matrix.zero_apply, smul_zero]
    exact hasDerivAt_const _ _

/-- The rank-one projection at the factor `i` of a vector in one signature block lies in the
complexified compact Lie algebra. -/
theorem rankOne_mem_harrisUnitaryCompactLie (i : I) {v : Fin n → ℂ} {b : Bool}
    (hb : v ∈ blockSubmodule (harrisSignatureBlock d i) b) :
    HarrisUnitaryLieAlgebra.mk (Pi.single i (vecMulVec v (star v))) ∈
      harrisUnitaryCompactLie n I d := by
  change (HarrisUnitaryLieAlgebra.mk (Pi.single i (vecMulVec v (star v)))).matrices d *
      signatureMatrix n (n - 1) = signatureMatrix n (n - 1) *
        (HarrisUnitaryLieAlgebra.mk (Pi.single i (vecMulVec v (star v)))).matrices d
  rw [HarrisUnitaryLieAlgebra.matrices_mk]
  by_cases hi : d = i
  · subst hi
    rw [Pi.single_eq_same]
    have hd : harrisSignatureBlock (n := n) d d = fun a : Fin n => decide (a.val < n - 1) := by
      funext a
      simp [harrisSignatureBlock]
    have hb' : v ∈ blockSubmodule (fun a : Fin n => decide (a.val < n - 1)) b := hd ▸ hb
    exact (vecMulVec_commute_signature hb').eq
  · rw [Pi.single_eq_of_ne hi, zero_mul, mul_zero]

end RankOne

section Invariance

variable {n : ℕ} {I : Type*} [DecidableEq I] (d : I)

local notation "Mat" => Matrix (Fin n) (Fin n) ℂ

/-- The vectors fixed by every factor of a family of matrices. -/
private def fixSubmodule (g : I → Mat) : Submodule ℂ (I → Fin n → ℂ) where
  carrier := {x | ∀ i, g i *ᵥ x i = x i}
  add_mem' hx hy i := by simp [Matrix.mulVec_add, hx i, hy i]
  zero_mem' i := by simp
  smul_mem' c x hx i := by simp [Matrix.mulVec_smul, hx i]

omit [DecidableEq I] in
private theorem mem_fixSubmodule {g : I → Mat} {x : I → Fin n → ℂ} :
    x ∈ fixSubmodule g ↔ ∀ i, g i *ᵥ x i = x i :=
  Iff.rfl

private theorem harrisUnitaryCompact_commute (g : harrisUnitaryCompact n I d) (i : I) :
    Commute ((g.val.val : I → Mat) i) (signatureMatrix n (if i = d then n - 1 else n)) := by
  by_cases h : i = d
  · subst h
    simp only [↓reduceIte]
    exact harrisKInfinity_commute n I i g.2
  · simp only [h, ↓reduceIte, signatureMatrix_self]
    exact Commute.one_right _

private theorem entry_eq_zero_of_commute {r : ℕ} {u : Mat} (hu : Commute u (signatureMatrix n r))
    (a c : Fin n) (hac : decide (a.val < r) ≠ decide (c.val < r)) : u a c = 0 := by
  have h := congrFun (congrFun hu.eq a) c
  simp only [signatureMatrix, Matrix.mul_diagonal, Matrix.diagonal_mul] at h
  by_cases ha : a.val < r <;> by_cases hc : c.val < r
  · exact absurd (by simp [ha, hc]) hac
  · simp only [ha, hc, ↓reduceIte] at h
    linear_combination (-1 / 2 : ℂ) * h
  · simp only [ha, hc, ↓reduceIte] at h
    linear_combination (1 / 2 : ℂ) * h
  · exact absurd (by simp [ha, hc]) hac

/-- Let `κ` be an action of the Harris compact group on a complex vector space, differentiable
along tangent curves with differential `π`. Then every finite-dimensional subspace invariant under
`π` of the complexified compact Lie algebra is invariant under the whole compact group. -/
theorem harrisUnitaryCompact_mapsTo_of_lie [Fintype I]
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    (κ : Representation ℂ (harrisUnitaryCompact n I d) V)
    (π : HarrisUnitaryLieAlgebra n I →ₗ[ℂ] Module.End ℂ V)
    (hκ : ∀ (γ : ℝ → harrisUnitaryCompact n I d) (X : HarrisUnitaryLieAlgebra n I),
      (harrisUnitaryStabilizerPair n I d).IsTangent γ X → ∀ (v : V) (ℓ : V →ₗ[ℂ] ℂ),
        HasDerivAt (fun t => ℓ (κ (γ t) v)) (ℓ (π X v)) 0)
    (S : Submodule ℂ V) [FiniteDimensional ℂ S]
    (hS : ∀ X ∈ harrisUnitaryCompactLie n I d, ∀ v ∈ S, π X v ∈ S)
    (g : harrisUnitaryCompact n I d) : Set.MapsTo (κ g) S S := by
  classical
  have hrank : ∀ (i : I) {v : Fin n → ℂ} (hv : star v ⬝ᵥ v = 1) {b : Bool}
      (hb : v ∈ blockSubmodule (harrisSignatureBlock d i) b) (z : Circle),
      Set.MapsTo (κ (harrisUnitaryCompactRankOneCircle d i hv hb z)) S S := by
    intro i v hv b hb z
    let A := π (HarrisUnitaryLieAlgebra.mk (Pi.single i (vecMulVec v (star v))))
    have hA : HasCircleDifferential (κ.comp (harrisUnitaryCompactRankOneCircle d i hv hb)) A := by
      intro w ℓ
      have h := hκ (fun t => harrisUnitaryCompactRankOneCircle d i hv hb (Circle.exp t)) _
        (isHarrisUnitaryTangent_rankOneCircle d i hv hb) w ℓ
      rw [map_smul, LinearMap.smul_apply] at h
      exact h
    exact hA.mapsTo S (fun w hw => hS _ (rankOne_mem_harrisUnitaryCompactLie d i hb) w hw) z
  suffices h : ∀ k : ℕ, ∀ g : harrisUnitaryCompact n I d,
      Module.finrank ℂ (I → Fin n → ℂ) -
        Module.finrank ℂ (fixSubmodule (g.val.val : I → Mat)) = k →
      Set.MapsTo (κ g) S S from h _ g rfl
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro g hk
  by_cases hg : g = 1
  · subst hg
    rw [map_one]
    exact Set.mapsTo_id _
  obtain ⟨i, hi⟩ : ∃ i, (g.val.val : I → Mat) i ≠ 1 := by
    by_contra hcon
    push Not at hcon
    apply hg
    apply Subtype.ext
    apply Subtype.ext
    apply Units.ext
    funext i
    exact hcon i
  have hu : (g.val.val : I → Mat) i * star ((g.val.val : I → Mat) i) = 1 :=
    (mem_harrisUnitaryCompact_iff g.val).mp g.2 i
  obtain ⟨v, b, z, hv, hvb, hz, hz1, hgv⟩ := exists_block_eigenvector_ne_one hu
    (β := harrisSignatureBlock d i)
    (fun a c hac => entry_eq_zero_of_commute (harrisUnitaryCompact_commute d g i) a c hac) hi
  let w : Circle := ⟨z, mem_sphere_zero_iff_norm.2 hz⟩
  have hw : (w : ℂ) = z := rfl
  have hz0 : z ≠ 0 := by
    rintro rfl
    simp at hz
  let γ := harrisUnitaryCompactRankOneCircle d i hv hvb
  let g' := (γ w)⁻¹ * g
  have hg'j : ∀ j, (g'.val.val : I → Mat) j =
      (Pi.mulSingle i (rankOneCircle hv w⁻¹) : I → Mat) j * (g.val.val : I → Mat) j := by
    intro j
    change (((γ w)⁻¹ * g).val.val : I → Mat) j = _
    rw [← map_inv]
    rfl
  have horth : ∀ x ∈ fixSubmodule (g.val.val : I → Mat), star v ⬝ᵥ x i = 0 := by
    intro x hx
    have h := star_mulVec_dotProduct_mulVec hu v (x i)
    rw [hgv, (mem_fixSubmodule.mp hx) i, star_smul, smul_dotProduct, smul_eq_mul] at h
    have hz' : star z ≠ 1 := fun h' => hz1 (by rw [← star_star z, h', star_one])
    have h2 : (star z - 1) * (star v ⬝ᵥ x i) = 0 := by rw [sub_mul, h, one_mul, sub_self]
    exact (mul_eq_zero.mp h2).resolve_left (sub_ne_zero.mpr hz')
  have hle : fixSubmodule (g.val.val : I → Mat) ≤ fixSubmodule (g'.val.val : I → Mat) := by
    intro x hx
    rw [mem_fixSubmodule]
    intro j
    rw [hg'j, ← Matrix.mulVec_mulVec, (mem_fixSubmodule.mp hx) j]
    by_cases hj : j = i
    · subst hj
      rw [Pi.mulSingle_eq_same, rankOneCircle_mulVec, horth x hx, mul_zero, zero_smul, add_zero]
    · rw [Pi.mulSingle_eq_of_ne hj, Matrix.one_mulVec]
  have hmem : (Pi.single i v : I → Fin n → ℂ) ∈ fixSubmodule (g'.val.val : I → Mat) := by
    rw [mem_fixSubmodule]
    intro j
    by_cases hj : j = i
    · subst hj
      rw [Pi.single_eq_same, hg'j, ← Matrix.mulVec_mulVec, hgv, Pi.mulSingle_eq_same,
        Matrix.mulVec_smul, rankOneCircle_mulVec, hv, Circle.coe_inv, hw]
      calc z • (v + ((z⁻¹ - 1) * 1) • v) = (z * (1 + (z⁻¹ - 1) * 1)) • v := by module
        _ = v := by rw [mul_one, add_sub_cancel, mul_inv_cancel₀ hz0, one_smul]
    · rw [Pi.single_eq_of_ne hj, Matrix.mulVec_zero]
  have hnot : (Pi.single i v : I → Fin n → ℂ) ∉ fixSubmodule (g.val.val : I → Mat) := by
    intro h
    have h1 := (mem_fixSubmodule.mp h) i
    rw [Pi.single_eq_same, hgv] at h1
    have h2 : (z - 1) • v = 0 := by rw [sub_smul, one_smul, h1, sub_self]
    rcases smul_eq_zero.mp h2 with h3 | h3
    · exact hz1 (sub_eq_zero.mp h3)
    · rw [h3] at hv
      simp at hv
  have hlt : fixSubmodule (g.val.val : I → Mat) < fixSubmodule (g'.val.val : I → Mat) :=
    IsConcreteLE.lt_iff_le_and_exists.mpr ⟨hle, _, hmem, hnot⟩
  have hfin := Submodule.finrank_lt_finrank_of_lt hlt
  have hle' := Submodule.finrank_le (fixSubmodule (g'.val.val : I → Mat))
  have hmaps' := ih _ (by omega) g' rfl
  have hκg : κ g = κ (γ w) * κ g' := by
    rw [← map_mul]
    congr 1
    simp [g']
  intro x hx
  rw [hκg, Module.End.mul_apply]
  exact hrank i hv hvb w (hmaps' hx)

/-- A linear map from a finite-dimensional differentiable representation of the Harris compact
group to another one, intertwining the actions of the complexified compact Lie algebra,
intertwines the group actions. -/
theorem harrisUnitaryCompact_intertwines_of_lie [Fintype I]
    {V₁ V₂ : Type*} [AddCommGroup V₁] [Module ℂ V₁] [AddCommGroup V₂] [Module ℂ V₂]
    [FiniteDimensional ℂ V₁]
    (κ₁ : Representation ℂ (harrisUnitaryCompact n I d) V₁)
    (κ₂ : Representation ℂ (harrisUnitaryCompact n I d) V₂)
    (π₁ : HarrisUnitaryLieAlgebra n I →ₗ[ℂ] Module.End ℂ V₁)
    (π₂ : HarrisUnitaryLieAlgebra n I →ₗ[ℂ] Module.End ℂ V₂)
    (hκ₁ : ∀ (γ : ℝ → harrisUnitaryCompact n I d) (X : HarrisUnitaryLieAlgebra n I),
      (harrisUnitaryStabilizerPair n I d).IsTangent γ X → ∀ (v : V₁) (ℓ : V₁ →ₗ[ℂ] ℂ),
        HasDerivAt (fun t => ℓ (κ₁ (γ t) v)) (ℓ (π₁ X v)) 0)
    (hκ₂ : ∀ (γ : ℝ → harrisUnitaryCompact n I d) (X : HarrisUnitaryLieAlgebra n I),
      (harrisUnitaryStabilizerPair n I d).IsTangent γ X → ∀ (v : V₂) (ℓ : V₂ →ₗ[ℂ] ℂ),
        HasDerivAt (fun t => ℓ (κ₂ (γ t) v)) (ℓ (π₂ X v)) 0)
    (f : V₁ →ₗ[ℂ] V₂)
    (hf : ∀ X ∈ harrisUnitaryCompactLie n I d, ∀ v, f (π₁ X v) = π₂ X (f v))
    (g : harrisUnitaryCompact n I d) (v : V₁) : f (κ₁ g v) = κ₂ g (f v) := by
  let κ : Representation ℂ (harrisUnitaryCompact n I d) (V₁ × V₂) := κ₁.prod κ₂
  let π : HarrisUnitaryLieAlgebra n I →ₗ[ℂ] Module.End ℂ (V₁ × V₂) :=
    { toFun := fun X => (π₁ X).prodMap (π₂ X)
      map_add' := fun X Y => by
        apply LinearMap.ext
        intro x
        simp
      map_smul' := fun c X => by
        apply LinearMap.ext
        intro x
        simp }
  have hsplit (ℓ : V₁ × V₂ →ₗ[ℂ] ℂ) (x : V₁ × V₂) :
      ℓ x = ℓ.comp (LinearMap.inl ℂ V₁ V₂) x.1 + ℓ.comp (LinearMap.inr ℂ V₁ V₂) x.2 := by
    rw [LinearMap.comp_apply, LinearMap.comp_apply, ← map_add, LinearMap.inl_apply,
      LinearMap.inr_apply, Prod.mk_add_mk, add_zero, zero_add]
  have hκ : ∀ (γ : ℝ → harrisUnitaryCompact n I d) (X : HarrisUnitaryLieAlgebra n I),
      (harrisUnitaryStabilizerPair n I d).IsTangent γ X → ∀ (x : V₁ × V₂) (ℓ : V₁ × V₂ →ₗ[ℂ] ℂ),
        HasDerivAt (fun t => ℓ (κ (γ t) x)) (ℓ (π X x)) 0 := by
    intro γ X hγ x ℓ
    have h := (hκ₁ γ X hγ x.1 (ℓ.comp (LinearMap.inl ℂ V₁ V₂))).add
      (hκ₂ γ X hγ x.2 (ℓ.comp (LinearMap.inr ℂ V₁ V₂)))
    rw [hsplit ℓ (π X x)]
    refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)
    exact hsplit ℓ _
  have hfd : FiniteDimensional ℂ (LinearMap.range (LinearMap.id.prod f)) := inferInstance
  rw [← LinearMap.graph_eq_range_prod] at hfd
  have hS : ∀ X ∈ harrisUnitaryCompactLie n I d, ∀ x ∈ f.graph, π X x ∈ f.graph := by
    intro X hX x hx
    rw [LinearMap.mem_graph_iff] at hx ⊢
    change π₂ X x.2 = f (π₁ X x.1)
    rw [hx, hf X hX]
  have hmem := harrisUnitaryCompact_mapsTo_of_lie d κ π hκ f.graph hS g
    (show ((v, f v) : V₁ × V₂) ∈ f.graph from (LinearMap.mem_graph_iff _ _).mpr rfl)
  exact ((LinearMap.mem_graph_iff _ _).mp hmem).symm

end Invariance

end Langlands.Shimura
