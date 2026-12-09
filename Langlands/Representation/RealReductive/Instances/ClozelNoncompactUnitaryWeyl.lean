import Langlands.Representation.RealReductive.Instances.ClozelNoncompactUnitaryTorus
import Langlands.Representation.RealReductive.UnitaryCartan.WeylClasses

/-! # Weyl conjugacy of forms on the compact Cartan subalgebra of `U(n - 1, 1)`

See the paired Markdown.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.RealReductive

open Langlands.Shimura Matrix
open scoped TensorProduct Matrix

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The real algebra `Unit → M_n(ℂ)`. -/
local notation "𝕄" n:max => Unit → Matrix (Fin n) (Fin n) ℂ

variable {n : ℕ}

/-! ## Monomial matrices -/

/-- If `A' A = A A' = 1` and `A' diag(h) A` is diagonal for `h` injective, then `A` is
monomial: there is a permutation `τ` with `A_pq = 0` unless `p = τ q`. -/
theorem exists_perm_of_isDiag_conj {A A' : Matrix (Fin n) (Fin n) ℂ} (h1 : A' * A = 1)
    (h2 : A * A' = 1) {h : Fin n → ℂ} (hh : Function.Injective h)
    (hD : (A' * Matrix.diagonal h * A).IsDiag) :
    ∃ τ : Equiv.Perm (Fin n), ∀ p q, A p q ≠ 0 → p = τ q := by
  set D := A' * Matrix.diagonal h * A with hDdef
  have hHA : Matrix.diagonal h * A = A * D := by
    rw [hDdef, ← mul_assoc, ← mul_assoc, h2, one_mul]
  have hent : ∀ p q, h p * A p q = A p q * D q q := by
    intro p q
    have e := congrFun (congrFun hHA p) q
    rw [Matrix.diagonal_mul, Matrix.mul_apply, Finset.sum_eq_single q] at e
    · exact e
    · intro k _ hk
      rw [hD hk, mul_zero]
    · intro hq
      exact absurd (Finset.mem_univ q) hq
  have hcol : ∀ q, ∃ p, A p q ≠ 0 := by
    intro q
    by_contra hcon
    push Not at hcon
    have e := congrFun (congrFun h1 q) q
    rw [Matrix.mul_apply, Matrix.one_apply_eq] at e
    simp [hcon] at e
  choose τ hτ using hcol
  have hsupp : ∀ p q, A p q ≠ 0 → p = τ q := by
    intro p q hpq
    apply hh
    have e1 : h p = D q q := mul_right_cancel₀ hpq ((hent p q).trans (mul_comm _ _))
    have e2 : h (τ q) = D q q :=
      mul_right_cancel₀ (hτ q) ((hent (τ q) q).trans (mul_comm _ _))
    rw [e1, e2]
  have hsum : ∀ q q', (A' * A) q q' = A' q (τ q') * A (τ q') q' := by
    intro q q'
    rw [Matrix.mul_apply, Finset.sum_eq_single (τ q')]
    · intro k _ hk
      by_cases hz : A k q' = 0
      · rw [hz, mul_zero]
      · exact absurd (hsupp k q' hz) hk
    · intro hq
      exact absurd (Finset.mem_univ _) hq
  have hinj : Function.Injective τ := by
    intro q q' hqq
    by_contra hne
    have e1 := hsum q q'
    rw [h1, Matrix.one_apply_ne hne] at e1
    have e2 := hsum q q
    rw [h1, Matrix.one_apply_eq, hqq] at e2
    have hz : A' q (τ q') = 0 := by
      rcases mul_eq_zero.mp e1.symm with hz | hz
      · exact hz
      · exact absurd hz (hτ q')
    rw [hz, zero_mul] at e2
    exact one_ne_zero e2
  exact ⟨Equiv.ofBijective τ (Finite.injective_iff_bijective.mp hinj), hsupp⟩

/-- For a monomial `A` with `A' A = 1`, `(A' diag(x) A)_ij = x_{τ j} δ_ij`. -/
theorem conj_diagonal_apply {A A' : Matrix (Fin n) (Fin n) ℂ} (h1 : A' * A = 1)
    {τ : Equiv.Perm (Fin n)} (hs : ∀ p q, A p q ≠ 0 → p = τ q) (x : Fin n → ℂ) (i j : Fin n) :
    (A' * Matrix.diagonal x * A) i j = x (τ j) * (1 : Matrix (Fin n) (Fin n) ℂ) i j := by
  have hz : ∀ k q, k ≠ τ q → A k q = 0 := fun k q hk => by_contra fun h => hk (hs k q h)
  have e := congrFun (congrFun h1 i) j
  rw [Matrix.mul_apply, Finset.sum_eq_single (τ j) (fun k _ hk => by rw [hz k j hk, mul_zero])
    (fun h => absurd (Finset.mem_univ _) h)] at e
  rw [Matrix.mul_apply, Finset.sum_eq_single (τ j) (fun k _ hk => by rw [hz k j hk, mul_zero])
    (fun h => absurd (Finset.mem_univ _) h), Matrix.mul_diagonal, ← e]
  ring

/-- For a monomial `A` with `A' A = 1`, `(A' diag(x) A)_jj = x_{τ j}`. -/
theorem conj_diagonal_apply_self {A A' : Matrix (Fin n) (Fin n) ℂ} (h1 : A' * A = 1)
    {τ : Equiv.Perm (Fin n)} (hs : ∀ p q, A p q ≠ 0 → p = τ q) (x : Fin n → ℂ) (j : Fin n) :
    (A' * Matrix.diagonal x * A) j j = x (τ j) := by
  rw [conj_diagonal_apply h1 hs, Matrix.one_apply_eq, mul_one]

/-- For a monomial `A` with `A' A = 1`, `A' diag(x) A` is diagonal. -/
theorem conj_diagonal_isDiag {A A' : Matrix (Fin n) (Fin n) ℂ} (h1 : A' * A = 1)
    {τ : Equiv.Perm (Fin n)} (hs : ∀ p q, A p q ≠ 0 → p = τ q) (x : Fin n → ℂ) :
    (A' * Matrix.diagonal x * A).IsDiag := fun i j hij =>
  (conj_diagonal_apply h1 hs x i j).trans (by rw [Matrix.one_apply_ne hij, mul_zero])

/-- For a monomial `A` with `A' A = 1`, the entries `A_{τ q, q}` are nonzero. -/
theorem apply_perm_ne_zero {A A' : Matrix (Fin n) (Fin n) ℂ} (h1 : A' * A = 1)
    {τ : Equiv.Perm (Fin n)} (hs : ∀ p q, A p q ≠ 0 → p = τ q) (q : Fin n) :
    A (τ q) q ≠ 0 := by
  intro h0
  have hz : ∀ k, A k q = 0 := fun k => by_contra fun h => h (by
    obtain rfl := hs k q h
    exact h0)
  have e' := congrFun (congrFun h1 q) q
  rw [Matrix.mul_apply, Matrix.one_apply_eq] at e'
  simp [hz] at e'

/-- If `A` is monomial with permutation `τ` and `A' A = 1`, then `A'` is monomial with
permutation `τ⁻¹`. -/
theorem support_of_mul_eq_one {A A' : Matrix (Fin n) (Fin n) ℂ} (h1 : A' * A = 1)
    {τ : Equiv.Perm (Fin n)} (hs : ∀ p q, A p q ≠ 0 → p = τ q) (p q : Fin n)
    (hpq : A' p q ≠ 0) : p = τ.symm q := by
  by_contra hne
  have hz : ∀ k j, k ≠ τ j → A k j = 0 := fun k j hk => by_contra fun h => hk (hs k j h)
  have e := congrFun (congrFun h1 p) (τ.symm q)
  rw [Matrix.mul_apply, Finset.sum_eq_single q, Matrix.one_apply_ne hne] at e
  · rcases mul_eq_zero.mp e with h | h
    · exact hpq h
    · exact apply_perm_ne_zero h1 hs (τ.symm q) (by rwa [Equiv.apply_symm_apply])
  · intro k _ hk
    rw [hz k (τ.symm q) (by rwa [Equiv.apply_symm_apply]), mul_zero]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- A monomial matrix preserving the signature form `J = signatureMatrix n (n - 1)` permutes
the two signature blocks. -/
theorem signature_iff_of_monomial {A : Matrix (Fin n) (Fin n) ℂ} {τ : Equiv.Perm (Fin n)}
    (hs : ∀ p q, A p q ≠ 0 → p = τ q) (hnz : ∀ q, A (τ q) q ≠ 0)
    (hJ : A * signatureMatrix n (n - 1) * Aᴴ = signatureMatrix n (n - 1)) (q : Fin n) :
    (τ q).val < n - 1 ↔ q.val < n - 1 := by
  have e := congrFun (congrFun hJ (τ q)) (τ q)
  rw [signatureMatrix, Matrix.mul_apply, Finset.sum_eq_single q, Matrix.mul_diagonal,
    Matrix.conjTranspose_apply, Matrix.diagonal_apply_eq] at e
  · have hc : 0 < Complex.normSq (A (τ q) q) := Complex.normSq_pos.mpr (hnz q)
    rw [mul_right_comm, Complex.star_def, Complex.mul_conj] at e
    by_cases ha : (τ q).val < n - 1 <;> by_cases hb : q.val < n - 1
    · exact iff_of_true ha hb
    · simp only [ha, hb, ↓reduceIte] at e
      have e2 := congrArg Complex.re e
      simp at e2
      linarith
    · simp only [ha, hb, ↓reduceIte] at e
      have e2 := congrArg Complex.re e
      simp at e2
      linarith
    · exact iff_of_false ha hb
  · intro k _ hk
    have hz : A (τ q) k = 0 := by
      by_contra h
      exact hk (τ.injective (hs _ _ h)).symm
    rw [Matrix.mul_diagonal, hz, zero_mul, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-! ## Group elements normalizing `𝔱` -/

/-- The matrix of an element of `U(n - 1, 1)` preserves the signature form:
`g J gᴴ = J` for `J = signatureMatrix n (n - 1)`. -/
theorem clozelMatrix_mul_signatureMatrix_mul_conjTranspose
    (g : (clozelNoncompactUnitary n).zeroGroup) :
    clozelMatrix g * signatureMatrix n (n - 1) * (clozelMatrix g)ᴴ =
      signatureMatrix n (n - 1) := by
  have h := congrFun (((ClozelRealPlace.noncompactInvolution n).mem_unitary_iff _).mp
    (g : (ClozelRealPlace.noncompactInvolution n).unitary).2) ()
  change clozelMatrix g * (signatureMatrix n (n - 1) * (clozelMatrix g)ᴴ *
    signatureMatrix n (n - 1)) = 1 at h
  calc clozelMatrix g * signatureMatrix n (n - 1) * (clozelMatrix g)ᴴ
      = clozelMatrix g * (signatureMatrix n (n - 1) * (clozelMatrix g)ᴴ *
          signatureMatrix n (n - 1)) * signatureMatrix n (n - 1) := by
        simp only [mul_assoc, signatureMatrix_sq, mul_one]
    _ = signatureMatrix n (n - 1) := by rw [h, one_mul]

/-- If `Ad(g)⁻¹` maps `𝔱` into itself, the matrix of `g` is monomial. -/
theorem exists_support_of_adjoint_inv_mem {w : (clozelNoncompactUnitary n).zeroGroup}
    (hw : ∀ X ∈ clozelCartan n, (clozelNoncompactZero n).adjoint w⁻¹ X ∈ clozelCartan n) :
    ∃ τ : Equiv.Perm (Fin n), ∀ p q, clozelMatrix w p q ≠ 0 → p = τ q := by
  let H : clozelCartan n := clozelCartanElem fun j => (j.val : ℝ)
  have h := hw (H : (clozelNoncompactZero n).lieAlgebra) H.2
  rw [mem_clozelCartan, clozelMatrix_adjoint, inv_inv] at h
  simp only [H, coe_clozelCartanElem, clozelDiag] at h
  refine exists_perm_of_isDiag_conj (clozelMatrix_inv_mul w) (clozelMatrix_mul_inv w) ?_ h
  intro i j hij
  apply Fin.ext
  have : ((i.val : ℝ) : ℂ) = ((j.val : ℝ) : ℂ) := mul_right_cancel₀ Complex.I_ne_zero hij
  exact_mod_cast this

/-- If the matrix of `g⁻¹` is monomial, `Ad(g)` maps `𝔱` into itself. -/
theorem adjoint_mem_clozelCartan_of_support {g : (clozelNoncompactUnitary n).zeroGroup}
    {τ : Equiv.Perm (Fin n)} (hs : ∀ p q, clozelMatrix g⁻¹ p q ≠ 0 → p = τ q)
    {X : (clozelNoncompactZero n).lieAlgebra} (hX : X ∈ clozelCartan n) :
    (clozelNoncompactZero n).adjoint g X ∈ clozelCartan n := by
  rw [mem_clozelCartan, clozelMatrix_adjoint, ← (Matrix.isDiag_iff_diagonal_diag _).mp hX]
  exact conj_diagonal_isDiag (clozelMatrix_mul_inv g) hs _

/-- If the matrix of `w` is monomial, `Ad(w)⁻¹` maps `𝔱` into itself. -/
theorem adjoint_inv_mem_clozelCartan_of_support {w : (clozelNoncompactUnitary n).zeroGroup}
    {τ : Equiv.Perm (Fin n)} (hs : ∀ p q, clozelMatrix w p q ≠ 0 → p = τ q) :
    ∀ X ∈ clozelCartan n, (clozelNoncompactZero n).adjoint w⁻¹ X ∈ clozelCartan n :=
  fun _ hX => adjoint_mem_clozelCartan_of_support (g := w⁻¹) (by rwa [inv_inv]) hX

/-- **An element with monomial matrix normalizes `B`**: it lies in `N_{G⁰}(B)`. -/
theorem mem_weylNormalizer_of_support (hn : 0 < n) {w : (clozelNoncompactUnitary n).zeroGroup}
    {τ : Equiv.Perm (Fin n)} (hs : ∀ p q, clozelMatrix w p q ≠ 0 → p = τ q) :
    w ∈ weylNormalizer (Subgroup.connectedComponentOfOne _)
      ((clozelNoncompactZero n).compactCartanSubgroup (clozelCartan n)) := by
  have := connectedSpace_clozelNoncompactUnitary_zeroGroup hn
  have hconn : ∀ g : (clozelNoncompactUnitary n).zeroGroup,
      g ∈ Subgroup.connectedComponentOfOne (clozelNoncompactUnitary n).zeroGroup := fun g => by
    change g ∈ connectedComponent (1 : (clozelNoncompactUnitary n).zeroGroup)
    exact isPreconnected_univ.subset_connectedComponent (Set.mem_univ _) (Set.mem_univ g)
  have h1 : ∀ X ∈ clozelCartan n, (clozelNoncompactZero n).adjoint w X ∈ clozelCartan n :=
    fun _ hX => adjoint_mem_clozelCartan_of_support
      (support_of_mul_eq_one (clozelMatrix_inv_mul w) hs) hX
  have h2 := adjoint_inv_mem_clozelCartan_of_support hs
  have hinv : ∀ Y, (clozelNoncompactZero n).adjoint w⁻¹ ((clozelNoncompactZero n).adjoint w Y) =
      Y := fun Y => by
    rw [← LinearEquiv.mul_apply, ← map_mul, inv_mul_cancel, map_one]
    rfl
  have hinv' : ∀ Y, (clozelNoncompactZero n).adjoint w ((clozelNoncompactZero n).adjoint w⁻¹ Y) =
      Y := fun Y => by
    rw [← LinearEquiv.mul_apply, ← map_mul, mul_inv_cancel, map_one]
    rfl
  refine ⟨hconn w, Subgroup.mem_normalizer_iff.mpr fun b => ?_⟩
  simp only [RealReductiveGroup.mem_compactCartanSubgroup]
  constructor
  · rintro ⟨-, hb⟩
    refine ⟨hconn _, fun X hX => ?_⟩
    rw [map_mul, map_mul, LinearEquiv.mul_apply, LinearEquiv.mul_apply, hb _ (h2 X hX), hinv']
  · rintro ⟨-, hb⟩
    refine ⟨hconn _, fun X hX => ?_⟩
    have e := hb _ (h1 X hX)
    rw [map_mul, map_mul, LinearEquiv.mul_apply, LinearEquiv.mul_apply, hinv] at e
    exact ((clozelNoncompactZero n).adjoint w).injective e

/-- **The action of an element with monomial matrix on forms**: if `w_pq = 0` unless
`p = τ q`, then `w · cartanForm ν = cartanForm (ν ∘ τ⁻¹)`. -/
theorem weylAct_cartanForm_of_support {w : (clozelNoncompactUnitary n).zeroGroup}
    (hw : ∀ X ∈ clozelCartan n, (clozelNoncompactZero n).adjoint w⁻¹ X ∈ clozelCartan n)
    {τ : Equiv.Perm (Fin n)} (hs : ∀ p q, clozelMatrix w p q ≠ 0 → p = τ q) (ν : Fin n → ℂ) :
    (clozelNoncompactZero n).weylAct (clozelCartan n) w hw (cartanForm ν) =
      cartanForm (ν ∘ τ.symm) := by
  refine LinearMap.ext fun X => ?_
  have hX : Matrix.diagonal (Matrix.diag (((X : (clozelNoncompactZero n).lieAlgebra) : 𝕄 n) ())) =
      ((X : (clozelNoncompactZero n).lieAlgebra) : 𝕄 n) () :=
    (Matrix.isDiag_iff_diagonal_diag _).mp X.2
  have key : ∀ j, (((clozelNoncompactZero n).adjoint w⁻¹
      (X : (clozelNoncompactZero n).lieAlgebra) : (clozelNoncompactZero n).lieAlgebra) : 𝕄 n)
        () j j = ((X : (clozelNoncompactZero n).lieAlgebra) : 𝕄 n) () (τ j) (τ j) := by
    intro j
    rw [clozelMatrix_adjoint, inv_inv, ← hX, conj_diagonal_apply_self (clozelMatrix_inv_mul w) hs]
    exact (Matrix.diagonal_apply_eq _ _).symm
  rw [RealReductiveGroup.weylAct_apply, cartanForm_apply, cartanForm_apply,
    ← Equiv.sum_comp τ (fun k => (ν ∘ τ.symm) k *
      ((X : (clozelNoncompactZero n).lieAlgebra) : 𝕄 n) () k k)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Function.comp_apply, Equiv.symm_apply_apply]
  exact congrArg (ν j * ·) (key j)

/-! ## Permutation matrices -/

/-- The permutation matrix of `σ` has entries `P_pq = 0` unless `p = σ q`. -/
theorem signaturePermutationUnit_support (σ : Equiv.Perm (Fin n)) (p q : Fin n)
    (h : (signaturePermutationUnit σ).val p q ≠ 0) : p = σ q := by
  change (σ⁻¹).permMatrix ℂ p q ≠ 0 at h
  rw [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply] at h
  split_ifs at h with hq
  · simp only [Equiv.toPEquiv_apply, Option.mem_def, Option.some.injEq] at hq
    rw [← hq]
    simp
  · exact absurd rfl h

/-- A permutation matrix preserving the signature blocks is unitary for `J`. -/
theorem permutationUnit_mem_unitary (σ : Equiv.Perm (Fin n))
    (hσ : ∀ k, (σ k).val < n - 1 ↔ k.val < n - 1) :
    (MulEquiv.piUnits.symm fun _ : Unit => signaturePermutationUnit σ : (𝕄 n)ˣ) ∈
      (ClozelRealPlace.noncompactInvolution n).unitary := by
  rw [AlgebraInvolution.mem_unitary_iff]
  funext u
  change (signaturePermutationUnit σ).val * (signatureMatrix n (n - 1) *
    (signaturePermutationUnit σ).valᴴ * signatureMatrix n (n - 1)) = 1
  have hg : (signaturePermutationUnit σ).valᴴ * signatureMatrix n (n - 1) *
      (signaturePermutationUnit σ).val = signatureMatrix n (n - 1) := by
    rw [signatureMatrix, signaturePermutationUnit_gram]
    congr 1
    funext k
    exact if_congr (hσ k) rfl rfl
  apply mul_eq_one_comm.mpr
  calc signatureMatrix n (n - 1) * (signaturePermutationUnit σ).valᴴ *
        signatureMatrix n (n - 1) * (signaturePermutationUnit σ).val
      = signatureMatrix n (n - 1) * ((signaturePermutationUnit σ).valᴴ *
          signatureMatrix n (n - 1) * (signaturePermutationUnit σ).val) := by
        simp only [mul_assoc]
    _ = 1 := by rw [hg, signatureMatrix_sq]

/-- **The Weyl element of a signature-preserving permutation** `σ`: its permutation matrix,
as an element of `⁰G = U(n - 1, 1)`. -/
def clozelWeylElement (σ : Equiv.Perm (Fin n)) (hσ : ∀ k, (σ k).val < n - 1 ↔ k.val < n - 1) :
    (clozelNoncompactUnitary n).zeroGroup :=
  ⟨⟨MulEquiv.piUnits.symm fun _ : Unit => signaturePermutationUnit σ,
    permutationUnit_mem_unitary σ hσ⟩, by
    rw [clozelNoncompactUnitary_zeroGroup]
    exact Subgroup.mem_top _⟩

theorem clozelMatrix_clozelWeylElement (σ : Equiv.Perm (Fin n))
    (hσ : ∀ k, (σ k).val < n - 1 ↔ k.val < n - 1) :
    clozelMatrix (clozelWeylElement σ hσ) = (signaturePermutationUnit σ).val :=
  rfl

/-! ## Weyl conjugacy -/

/-- **Weyl conjugacy of forms on `𝔱`**: for `0 < n`, `cartanForm ν` and `cartanForm ν'` are
Weyl conjugate under `N_{G⁰}(B)` if and only if `ν = ν' ∘ σ` for a permutation `σ` preserving
the signature blocks `{k | k < n - 1}` and `{n - 1}`. -/
theorem isWeylConjugate_cartanForm_iff (hn : 0 < n) (ν ν' : Fin n → ℂ) :
    (clozelNoncompactZero n).IsWeylConjugate (clozelCartan n) (cartanForm ν) (cartanForm ν') ↔
      ∃ σ : Equiv.Perm (Fin n), (∀ k, (σ k).val < n - 1 ↔ k.val < n - 1) ∧ ν = ν' ∘ σ := by
  constructor
  · rintro ⟨w, -, hw, hν'⟩
    obtain ⟨τ, hs⟩ := exists_support_of_adjoint_inv_mem hw
    refine ⟨τ, signature_iff_of_monomial hs (apply_perm_ne_zero (clozelMatrix_inv_mul w) hs)
      (clozelMatrix_mul_signatureMatrix_mul_conjTranspose w), ?_⟩
    rw [weylAct_cartanForm_of_support hw hs] at hν'
    rw [cartanForm_injective hν']
    funext k
    simp
  · rintro ⟨σ, hσ, rfl⟩
    have hs : ∀ p q, clozelMatrix (clozelWeylElement σ hσ) p q ≠ 0 → p = σ q :=
      signaturePermutationUnit_support σ
    refine ⟨clozelWeylElement σ hσ, mem_weylNormalizer_of_support hn hs,
      adjoint_inv_mem_clozelCartan_of_support hs, ?_⟩
    rw [weylAct_cartanForm_of_support _ hs]
    congr 1
    funext k
    simp

end Langlands.RealReductive
