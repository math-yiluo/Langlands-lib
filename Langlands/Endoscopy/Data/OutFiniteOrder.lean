import Langlands.Endoscopy.Data.OutCentralizerCore
import Langlands.Endoscopy.Data.OutFinitePattern
import Langlands.Representation.Jacquet.CoprimeBlockConjugation
import Langlands.Shimura.Unitary.SignatureSimilitudeDeformation
import Mathlib.LinearAlgebra.Lagrange

/-! # A finite-order replacement for a semisimple element

For a semisimple `s ∈ GL_n(ℂ)` this module constructs `d ∈ GL_n(ℂ)` of finite order such that
conjugation by `d` is a polynomial with complex coefficients in conjugation by `s`, and every
matrix commuting with `d` commutes with `s`. It then derives the consequences used for a closed
connected subgroup `G` normalized by `s`: `d` normalizes `G`, and if `c ∈ G` satisfies
`c s c⁻¹ = z s` with `z` central in `G`, then the commutator `c d c⁻¹ d⁻¹` is central in `G`.
-/

noncomputable section
set_option autoImplicit false

open Matrix NormedSpace Langlands.LinearLieGroup Polynomial

namespace Langlands.Endoscopy.Data.OutKernel

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

variable {n : ℕ}

local notation "𝕄" => Matrix (Fin n) (Fin n) ℂ

/-- A semisimple element of `GL_n(ℂ)` is conjugate to a diagonal matrix. -/
theorem exists_conj_diagonalUnits {s : GL (Fin n) ℂ}
    (hs : Module.End.IsSemisimple (Matrix.toLin' s.val)) :
    ∃ (P : GL (Fin n) ℂ) (lam : Fin n → ℂˣ),
      s = P * Langlands.GeneralLinear.Iwasawa.diagonalUnits lam * P⁻¹ := by
  have hsq := hs.minpoly_squarefree
  rw [Matrix.minpoly_toLin'] at hsq
  have hsep : (minpoly ℂ s.val).Separable := PerfectField.separable_iff_squarefree.2 hsq
  obtain ⟨P, lam, h, -⟩ := Langlands.Jacquet.exists_conj_diagonal_of_splits s (minpoly ℂ s.val)
    (minpoly.ne_zero (Algebra.IsIntegral.isIntegral _)) (IsAlgClosed.splits _)
    (nodup_roots hsep) (minpoly.aeval ℂ _)
  refine ⟨P, lam, ?_⟩
  rw [← h]
  group

private lemma diag_conj_apply (a : Fin n → ℂˣ) (Y : 𝕄) (i j : Fin n) :
    conjLin (Langlands.GeneralLinear.Iwasawa.diagonalUnits a) Y i j = (a i : ℂ) * Y i j * ((a j : ℂ))⁻¹ := by
  rw [conjLin_apply, ← map_inv, Langlands.GeneralLinear.Iwasawa.diagonalUnits_val,
    Langlands.GeneralLinear.Iwasawa.diagonalUnits_val, mul_diagonal, diagonal_mul]
  simp

/-- Conjugation commutes with complex scalars. -/
theorem conjLin_complex_smul (d : GL (Fin n) ℂ) (c : ℂ) (X : 𝕄) :
    conjLin d (c • X) = c • conjLin d X := by
  simp only [conjLin_apply, Matrix.mul_smul, Matrix.smul_mul]

/-- A polynomial taking the prescribed values `ν i / ν j` at the ratios `λ i / λ j`, provided
these values only depend on the ratios. -/
private lemma exists_poly_ratio (lam ν : Fin n → ℂˣ)
    (h : ∀ i j k l, (lam i : ℂ) * lam l = lam j * lam k → (ν i : ℂ) * ν l = ν j * ν k) :
    ∃ p : ℂ[X], ∀ i j, p.eval ((lam i : ℂ) / lam j) = (ν i : ℂ) / ν j := by
  classical
  let ratio : Fin n × Fin n → ℂ := fun ij => (lam ij.1 : ℂ) / lam ij.2
  let r : ℂ → ℂ := fun x =>
    if hx : ∃ ij, ratio ij = x then (ν hx.choose.1 : ℂ) / ν hx.choose.2 else 0
  have key : ∀ ij kl : Fin n × Fin n, ratio ij = ratio kl →
      (ν ij.1 : ℂ) / ν ij.2 = (ν kl.1 : ℂ) / ν kl.2 := by
    rintro ⟨i, j⟩ ⟨k, l⟩ e
    have hj := (lam j).ne_zero
    have hl := (lam l).ne_zero
    have e' : (lam i : ℂ) * lam l = lam k * lam j := by
      simp only [ratio] at e
      field_simp at e
      linear_combination e
    have := h i k j l e'
    have hj' := (ν j).ne_zero
    have hl' := (ν l).ne_zero
    field_simp
    linear_combination this
  let S : Finset ℂ := Finset.univ.image ratio
  refine ⟨Lagrange.interpolate S id r, fun i j => ?_⟩
  have hmem : ratio (i, j) ∈ S := Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have hev := Lagrange.eval_interpolate_at_node (s := S) (v := id) r (Set.injOn_id _) hmem
  have hx : ∃ ij, ratio ij = ratio (i, j) := ⟨(i, j), rfl⟩
  change eval (ratio (i, j)) _ = _
  rw [show ratio (i, j) = id (ratio (i, j)) from rfl, hev]
  simp only [r, hx, ↓reduceDIte]
  exact key _ (i, j) hx.choose_spec

private lemma diag_conj_eq_sum (lam ν : Fin n → ℂˣ) (p : ℂ[X])
    (hp : ∀ i j, p.eval ((lam i : ℂ) / lam j) = (ν i : ℂ) / ν j) (Y : 𝕄) :
    conjLin (Langlands.GeneralLinear.Iwasawa.diagonalUnits ν) Y =
      ∑ k ∈ Finset.range (p.natDegree + 1),
        p.coeff k • conjLin (Langlands.GeneralLinear.Iwasawa.diagonalUnits lam ^ k) Y := by
  ext i j
  rw [Matrix.sum_apply]
  simp only [Matrix.smul_apply, smul_eq_mul, ← map_pow, diag_conj_apply]
  have hev := hp i j
  rw [eval_eq_sum_range] at hev
  have hj := (lam j).ne_zero
  have hj' := (ν j).ne_zero
  calc (ν i : ℂ) * Y i j * (ν j : ℂ)⁻¹ = ((ν i : ℂ) / ν j) * Y i j := by
        field_simp
    _ = _ := by
        rw [← hev, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => ?_
        simp only [Pi.pow_apply, Units.val_pow_eq_pow_val, div_pow]
        field_simp

/-- **Finite-order replacement.** For a semisimple `s ∈ GL_n(ℂ)` there is `d` of finite order such
that conjugation by `d` is a complex polynomial in conjugation by `s` and the centralizer of `d`
in the matrix algebra lies in that of `s`. -/
theorem exists_finiteOrder_replacement {s : GL (Fin n) ℂ}
    (hs : Module.End.IsSemisimple (Matrix.toLin' s.val)) :
    ∃ d : GL (Fin n) ℂ, ∃ m : ℕ, 0 < m ∧ d ^ m = 1 ∧
      (∃ (N : ℕ) (a : ℕ → ℂ), ∀ X : 𝕄,
        conjLin d X = ∑ k ∈ Finset.range N, a k • conjLin (s ^ k) X) ∧
      ∀ X : 𝕄, Commute X (d : 𝕄) → Commute X (s : 𝕄) := by
  obtain ⟨P, lam, rfl⟩ := exists_conj_diagonalUnits hs
  obtain ⟨m, hm, ν, hνm, h1, h2⟩ := exists_rootOfUnity_pattern lam
  have hν0 : ∀ i, ν i ≠ 0 := fun i h => by
    have := hνm i
    rw [h, zero_pow hm.ne'] at this
    exact zero_ne_one this
  let ν' : Fin n → ℂˣ := fun i => Units.mk0 (ν i) (hν0 i)
  have hν' : ∀ i, (ν' i : ℂ) = ν i := fun i => rfl
  obtain ⟨p, hp⟩ := exists_poly_ratio lam ν' (by simpa only [hν'] using h2)
  refine ⟨P * Langlands.GeneralLinear.Iwasawa.diagonalUnits ν' * P⁻¹, m, hm, ?_,
    ⟨p.natDegree + 1, p.coeff, fun X => ?_⟩, fun X hX => ?_⟩
  · rw [conj_pow, ← map_pow]
    have : ν' ^ m = 1 := funext fun i => Units.ext (by simp [ν', hνm i])
    rw [this, map_one, mul_one, mul_inv_cancel]
  · simp only [conjLin_mul_left]
    rw [diag_conj_eq_sum lam ν' p hp, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [conj_pow, conjLin_mul_left, conjLin_mul_left, conjLin_complex_smul]
  · have e1 : ((P * Langlands.GeneralLinear.Iwasawa.diagonalUnits ν' * P⁻¹ : GL (Fin n) ℂ) : 𝕄) =
        (P : 𝕄) * diagonal ν * ((P⁻¹ : GL (Fin n) ℂ) : 𝕄) := by
      simp only [Units.val_mul, Langlands.GeneralLinear.Iwasawa.diagonalUnits_val, hν']
    have e2 : ((P * Langlands.GeneralLinear.Iwasawa.diagonalUnits lam * P⁻¹ : GL (Fin n) ℂ) : 𝕄) =
        (P : 𝕄) * diagonal (fun i => (lam i : ℂ)) * ((P⁻¹ : GL (Fin n) ℂ) : 𝕄) := by
      simp only [Units.val_mul, Langlands.GeneralLinear.Iwasawa.diagonalUnits_val]
    unfold Commute SemiconjBy at hX ⊢
    rw [e1, Langlands.Shimura.commute_conj_diagonal_iff] at hX
    rw [e2, Langlands.Shimura.commute_conj_diagonal_iff]
    intro i j hij
    exact hX i j fun h => hij ((h1 i j).2 h)

/-- Conjugation by the powers of `s` preserves an `s`-stable subspace. -/
theorem conjLin_pow_mem {V : Submodule ℝ 𝕄} {s : GL (Fin n) ℂ}
    (hs : ∀ X ∈ V, conjLin s X ∈ V) (k : ℕ) {X : 𝕄} (hX : X ∈ V) : conjLin (s ^ k) X ∈ V := by
  induction k generalizing X with
  | zero => rwa [pow_zero, conjLin_one]
  | succ k ih => rw [pow_succ, conjLin_mul_left]; exact ih (hs X hX)

/-- A complex polynomial in conjugation by `s` preserves every complex `s`-stable subspace. -/
theorem conjLin_mem_of_sum {V : Submodule ℝ 𝕄} (hI : ∀ X ∈ V, Complex.I • X ∈ V)
    {s d : GL (Fin n) ℂ} (hs : ∀ X ∈ V, conjLin s X ∈ V) {N : ℕ} {a : ℕ → ℂ}
    (hd : ∀ X : 𝕄, conjLin d X = ∑ k ∈ Finset.range N, a k • conjLin (s ^ k) X)
    {X : 𝕄} (hX : X ∈ V) : conjLin d X ∈ V := by
  rw [hd]
  refine Submodule.sum_mem _ fun k _ => ?_
  exact (mem_complexLie (h := hI)).1
    ((complexLie V hI).smul_mem (a k) ((mem_complexLie (h := hI)).2 (conjLin_pow_mem hs k hX)))

/-- An element whose conjugation preserves the Lie algebra of a closed connected subgroup
normalizes the subgroup, since the exponentials of the Lie algebra generate it. -/
theorem conj_mem_of_conjLin_mem {G : Subgroup (GL (Fin n) ℂ)}
    (hGc : IsClosed (G : Set (GL (Fin n) ℂ))) (hGconn : IsConnected (G : Set (GL (Fin n) ℂ)))
    {d : GL (Fin n) ℂ} (hd : ∀ X ∈ lieSubmodule G hGc, conjLin d X ∈ lieSubmodule G hGc)
    {g : GL (Fin n) ℂ} (hg : g ∈ G) : d * g * d⁻¹ ∈ G := by
  have h := isExpLieAlgebra_of_isClosed G hGc
  have : ConnectedSpace G := isConnected_iff_connectedSpace.mp hGconn
  have hk' : (⟨g, hg⟩ : G) ∈ Subgroup.closure (Set.range h.expG) := by
    rw [h.closure_range_expG]
    show (⟨g, hg⟩ : G) ∈ connectedComponent (1 : G)
    rw [PreconnectedSpace.connectedComponent_eq_univ]
    trivial
  have key : ∀ k : G, k ∈ Subgroup.closure (Set.range h.expG) →
      d * (k : GL (Fin n) ℂ) * d⁻¹ ∈ G := by
    intro k hk
    induction hk using Subgroup.closure_induction with
    | mem x hx =>
      obtain ⟨X, rfl⟩ := hx
      have e : ((h.expG X : G) : GL (Fin n) ℂ) = expUnit 𝕄 (X : 𝕄) := Units.ext (h.coe_expG X)
      have h1 := (mem_lieSubmodule hGc).1 (hd X X.2) 1
      rw [one_smul, expUnit_conjLin, ← e] at h1
      exact h1
    | one =>
      rw [OneMemClass.coe_one, mul_one, mul_inv_cancel]
      exact G.one_mem
    | mul x y _ _ hx hy =>
      have e : d * ((x * y : G) : GL (Fin n) ℂ) * d⁻¹ =
          d * (x : GL (Fin n) ℂ) * d⁻¹ * (d * (y : GL (Fin n) ℂ) * d⁻¹) := by
        rw [Subgroup.coe_mul]; group
      rw [e]
      exact G.mul_mem hx hy
    | inv x _ hx =>
      have e : d * ((x⁻¹ : G) : GL (Fin n) ℂ) * d⁻¹ = (d * (x : GL (Fin n) ℂ) * d⁻¹)⁻¹ := by
        rw [Subgroup.coe_inv]; group
      rw [e]
      exact G.inv_mem hx
  exact key ⟨g, hg⟩ hk'

/-- A unit commuting with the closed subgroup `G` fixes its Lie algebra under conjugation. -/
theorem conjLin_eq_of_commute {G : Subgroup (GL (Fin n) ℂ)}
    (hGc : IsClosed (G : Set (GL (Fin n) ℂ))) {z : GL (Fin n) ℂ}
    (hz : ∀ g ∈ G, Commute (g : 𝕄) (z : 𝕄)) {X : 𝕄} (hX : X ∈ lieSubmodule G hGc) :
    conjLin z X = X := by
  have hc := commute_of_mem_lieSubmodule hGc hz hX
  rw [conjLin_apply, hc.eq, mul_assoc, Units.mul_inv, mul_one]

/-- If `c s c⁻¹ = z s` with `z` central in `G`, then conjugations by `c` and `s` commute on the
Lie algebra of `G`, provided both preserve it. -/
theorem conjLin_comm_of_conj_eq {G : Subgroup (GL (Fin n) ℂ)}
    (hGc : IsClosed (G : Set (GL (Fin n) ℂ))) {s c z : GL (Fin n) ℂ}
    (hz : ∀ g ∈ G, Commute (g : 𝕄) (z : 𝕄)) (hcs : c * s * c⁻¹ = z * s)
    (hsG : ∀ X ∈ lieSubmodule G hGc, conjLin s X ∈ lieSubmodule G hGc)
    (hcG : ∀ X ∈ lieSubmodule G hGc, conjLin c X ∈ lieSubmodule G hGc)
    {X : 𝕄} (hX : X ∈ lieSubmodule G hGc) :
    conjLin c (conjLin s X) = conjLin s (conjLin c X) := by
  have e : c * s = z * s * c := by rw [← hcs]; group
  rw [← conjLin_mul_left, e, conjLin_mul_left, conjLin_mul_left,
    conjLin_eq_of_commute hGc hz (hsG _ (hcG X hX))]

/-- Conjugation by `c` commutes with every complex polynomial in conjugation by `s` on a complex
subspace preserved by both, when it commutes with conjugation by `s` there. -/
theorem conjLin_comm_of_sum {V : Submodule ℝ 𝕄} {s c d : GL (Fin n) ℂ}
    (hs : ∀ X ∈ V, conjLin s X ∈ V)
    (hcs : ∀ X ∈ V, conjLin c (conjLin s X) = conjLin s (conjLin c X)) {N : ℕ} {a : ℕ → ℂ}
    (hd : ∀ X : 𝕄, conjLin d X = ∑ k ∈ Finset.range N, a k • conjLin (s ^ k) X)
    {X : 𝕄} (hX : X ∈ V) : conjLin c (conjLin d X) = conjLin d (conjLin c X) := by
  have hk : ∀ k : ℕ, ∀ Y ∈ V, conjLin c (conjLin (s ^ k) Y) = conjLin (s ^ k) (conjLin c Y) := by
    intro k
    induction k with
    | zero => intro Y _; rw [pow_zero, conjLin_one, conjLin_one]
    | succ k ih =>
      intro Y hY
      rw [pow_succ, conjLin_mul_left, conjLin_mul_left, ih _ (hs Y hY), hcs Y hY]
  rw [hd, hd, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [conjLin_complex_smul, hk k X hX]

/-- **Central commutator.** Let `G` be a closed connected subgroup whose Lie algebra is complex,
normalized by `s`, and let `d` have finite order with conjugation by `d` a complex polynomial in
conjugation by `s`. If `c ∈ G` and `c s c⁻¹ = z s` with `z` commuting with `G`, then
`c d c⁻¹ d⁻¹` lies in `G` and commutes with every element of `G`. -/
theorem commutator_central {G : Subgroup (GL (Fin n) ℂ)}
    (hGc : IsClosed (G : Set (GL (Fin n) ℂ))) (hGconn : IsConnected (G : Set (GL (Fin n) ℂ)))
    (hGi : ∀ X ∈ lieSubmodule G hGc, Complex.I • X ∈ lieSubmodule G hGc)
    {s d c z : GL (Fin n) ℂ} (hsG : ∀ g ∈ G, s * g * s⁻¹ ∈ G) {N : ℕ} {a : ℕ → ℂ}
    (hd : ∀ X : 𝕄, conjLin d X = ∑ k ∈ Finset.range N, a k • conjLin (s ^ k) X)
    {m : ℕ} (hm : 0 < m) (hdm : d ^ m = 1) (hc : c ∈ G)
    (hz : ∀ g ∈ G, Commute (g : 𝕄) (z : 𝕄)) (hcs : c * s * c⁻¹ = z * s) :
    c * d * c⁻¹ * d⁻¹ ∈ G ∧ ∀ g ∈ G, Commute (c * d * c⁻¹ * d⁻¹) g := by
  set 𝔤 := lieSubmodule G hGc
  have hsL : ∀ X ∈ 𝔤, conjLin s X ∈ 𝔤 := fun X hX => conjLin_mem_lieSubmodule hGc hsG hX
  have hdL : ∀ X ∈ 𝔤, conjLin d X ∈ 𝔤 := fun X hX => conjLin_mem_of_sum hGi hsL hd hX
  have hdG : ∀ g ∈ G, d * g * d⁻¹ ∈ G := fun g hg => conj_mem_of_conjLin_mem hGc hGconn hdL hg
  have hcG' : ∀ g ∈ G, c * g * c⁻¹ ∈ G := fun g hg =>
    G.mul_mem (G.mul_mem hc hg) (G.inv_mem hc)
  have hciG : ∀ g ∈ G, c⁻¹ * g * c⁻¹⁻¹ ∈ G := fun g hg =>
    G.mul_mem (G.mul_mem (G.inv_mem hc) hg) (G.inv_mem (G.inv_mem hc))
  have hcL : ∀ X ∈ 𝔤, conjLin c X ∈ 𝔤 := fun X hX => conjLin_mem_lieSubmodule hGc hcG' hX
  have hciL : ∀ X ∈ 𝔤, conjLin c⁻¹ X ∈ 𝔤 := fun X hX => conjLin_mem_lieSubmodule hGc hciG hX
  have hdinv : d⁻¹ = d ^ (m - 1) := by
    rw [inv_eq_iff_mul_eq_one, ← pow_succ', Nat.sub_add_cancel hm, hdm]
  have hdiL : ∀ X ∈ 𝔤, conjLin d⁻¹ X ∈ 𝔤 := fun X hX => by
    rw [hdinv]; exact conjLin_pow_mem hdL _ hX
  have hcomm : ∀ X ∈ 𝔤, conjLin c (conjLin d X) = conjLin d (conjLin c X) := fun X hX =>
    conjLin_comm_of_sum hsL (fun Y hY => conjLin_comm_of_conj_eq hGc hz hcs hsL hcL hY) hd hX
  have hfix : ∀ X ∈ 𝔤, conjLin (c * d * c⁻¹ * d⁻¹) X = X := by
    intro X hX
    rw [conjLin_mul_left, conjLin_mul_left, conjLin_mul_left,
      hcomm _ (hciL _ (hdiL X hX)), ← conjLin_mul_left c c⁻¹, mul_inv_cancel, conjLin_one,
      ← conjLin_mul_left, mul_inv_cancel, conjLin_one]
  have hw : c * d * c⁻¹ * d⁻¹ ∈ G := by
    have e : c * d * c⁻¹ * d⁻¹ = c * (d * c⁻¹ * d⁻¹) := by group
    rw [e]
    exact G.mul_mem hc (hdG _ (G.inv_mem hc))
  refine ⟨hw, fun g hg => ?_⟩
  refine (commute_of_forall_commute_expUnit hGc hGconn hw (fun X hX => ?_) hg).symm
  have e := expUnit_conjLin (c * d * c⁻¹ * d⁻¹) X
  rw [hfix X hX] at e
  exact (mul_inv_eq_iff_eq_mul.1 e.symm).symm

end Langlands.Endoscopy.Data.OutKernel
