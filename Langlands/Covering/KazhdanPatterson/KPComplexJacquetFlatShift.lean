import Langlands.Covering.KazhdanPatterson.KPComplexJacquetChamberTerms

/-!
# Shifting the parameter of a flat family by a Gram product

For a flat family `F` and `m : ℕ`, `F_s = H^m · F_{s - Δ}` with `H(g) = ∏_{i ≤ n} G_i(g, ḡ)` the
product of the Gram determinants of the last rows and `Δ_l = m (l + 1)`; on the open cell
`x ↦ H(w₀⁻¹ n(x))` is a polynomial in the coordinates and their conjugates. See the paired
Markdown.
-/

noncomputable section

open scoped ComplexConjugate Manifold ContDiff Matrix.Norms.Operator

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.KazhdanPatterson.SeminormBound

open Langlands.Archimedean Langlands.GeneralLinear
open Langlands.KazhdanPatterson.WeightedPolynomial
open Langlands.Global.RankinSelbergGlobal.ComplexJacquetChamberHolomorphic (compactSection)
open Langlands.Archimedean.ComplexGramFormula (gram paddedGram gram_mul_conj
  isUpperTriangular_diagonal_mul diagonal_mul_apply_self mul_conj_transpose_eq_one_of_mem)

variable {n : ℕ}

local notation "M" => Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ
local notation "G" => Langlands.GeneralLinear (n + 1) ℂ
local notation "P" => Fin (n + 1) → ℂ

/-! ### The Gram product -/

/-- The product `∏_{i ≤ n} G_i(g, ḡ)` of the Gram determinants of the rows `i, …, n` of `g`. -/
def shiftFn (g : G) : ℂ := ∏ i : Fin (n + 1), gram (i : ℕ) (g : M) ((g : M).map (starRingEnd ℂ))

theorem card_filter_le (l : Fin (n + 1)) :
    (Finset.univ.filter fun i : Fin (n + 1) => (i : ℕ) ≤ (l : ℕ)).card = (l : ℕ) + 1 := by
  have h : (Finset.univ.filter fun i : Fin (n + 1) => (i : ℕ) ≤ (l : ℕ)) = Finset.Iic l := by
    ext i
    simp
  rw [h, Fin.card_Iic]

theorem shiftFn_iwasawa (a : Fin (n + 1) → ℂˣ) (u : upperUnipotent (n + 1) ℂ) {κ : G}
    (hκ : κ ∈ unitaryCompact ℂ (n + 1)) :
    shiftFn (Iwasawa.diagonalUnits a * (u : G) * κ) =
      ∏ l : Fin (n + 1), ((‖(a l : ℂ)‖ ^ 2 : ℝ) : ℂ) ^ ((l : ℕ) + 1) := by
  unfold shiftFn
  rw [ComplexPrincipalSeriesExtension.val_iwasawa]
  simp only [gram_mul_conj (isUpperTriangular_diagonal_mul a u)
    (mul_conj_transpose_eq_one_of_mem hκ)]
  have hdt : ∀ i : ℕ, ((‖GramFormula.diagonalTail i (Matrix.diagonal (fun l => (a l : ℂ)) *
      ((u : G) : M))‖ ^ 2 : ℝ) : ℂ) =
        ∏ l : Fin (n + 1), if i ≤ (l : ℕ) then ((‖(a l : ℂ)‖ ^ 2 : ℝ) : ℂ) else 1 := by
    intro i
    rw [GramFormula.diagonalTail, norm_prod, ← Finset.prod_pow, Complex.ofReal_prod]
    refine Finset.prod_congr rfl fun l _ => ?_
    split_ifs <;> simp
  simp only [hdt]
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun l _ => ?_
  rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const, card_filter_le]

/-- The shift `Δ_l = m (l + 1)`. -/
def shiftVec (m : ℕ) : P := fun l => ((m * ((l : ℕ) + 1) : ℕ) : ℂ)

/-- **The flat shift.** -/
theorem flat_shift {k : Fin (n + 1) → ℤ} {F : P → G → ℂ} (hF : IsKPComplexFlatFamily k F)
    (m : ℕ) (s : P) (x : G) : F s x = shiftFn x ^ m * F (s - shiftVec m) x := by
  have hprof : profile (F s) = profile (F (s - shiftVec m)) :=
    funext fun κ => hF.2 _ _ _ κ.2
  rw [← compactSection_profile (hF.1 s), ← compactSection_profile (hF.1 (s - shiftVec m)), hprof]
  obtain ⟨a, u, κ, hκ, rfl⟩ :=
    ComplexDuality.exists_diagonalUnits_mul_upperUnipotent_mul_unitary x
  rw [compactSection_iwasawa _ _ a u hκ, compactSection_iwasawa _ _ a u hκ, shiftFn_iwasawa a u hκ,
    ← mul_assoc]
  congr 1
  rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun l _ => ?_
  have hz : ((‖(a l : ℂ)‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast pow_ne_zero 2 (norm_ne_zero_iff.mpr (a l).ne_zero)
  have hexp : GramFormula.shiftedExponent (n + 1) (kpExponent (s - shiftVec m)) l =
      GramFormula.shiftedExponent (n + 1) (kpExponent s) l - ((m * ((l : ℕ) + 1) : ℕ) : ℂ) := by
    simp only [GramFormula.shiftedExponent, kpExponent, l.isLt, ↓reduceDIte, Fin.eta, Pi.sub_apply,
      shiftVec]
    ring
  rw [hexp, Complex.cpow_sub _ _ hz, Complex.cpow_natCast, ← pow_mul, mul_comm ((l : ℕ) + 1) m]
  have hN : ((‖(a l : ℂ)‖ ^ 2 : ℝ) : ℂ) ^ (m * ((l : ℕ) + 1)) ≠ 0 := pow_ne_zero _ hz
  field_simp

/-! ### The Gram product on the open cell is a polynomial -/

/-- A Gram determinant commutes with ring homomorphisms. -/
theorem map_gram {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (i : ℕ)
    (A B : Matrix (Fin (n + 1)) (Fin (n + 1)) R) :
    f (gram i A B) = gram i (f.mapMatrix A) (f.mapMatrix B) := by
  unfold gram
  rw [RingHom.map_det]
  congr 1
  ext p q
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, paddedGram, Matrix.of_apply]
  split_ifs
  · simp [Matrix.mul_apply, map_sum, Matrix.transpose_apply]
  · simp only [Matrix.one_apply]
    split_ifs <;> simp

/-- The matrix of `w₀⁻¹ = w₀`. -/
abbrev wlMat (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  ((weylLong (n + 1) ℂ : Langlands.GeneralLinear (n + 1) ℂ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)

theorem wlMat_map_conj : (wlMat n).map (starRingEnd ℂ) = wlMat n := by
  ext i j
  simp only [Matrix.map_apply, wlMat, weylLong_entry]
  split_ifs <;> simp

/-- `x ↦ H(w₀⁻¹ n(x))` as a polynomial function. -/
def shiftPoly (n : ℕ) : PolyFun (n + 1) :=
  ∏ i : Fin (n + 1), gram (i : ℕ) (constMat (wlMat n) * nHat false)
    (constMat (wlMat n) * nHat true)

theorem shiftPoly_apply (x : Coord (n + 1) → ℂ) :
    shiftPoly n x = shiftFn (weylLong (n + 1) ℂ * unip x) := by
  have h := map_prod (Pi.evalRingHom (fun _ : Coord (n + 1) → ℂ => ℂ) x)
    (fun i : Fin (n + 1) => gram (i : ℕ) (constMat (wlMat n) * nHat false)
      (constMat (wlMat n) * nHat true)) Finset.univ
  simp only [Pi.evalRingHom_apply] at h
  rw [shiftPoly, Finset.prod_apply, shiftFn]
  refine Finset.prod_congr rfl fun i _ => ?_
  have hf := map_gram (Pi.evalRingHom (fun _ : Coord (n + 1) → ℂ => ℂ) x) (i : ℕ)
    (constMat (wlMat n) * nHat false) (constMat (wlMat n) * nHat true)
  simp only [Pi.evalRingHom_apply] at hf
  rw [hf]
  change gram (i : ℕ) (evalMat x _) (evalMat x _) = _
  rw [map_mul, map_mul, evalMat_constMat, evalMat_nHat_false, evalMat_nHat_true, Units.val_mul,
    unip_val, Matrix.map_mul, wlMat_map_conj]

/-! ### Weight bounds for matrices of polynomials -/

/-- All entries of `A` have weight at most `W`. -/
def EntryIn (W : ℤ) (A : Matrix (Fin (n + 1)) (Fin (n + 1)) (PolyFun (n + 1))) : Prop :=
  ∀ p q, A p q ∈ wS (n + 1) W

theorem entryIn_constMat (X : M) {W : ℤ} (hW : 0 ≤ W) : EntryIn W (constMat X) :=
  fun p q => const_mem_weightSpace _ (X p q) hW

theorem entryIn_nHat (ε : Bool) : EntryIn (n : ℤ) (nHat (r := n + 1) ε) := by
  intro p q
  refine weightSpace_mono _ ?_ (isWMat_nHat ε p q)
  have := q.isLt
  omega

theorem EntryIn.mul {W₁ W₂ : ℤ} {A B : Matrix (Fin (n + 1)) (Fin (n + 1)) (PolyFun (n + 1))}
    (hA : EntryIn W₁ A) (hB : EntryIn W₂ B) : EntryIn (W₁ + W₂) (A * B) := by
  intro p q
  rw [Matrix.mul_apply]
  exact Submodule.sum_mem _ fun j _ => mul_mem_weightSpace _ (hA p j) (hB j q)

theorem EntryIn.transpose {W : ℤ} {A : Matrix (Fin (n + 1)) (Fin (n + 1)) (PolyFun (n + 1))}
    (hA : EntryIn W A) : EntryIn W A.transpose := fun p q => hA q p

theorem entryIn_paddedGram {W : ℤ} (hW : 0 ≤ W) (i : ℕ)
    {A B : Matrix (Fin (n + 1)) (Fin (n + 1)) (PolyFun (n + 1))} (hA : EntryIn W A)
    (hB : EntryIn W B) : EntryIn (W + W) (paddedGram i A B) := by
  intro p q
  simp only [paddedGram, Matrix.of_apply]
  split_ifs
  · exact (hA.mul hB.transpose) p q
  · rw [Matrix.one_apply]
    split_ifs
    · exact one_mem_weightSpace _ (by omega)
    · exact Submodule.zero_mem _

theorem prod_mem_wS {ι : Type*} (s : Finset ι) {f : ι → PolyFun (n + 1)} {W : ℤ}
    (hf : ∀ i ∈ s, f i ∈ wS (n + 1) W) : ∏ i ∈ s, f i ∈ wS (n + 1) (s.card * W) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using one_mem_weightSpace (coordHt (r := n + 1)) (le_refl 0)
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi]
    have h := mul_mem_weightSpace _ (hf i (Finset.mem_insert_self i s))
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))
    refine weightSpace_mono _ (le_of_eq ?_) h
    push_cast
    ring

theorem det_mem_wS {W : ℤ}
    {A : Matrix (Fin (n + 1)) (Fin (n + 1)) (PolyFun (n + 1))} (hA : EntryIn W A) :
    A.det ∈ wS (n + 1) ((n + 1 : ℕ) * W) := by
  rw [Matrix.det_apply]
  refine Submodule.sum_mem _ fun σ _ => ?_
  rw [Units.smul_def]
  refine Submodule.smul_of_tower_mem _ _ ?_
  have h := prod_mem_wS (Finset.univ : Finset (Fin (n + 1))) fun i _ => hA (σ i) i
  simpa using h

theorem shiftPoly_mem : shiftPoly n ∈ polySpace (coordHt (r := n + 1)) := by
  have hA : ∀ ε : Bool, EntryIn (0 + (n : ℤ)) (constMat (wlMat n) * nHat ε) := fun ε =>
    (entryIn_constMat _ le_rfl).mul (entryIn_nHat ε)
  have hW : (0 : ℤ) ≤ 0 + n := by omega
  have hP : ∀ i : Fin (n + 1), gram (i : ℕ) (constMat (wlMat n) * nHat false)
      (constMat (wlMat n) * nHat true) ∈ wS (n + 1) ((n + 1 : ℕ) * ((0 + n) + (0 + n))) :=
    fun i => det_mem_wS (entryIn_paddedGram hW (i : ℕ) (hA false) (hA true))
  exact mem_polySpace_of_mem _ (prod_mem_wS Finset.univ fun i _ => hP i)

theorem shiftPoly_pow_mem (m : ℕ) : shiftPoly n ^ m ∈ polySpace (coordHt (r := n + 1)) := by
  obtain ⟨W, hW⟩ := exists_weight_of_mem_polySpace _ (shiftPoly_mem (n := n))
  exact mem_polySpace_of_mem _ (pow_mem_weightSpace _ hW (by positivity) m)

/-- **The flat shift on the open cell.** -/
theorem nPic_flat_shift {k : Fin (n + 1) → ℤ} {F : P → G → ℂ} (hF : IsKPComplexFlatFamily k F)
    (m : ℕ) (s : P) (x : Coord (n + 1) → ℂ) :
    nPic (F s) x = (shiftPoly n ^ m) x * nPic (F (s - shiftVec m)) x := by
  rw [nPic, flat_shift hF m s, Pi.pow_apply, shiftPoly_apply]
  rfl

end Langlands.KazhdanPatterson.SeminormBound
