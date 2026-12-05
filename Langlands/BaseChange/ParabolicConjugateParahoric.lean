import Langlands.BaseChange.RepeatedBlockShape
import Langlands.BaseChange.KappaParabolicConstantTerm
import Langlands.Group.GL.Blocks
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-! # Parabolic elements with a conjugate in a parahoric coset of a power of `ζ`

An element `p` of the standard parabolic subgroup `P(λ)` of `GL_n(F)` some conjugate of which lies
in a standard parahoric subgroup has diagonal blocks of unit determinant. Consequently, if a
conjugate of `p` lies in `ζ^{sd} I_{α^e}` (with `e s = n`, `α^e` the shape `α` repeated `e`
times and `ζ` the element normalizing the Iwahori subgroup), then
`e · ord(det p_i) = d · λ_i` for every block `i` of `λ`; if moreover `d` and `e` are coprime,
`e` divides every `λ_i`. This is the support statement behind Waldspurger's lemma IV 3 (ii)
(*Sur les intégrales orbitales tordues pour les groupes linéaires: un lemme fondamental*,
Canad. J. Math. 43 (1991)): the constant term along `P(λ)` of the characteristic function of
`ζ^{nd/e} I_{α^e}` vanishes unless `λ = e μ`. -/

noncomputable section

open Matrix Polynomial ValuativeRel Langlands.GeneralLinear Langlands.Geometric
open Langlands.BushnellKutzko Langlands.BushnellKutzko.SplitTypeJacquet
open Langlands.BaseChange.RepeatedBlockShape Langlands.HarmonicAnalysis

namespace Langlands.BaseChange.ParabolicConjugateParahoric

universe u

/-! ### The characteristic polynomial of a block triangular matrix -/

section Charpoly

variable {R : Type*} [CommRing R] {ι β : Type*} [Fintype ι] [DecidableEq ι] [LinearOrder β]

theorem blockTriangular_charmatrix {M : Matrix ι ι R} {b : ι → β} (hM : M.BlockTriangular b) :
    (charmatrix M).BlockTriangular b := by
  intro i j hij
  have hne : i ≠ j := by
    rintro rfl
    exact lt_irrefl _ hij
  rw [charmatrix_apply_ne M i j hne, hM hij, map_zero, neg_zero]

theorem toSquareBlock_charmatrix (M : Matrix ι ι R) (b : ι → β) (k : β) :
    (charmatrix M).toSquareBlock b k = charmatrix (M.toSquareBlock b k) := by
  refine Matrix.ext fun i j => ?_
  by_cases h : i = j
  · subst h
    simp only [toSquareBlock_def, of_apply, charmatrix_apply_eq]
  · have h' : (i : ι) ≠ j := fun h'' => h (Subtype.ext h'')
    rw [charmatrix_apply_ne _ _ _ h, toSquareBlock_def, of_apply, charmatrix_apply_ne _ _ _ h',
      toSquareBlock_def, of_apply]

/-- The characteristic polynomial of a block triangular matrix is the product of the
characteristic polynomials of its diagonal blocks. -/
theorem charpoly_eq_prod_of_blockTriangular [Fintype β] {M : Matrix ι ι R} {b : ι → β}
    (hM : M.BlockTriangular b) :
    M.charpoly = ∏ k : β, (M.toSquareBlock b k).charpoly := by
  rw [Matrix.charpoly, (blockTriangular_charmatrix hM).det_fintype]
  simp only [toSquareBlock_charmatrix, Matrix.charpoly]

end Charpoly

/-! ### Unit determinants of the diagonal blocks -/

section Core

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {ϖ : 𝒪[F]} (hϖ : Irreducible ϖ)

private theorem ordOf_prod_eq_sum {ι : Type*} (s : Finset ι) (a : ι → F)
    (ha : ∀ i ∈ s, a i ≠ 0) : ordOf hϖ (∏ i ∈ s, a i) = ∑ i ∈ s, ordOf hϖ (a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using ordOf_zpow hϖ 0
  | insert x s hx ih =>
    rw [Finset.prod_insert hx, Finset.sum_insert hx,
      ordOf_mul hϖ (ha x (Finset.mem_insert_self x s))
        (Finset.prod_ne_zero_iff.mpr fun i hi => ha i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => ha i (Finset.mem_insert_of_mem hi)]

private theorem ordOf_pow_eq {c : F} (hc : c ≠ 0) (k : ℕ) :
    ordOf hϖ (c ^ k) = k * ordOf hϖ c := by
  induction k with
  | zero => simpa using ordOf_zpow hϖ 0
  | succ k ih =>
    rw [pow_succ, ordOf_mul hϖ (pow_ne_zero _ hc) hc, ih]
    push_cast
    ring

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- The determinant of a matrix with integral entries is integral. -/
theorem det_mem_integer {ι : Type*} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι F}
    (hM : ∀ p q, valuation F (M p q) ≤ 1) : M.det ∈ 𝒪[F] := by
  let M' : Matrix ι ι 𝒪[F] := fun p q => ⟨M p q, (Valuation.mem_integer_iff _ _).mpr (hM p q)⟩
  have hmap : M'.map (algebraMap 𝒪[F] F) = M := by
    ext p q
    rfl
  have hdet := RingHom.map_det (algebraMap 𝒪[F] F) M'
  rw [RingHom.mapMatrix_apply] at hdet
  rw [← hmap, ← hdet]
  exact M'.det.2

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- A monic factor over `F` of the characteristic polynomial of a matrix with integral entries
has integral coefficients (Gauss's lemma): its constant coefficient is integral. -/
theorem coeff_zero_mem_integer_of_dvd_charpoly {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι F} (hM : ∀ p q, valuation F (M p q) ≤ 1) {f : F[X]} (hf : f.Monic)
    (hdvd : f ∣ M.charpoly) : f.coeff 0 ∈ 𝒪[F] := by
  let : IsFractionRing 𝒪[F] F := (Valuation.integer.integers (valuation F)).isFractionRing
  let M' : Matrix ι ι 𝒪[F] := fun p q => ⟨M p q, (Valuation.mem_integer_iff _ _).mpr (hM p q)⟩
  have hmap : M'.map (algebraMap 𝒪[F] F) = M := by
    ext p q
    rfl
  rw [← hmap, charpoly_map] at hdvd
  obtain ⟨f', hf'⟩ := IsIntegrallyClosed.eq_map_mul_C_of_dvd (K := F) (charpoly_monic M') hdvd
  rw [hf.leadingCoeff, map_one, mul_one] at hf'
  rw [← hf', coeff_map]
  exact (f'.coeff 0).2

/-- **Unit determinants of the diagonal blocks.** If `p ∈ P(λ)` has a conjugate `g⁻¹ p g` in a
standard parahoric subgroup `J0 F blk` (for instance in `GL_n(𝒪_F)`), then every diagonal block
of `p` has determinant of valuation zero. -/
theorem ordOf_det_leviProjection_eq_zero {n : ℕ} (B : BlockShape n) {blk : Fin n → ℕ}
    (p : B.parabolic F) (g : GL (Fin n) F) (hg : g⁻¹ * p.val * g ∈ J0 F blk)
    (i : Fin B.length) :
    ordOf hϖ ((B.leviProjection F p i : GL (Fin (B.size i)) F) :
      Matrix (Fin (B.size i)) (Fin (B.size i)) F).det = 0 := by
  classical
  set P : Matrix (Fin n) (Fin n) F := ((p.val : GL (Fin n) F) : Matrix (Fin n) (Fin n) F)
    with hP
  set Q : Matrix B.Index B.Index F := P.submatrix B.indexEquiv B.indexEquiv with hQ
  have hQtri : Q.BlockTriangular Sigma.fst := by
    rintro ⟨i, a⟩ ⟨j, b⟩ hij
    exact (B.mem_parabolic_iff F p.val).1 p.2 i j a b hij
  have hblock : ∀ k : Fin B.length,
      ((B.leviProjection F p k : GL (Fin (B.size k)) F) :
          Matrix (Fin (B.size k)) (Fin (B.size k)) F) =
        (Q.toSquareBlock Sigma.fst k).submatrix (Equiv.sigmaSubtype k).symm
          (Equiv.sigmaSubtype k).symm := by
    intro k
    ext a b
    rfl
  have hdetblock : ∀ k : Fin B.length,
      ((B.leviProjection F p k : GL (Fin (B.size k)) F) :
          Matrix (Fin (B.size k)) (Fin (B.size k)) F).det =
        (Q.toSquareBlock Sigma.fst k).det := by
    intro k
    rw [hblock k, det_submatrix_equiv_self]
  have hcharblock : ∀ k : Fin B.length,
      ((B.leviProjection F p k : GL (Fin (B.size k)) F) :
          Matrix (Fin (B.size k)) (Fin (B.size k)) F).charpoly =
        (Q.toSquareBlock Sigma.fst k).charpoly := by
    intro k
    rw [hblock k]
    exact charpoly_reindex (Equiv.sigmaSubtype (β := fun j : Fin B.length => Fin (B.size j)) k)
      (Q.toSquareBlock Sigma.fst k)
  have hdetQ : P.det = ∏ k : Fin B.length, (Q.toSquareBlock Sigma.fst k).det := by
    rw [← hQtri.det_fintype, hQ, det_submatrix_equiv_self]
  have hcharQ : P.charpoly = ∏ k : Fin B.length, (Q.toSquareBlock Sigma.fst k).charpoly := by
    rw [← charpoly_eq_prod_of_blockTriangular hQtri, hQ]
    exact (charpoly_reindex B.indexEquiv.symm P).symm
  -- the conjugate `X = g⁻¹ p g`
  set X : Matrix (Fin n) (Fin n) F := ((g⁻¹ * p.val * g : GL (Fin n) F) :
    Matrix (Fin n) (Fin n) F) with hX
  have hXint : ∀ a b, valuation F (X a b) ≤ 1 := fun a b => (hg.1 a b).1
  have hXinvint : ∀ a b, valuation F
      ((((g⁻¹ * p.val * g)⁻¹ : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) a b) ≤ 1 :=
    fun a b => (hg.2 a b).1
  have hcharX : X.charpoly = P.charpoly := by
    rw [hX, Units.val_mul, Units.val_mul, charpoly_mul_comm, ← mul_assoc, Units.mul_inv,
      one_mul]
  have hdetX : X.det = P.det := by
    rw [hX, Units.val_mul, Units.val_mul, det_mul, det_mul,
      mul_comm (((g⁻¹ : GL (Fin n) F) : Matrix (Fin n) (Fin n) F).det) P.det, mul_assoc,
      ← det_mul, Units.inv_mul, det_one, mul_one]
  -- each diagonal block has integral determinant
  have hne : ∀ k : Fin B.length, (Q.toSquareBlock Sigma.fst k).det ≠ 0 := by
    intro k
    rw [← hdetblock k]
    exact (B.leviProjection F p k).isUnit.map Matrix.detMonoidHom |>.ne_zero
  have hnonneg : ∀ k : Fin B.length, 0 ≤ ordOf hϖ (Q.toSquareBlock Sigma.fst k).det := by
    intro k
    refine ordOf_nonneg hϖ (hne k) ?_
    have hdvd : (Q.toSquareBlock Sigma.fst k).charpoly ∣ X.charpoly := by
      rw [hcharX, hcharQ]
      exact Finset.dvd_prod_of_mem _ (Finset.mem_univ k)
    have hc := coeff_zero_mem_integer_of_dvd_charpoly hXint (charpoly_monic _) hdvd
    rw [det_eq_sign_charpoly_coeff]
    refine Subring.mul_mem _ (Subring.pow_mem _ (Subring.neg_mem _ (Subring.one_mem _)) _) hc
  -- the conjugate has unit determinant
  have hXdet0 : ordOf hϖ X.det = 0 := by
    have hXne : X.det ≠ 0 := (g⁻¹ * p.val * g).isUnit.map Matrix.detMonoidHom |>.ne_zero
    set Y : Matrix (Fin n) (Fin n) F := (((g⁻¹ * p.val * g)⁻¹ : GL (Fin n) F) :
      Matrix (Fin n) (Fin n) F) with hY
    have hYne : Y.det ≠ 0 := (g⁻¹ * p.val * g)⁻¹.isUnit.map Matrix.detMonoidHom |>.ne_zero
    have hXY : X.det * Y.det = 1 := by
      rw [hX, hY, ← det_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, det_one]
    have h1 := ordOf_nonneg hϖ hXne (det_mem_integer hXint)
    have h2 := ordOf_nonneg hϖ hYne (det_mem_integer hXinvint)
    have h3 : ordOf hϖ X.det + ordOf hϖ Y.det = 0 := by
      rw [← ordOf_mul hϖ hXne hYne, hXY]
      simpa using ordOf_zpow hϖ 0
    omega
  have hsum : ∑ k : Fin B.length, ordOf hϖ (Q.toSquareBlock Sigma.fst k).det = 0 := by
    rw [← ordOf_prod_eq_sum hϖ _ _ fun k _ => hne k, ← hdetQ, ← hdetX, hXdet0]
  rw [hdetblock i]
  exact (Finset.sum_eq_zero_iff_of_nonneg fun k _ => hnonneg k).1 hsum i (Finset.mem_univ i)

end Core

/-! ### Parabolic elements with a conjugate in `ζ^{sd} I_{α^e}` -/

section Rotation

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {ϖ : 𝒪[F]} (hϖ : Irreducible ϖ)

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- Scalar matrices commute with every invertible matrix. -/
theorem scalar_mul_comm {n : ℕ} (c : Fˣ) (h : GL (Fin n) F) :
    Matrix.GeneralLinearGroup.scalar (Fin n) c * h =
      h * Matrix.GeneralLinearGroup.scalar (Fin n) c := by
  apply Units.ext
  simp only [Units.val_mul]
  exact (Matrix.scalar_commute (c : F) (fun r => Commute.all _ r)
    ((h : GL (Fin n) F) : Matrix (Fin n) (Fin n) F)).eq

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- Scalar matrices lie in every standard parabolic subgroup. -/
theorem scalar_mem_parabolic {n : ℕ} (B : BlockShape n) (c : Fˣ) :
    Matrix.GeneralLinearGroup.scalar (Fin n) c ∈ B.parabolic F := by
  rw [BlockShape.mem_parabolic_iff]
  intro i j a b hji
  have hne : B.index i a ≠ B.index j b := by
    intro h
    exact hji.ne' (congrArg Sigma.fst (B.indexEquiv.injective h))
  change Matrix.scalar (Fin n) (c : F) (B.index i a) (B.index j b) = 0
  rw [Matrix.scalar_apply, diagonal_apply_ne _ hne]

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- The diagonal blocks of a scalar matrix are scalar. -/
theorem det_leviProjection_scalar {n : ℕ} (B : BlockShape n) (c : Fˣ) (i : Fin B.length) :
    ((B.leviProjection F ⟨_, scalar_mem_parabolic B c⟩ i : GL (Fin (B.size i)) F) :
      Matrix (Fin (B.size i)) (Fin (B.size i)) F).det = (c : F) ^ B.size i := by
  have h : ((B.leviProjection F ⟨_, scalar_mem_parabolic B c⟩ i : GL (Fin (B.size i)) F) :
      Matrix (Fin (B.size i)) (Fin (B.size i)) F) = Matrix.scalar (Fin (B.size i)) (c : F) := by
    ext a b
    change Matrix.scalar (Fin n) (c : F) (B.index i a) (B.index i b) = _
    by_cases hab : a = b
    · subst hab
      rw [Matrix.scalar_apply, Matrix.scalar_apply, diagonal_apply_eq, diagonal_apply_eq]
    · have hne : B.index i a ≠ B.index i b := fun h' => hab ((B.index i).injective h')
      rw [Matrix.scalar_apply, Matrix.scalar_apply, diagonal_apply_ne _ hne,
        diagonal_apply_ne _ hab]
  rw [h, Matrix.scalar_apply, det_diagonal, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- `ζ^{m+1}` is the scalar matrix `ϖ`. -/
theorem iwahoriRotation_pow_card_eq_scalar (m : ℕ) :
    iwahoriRotation hϖ m ^ (m + 1) =
      Matrix.GeneralLinearGroup.scalar (Fin (m + 1)) (Units.mk0 (ϖ : F)
        (coe_uniformizer_ne_zero hϖ)) := by
  apply Units.ext
  rw [coe_iwahoriRotation_pow_card]
  change (ϖ : F) • (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) F) =
    Matrix.scalar (Fin (m + 1)) (ϖ : F)
  rw [Matrix.smul_one_eq_diagonal, Matrix.scalar_apply]

/-- **Determinants of the diagonal blocks.** Let `α` be a block shape of `s`, `e s = m + 1`, and
`d ∈ ℤ`. If `p ∈ P(λ)` has a conjugate `g⁻¹ p g ∈ ζ^{sd} I_{α^e}`, then
`e · ord(det p_i) = d · λ_i` for every diagonal block `p_i` of `p`. -/
theorem ordOf_det_leviProjection_of_mem_rotationCoset {m s e : ℕ} (B : BlockShape (m + 1))
    (α : BlockShape s) (hN : e * s = m + 1) (d : ℤ) (p : B.parabolic F)
    (g : GL (Fin (m + 1)) F)
    (hx : (iwahoriRotation hϖ m ^ ((s : ℤ) * d))⁻¹ * (g⁻¹ * p.val * g) ∈
      J0 F (blkOf (repeatShape α e (m + 1) hN)))
    (i : Fin B.length) :
    (e : ℤ) * ordOf hϖ ((B.leviProjection F p i : GL (Fin (B.size i)) F) :
      Matrix (Fin (B.size i)) (Fin (B.size i)) F).det = d * B.size i := by
  classical
  set H := J0 F (blkOf (repeatShape α e (m + 1) hN)) with hH
  set N := Subgroup.normalizer (H : Set (GL (Fin (m + 1)) F)) with hNdef
  set ζ := iwahoriRotation hϖ m with hζ
  set x := g⁻¹ * p.val * g with hxdef
  set y := ζ ^ ((s : ℤ) * d) with hydef
  -- `ζ^s`, hence `y`, normalizes `I_{α^e}`
  have hz : ζ ^ s ∈ N := Subgroup.mem_normalizer_iff.mpr fun h =>
    (iwahoriRotation_pow_conj_mem_J0_repeatShape_iff hϖ α e hN h).symm
  have hy : y ∈ N := by
    rw [hydef, _root_.zpow_mul, zpow_natCast]
    exact zpow_mem hz d
  have hconj : ∀ h ∈ H, y⁻¹ * h * y ∈ H := by
    intro h hh
    have := (Subgroup.mem_normalizer_iff.mp (inv_mem hy) h).mp hh
    rwa [inv_inv] at this
  -- `(y^k)⁻¹ x^k ∈ I_{α^e}` for every `k`
  have hpow : ∀ k : ℕ, (y ^ k)⁻¹ * x ^ k ∈ H := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have heq : (y ^ (k + 1))⁻¹ * x ^ (k + 1) = (y⁻¹ * ((y ^ k)⁻¹ * x ^ k) * y) * (y⁻¹ * x) := by
        simp only [pow_succ, _root_.mul_inv_rev, mul_assoc, mul_inv_cancel_left]
      rw [heq]
      exact H.mul_mem (hconj _ ih) hx
  -- `y^e` is the scalar `ϖ^d`
  set u : Fˣ := Units.mk0 (ϖ : F) (coe_uniformizer_ne_zero hϖ) with hu
  have hye : y ^ e = Matrix.GeneralLinearGroup.scalar (Fin (m + 1)) (u ^ d) := by
    have hexp : (s : ℤ) * d * e = ((m + 1 : ℕ) : ℤ) * d := by
      rw [← hN]
      push_cast
      ring
    rw [hydef, ← zpow_natCast, ← _root_.zpow_mul, hexp, _root_.zpow_mul, zpow_natCast,
      iwahoriRotation_pow_card_eq_scalar hϖ m, map_zpow]
  -- the element `q = ϖ^{-d} p^e` of `P(λ)` has a conjugate in `I_{α^e}`
  set S : B.parabolic F := ⟨_, scalar_mem_parabolic B (u ^ d)⟩ with hS
  set q : B.parabolic F := S⁻¹ * p ^ e with hq
  have hxk : ∀ k : ℕ, x ^ k = g⁻¹ * p.val ^ k * g := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, ih, pow_succ]
      simp only [hxdef, mul_assoc, mul_inv_cancel_left]
  have hxe := hxk e
  have hqconj : g⁻¹ * q.val * g = (y ^ e)⁻¹ * x ^ e := by
    have hcomm := scalar_mul_comm (u ^ d)⁻¹ g⁻¹
    rw [hye, hxe, hq, Subgroup.coe_mul, Subgroup.coe_inv, Subgroup.coe_pow, hS, ← map_inv]
    calc g⁻¹ * (Matrix.GeneralLinearGroup.scalar (Fin (m + 1)) (u ^ d)⁻¹ * p.val ^ e) * g
        = (g⁻¹ * Matrix.GeneralLinearGroup.scalar (Fin (m + 1)) (u ^ d)⁻¹) * p.val ^ e * g := by
          simp only [mul_assoc]
      _ = (Matrix.GeneralLinearGroup.scalar (Fin (m + 1)) (u ^ d)⁻¹ * g⁻¹) * p.val ^ e * g := by
          rw [hcomm]
      _ = Matrix.GeneralLinearGroup.scalar (Fin (m + 1)) (u ^ d)⁻¹ * (g⁻¹ * p.val ^ e * g) := by
          simp only [mul_assoc]
  have hqmem : g⁻¹ * q.val * g ∈ H := by
    rw [hqconj]
    exact hpow e
  have h0 := ordOf_det_leviProjection_eq_zero hϖ B q g hqmem i
  -- compute the determinant of the diagonal block of `q`
  set D := ((B.leviProjection F p i : GL (Fin (B.size i)) F) :
    Matrix (Fin (B.size i)) (Fin (B.size i)) F).det with hD
  have hDne : D ≠ 0 := (B.leviProjection F p i).isUnit.map Matrix.detMonoidHom |>.ne_zero
  have hdetq : ((B.leviProjection F q i : GL (Fin (B.size i)) F) :
      Matrix (Fin (B.size i)) (Fin (B.size i)) F).det =
        (ϖ : F) ^ (-(d * (B.size i : ℤ))) * D ^ e := by
    have hlevi : B.leviProjection F q i =
        (B.leviProjection F S i)⁻¹ * (B.leviProjection F p i) ^ e := by
      rw [hq, map_mul, map_inv, map_pow]
      rfl
    have hSdet := det_leviProjection_scalar B (u ^ d) i
    rw [hlevi, Units.val_mul, det_mul, Units.val_pow_eq_pow_val, det_pow, ← hD]
    congr 1
    have hinv : ((((B.leviProjection F S i)⁻¹ : GL (Fin (B.size i)) F)) :
        Matrix (Fin (B.size i)) (Fin (B.size i)) F).det *
          (((B.leviProjection F S i : GL (Fin (B.size i)) F)) :
            Matrix (Fin (B.size i)) (Fin (B.size i)) F).det = 1 := by
      rw [← det_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, det_one]
    rw [hS, hSdet, Units.val_zpow_eq_zpow_val, hu, Units.val_mk0] at hinv
    rw [eq_inv_of_mul_eq_one_left hinv, _root_.zpow_neg, _root_.zpow_mul, zpow_natCast]
  rw [hdetq, ordOf_mul hϖ (zpow_ne_zero _ (coe_uniformizer_ne_zero hϖ)) (pow_ne_zero _ hDne),
    ordOf_zpow, ordOf_pow_eq hϖ hDne] at h0
  linarith

/-- **Waldspurger IV 3 (ii), support form.** Let `α` be a block shape of `s`, `e s = m + 1`, and
`d ∈ ℤ` coprime to `e`. If some block size of `λ` is not divisible by `e`, then no element of
`P(λ)` has a conjugate in `ζ^{sd} I_{α^e}`. -/
theorem not_mem_rotationCoset {m s e : ℕ} (B : BlockShape (m + 1)) (α : BlockShape s)
    (hN : e * s = m + 1) (d : ℤ) (hde : IsCoprime d (e : ℤ))
    (hB : ∃ i : Fin B.length, ¬ e ∣ B.size i) (p : B.parabolic F) (g : GL (Fin (m + 1)) F) :
    (iwahoriRotation hϖ m ^ ((s : ℤ) * d))⁻¹ * (g⁻¹ * p.val * g) ∉
      J0 F (blkOf (repeatShape α e (m + 1) hN)) := by
  intro hx
  obtain ⟨i, hi⟩ := hB
  have h := ordOf_det_leviProjection_of_mem_rotationCoset hϖ B α hN d p g hx i
  have hdvd : (e : ℤ) ∣ (B.size i : ℤ) * d :=
    ⟨_, by rw [mul_comm (B.size i : ℤ) d, ← h]⟩
  exact hi (Int.natCast_dvd_natCast.mp (hde.symm.dvd_of_dvd_mul_right hdvd))

end Rotation

/-! ### Vanishing of constant terms -/

section ConstantTerm

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {ϖ : 𝒪[F]} (hϖ : Irreducible ϖ)

/-- Under the hypotheses of `not_mem_rotationCoset`, a function supported in `ζ^{sd} I_{α^e}`
vanishes at `k⁻¹ x u k` for every block diagonal `x`, every `u` in the unipotent radical of
`P(λ)` and every `k ∈ GL_n(F)`. -/
theorem apply_conj_leviEmbedding_mul_eq_zero {m s e : ℕ} (B : BlockShape (m + 1))
    (α : BlockShape s) (hN : e * s = m + 1) (d : ℤ) (hde : IsCoprime d (e : ℤ))
    (hB : ∃ i : Fin B.length, ¬ e ∣ B.size i) (φ : GeneralLinear (m + 1) F → ℂ)
    (hφ : ∀ y : GeneralLinear (m + 1) F, φ y ≠ 0 →
      (iwahoriRotation hϖ m ^ ((s : ℤ) * d))⁻¹ * y ∈ J0 F (blkOf (repeatShape α e (m + 1) hN)))
    (x : B.Levi F) (v : B.unipotentRadical F) (k : GeneralLinear (m + 1) F) :
    φ (k⁻¹ * B.leviEmbedding F x * ((v : B.parabolic F) : GeneralLinear (m + 1) F) * k) = 0 := by
  by_contra hne
  have h := hφ _ hne
  set p : B.parabolic F := B.leviInParabolic F x * (v : B.parabolic F) with hp
  have hpval : k⁻¹ * B.leviEmbedding F x * ((v : B.parabolic F) : GeneralLinear (m + 1) F) * k =
      k⁻¹ * p.val * k := by
    rw [hp, Subgroup.coe_mul, BlockShape.leviInParabolic_val, mul_assoc k⁻¹]
  rw [hpval] at h
  exact not_mem_rotationCoset hϖ B α hN d hde hB p k h

variable {m : ℕ} [MeasurableSpace (GeneralLinear (m + 1) F)]
  [BorelSpace (GeneralLinear (m + 1) F)]

/-- **Waldspurger IV 3 (ii).** Under the hypotheses of `not_mem_rotationCoset`, the normalized
constant term along `P(λ)` of a Schwartz–Bruhat function supported in `ζ^{sd} I_{α^e}` vanishes. -/
theorem normalizedParabolicConstantTerm_eq_zero {s e : ℕ} (B : BlockShape (m + 1))
    (α : BlockShape s) (hN : e * s = m + 1) (d : ℤ) (hde : IsCoprime d (e : ℤ))
    (hB : ∃ i : Fin B.length, ¬ e ∣ B.size i) (φ : SchwartzBruhat (GeneralLinear (m + 1) F))
    (hφ : ∀ y : GeneralLinear (m + 1) F, φ y ≠ 0 →
      (iwahoriRotation hϖ m ^ ((s : ℤ) * d))⁻¹ * y ∈ J0 F (blkOf (repeatShape α e (m + 1) hN)))
    (x : B.Levi F) :
    normalizedParabolicConstantTerm F B φ x = 0 := by
  rw [normalizedParabolicConstantTerm_apply]
  simp [apply_conj_leviEmbedding_mul_eq_zero hϖ B α hN d hde hB φ hφ x]

/-- The `κ`-weighted constant term along `P(λ)` of a Schwartz–Bruhat function supported in
`ζ^{sd} I_{α^e}` vanishes under the same hypotheses. -/
theorem kappaParabolicConstantTerm_eq_zero {s e : ℕ} (B : BlockShape (m + 1))
    (α : BlockShape s) (hN : e * s = m + 1) (d : ℤ) (hde : IsCoprime d (e : ℤ))
    (hB : ∃ i : Fin B.length, ¬ e ∣ B.size i) (κ : Fˣ →* Circle) (hκ : Continuous κ)
    (φ : SchwartzBruhat (GeneralLinear (m + 1) F))
    (hφ : ∀ y : GeneralLinear (m + 1) F, φ y ≠ 0 →
      (iwahoriRotation hϖ m ^ ((s : ℤ) * d))⁻¹ * y ∈ J0 F (blkOf (repeatShape α e (m + 1) hN)))
    (x : B.Levi F) :
    kappaParabolicConstantTerm F B κ hκ φ x = 0 := by
  rw [kappaParabolicConstantTerm_apply]
  simp [apply_conj_leviEmbedding_mul_eq_zero hϖ B α hN d hde hB φ hφ x]

end ConstantTerm

/-- **Parabolic elements with a conjugate in a parahoric coset of a power of `ζ`**
(Waldspurger 1991, the support statement behind lemma IV 3 (ii)). Let `F` be a non-archimedean
local field with uniformizer `ϖ`, `λ` a block shape of `n = m + 1` with standard parabolic
subgroup `P(λ)` and Levi projection `p ↦ (p_i)_i`, and `ζ` the element of `GL_n(F)` normalizing
the Iwahori subgroup. Then:

1. if `p ∈ P(λ)` and `g⁻¹ p g ∈ J0 F blk` for some `g ∈ GL_n(F)` and some standard parahoric
   subgroup `J0 F blk`, every `det p_i` has valuation zero;
2. for a block shape `α` of `s`, `e s = n` and `d ∈ ℤ`, if `p ∈ P(λ)` and
   `g⁻¹ p g ∈ ζ^{sd} I_{α^e}`, then `e · ord(det p_i) = d · λ_i` for every block `i`;
3. if moreover `d` and `e` are coprime and some `λ_i` is not divisible by `e`, no element of
   `P(λ)` has a conjugate in `ζ^{sd} I_{α^e}`;
4. under the hypotheses of 3, the normalized constant term and every `κ`-weighted constant term
   along `P(λ)` of a Schwartz–Bruhat function supported in `ζ^{sd} I_{α^e}` vanish (Waldspurger's
   lemma IV 3 (ii) for the characteristic function of `ζ^{nd/e} I_{α^e}`). -/
def ParabolicConjugateParahoricStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (ϖ : 𝒪[F]) (hϖ : Irreducible ϖ) (m : ℕ) (B : BlockShape (m + 1)),
    (∀ (blk : Fin (m + 1) → ℕ) (p : B.parabolic F) (g : GL (Fin (m + 1)) F),
      g⁻¹ * p.val * g ∈ J0 F blk → ∀ i : Fin B.length,
        ordOf hϖ ((B.leviProjection F p i : GL (Fin (B.size i)) F) :
          Matrix (Fin (B.size i)) (Fin (B.size i)) F).det = 0) ∧
    (∀ (s e : ℕ) (α : BlockShape s) (hN : e * s = m + 1) (d : ℤ) (p : B.parabolic F)
      (g : GL (Fin (m + 1)) F),
      (iwahoriRotation hϖ m ^ ((s : ℤ) * d))⁻¹ * (g⁻¹ * p.val * g) ∈
          J0 F (blkOf (repeatShape α e (m + 1) hN)) →
        ∀ i : Fin B.length, (e : ℤ) * ordOf hϖ ((B.leviProjection F p i :
          GL (Fin (B.size i)) F) : Matrix (Fin (B.size i)) (Fin (B.size i)) F).det =
            d * B.size i) ∧
    (∀ (s e : ℕ) (α : BlockShape s) (hN : e * s = m + 1) (d : ℤ), IsCoprime d (e : ℤ) →
      (∃ i : Fin B.length, ¬ e ∣ B.size i) →
      ∀ (p : B.parabolic F) (g : GL (Fin (m + 1)) F),
        (iwahoriRotation hϖ m ^ ((s : ℤ) * d))⁻¹ * (g⁻¹ * p.val * g) ∉
          J0 F (blkOf (repeatShape α e (m + 1) hN))) ∧
    (∀ [MeasurableSpace (GeneralLinear (m + 1) F)] [BorelSpace (GeneralLinear (m + 1) F)]
      (s e : ℕ) (α : BlockShape s) (hN : e * s = m + 1) (d : ℤ), IsCoprime d (e : ℤ) →
      (∃ i : Fin B.length, ¬ e ∣ B.size i) →
      ∀ φ : SchwartzBruhat (GeneralLinear (m + 1) F),
        (∀ y : GeneralLinear (m + 1) F, φ y ≠ 0 →
          (iwahoriRotation hϖ m ^ ((s : ℤ) * d))⁻¹ * y ∈
            J0 F (blkOf (repeatShape α e (m + 1) hN))) →
        ∀ x : B.Levi F, normalizedParabolicConstantTerm F B φ x = 0 ∧
          ∀ (κ : Fˣ →* Circle) (hκ : Continuous κ), kappaParabolicConstantTerm F B κ hκ φ x = 0)

theorem parabolicConjugateParahoric : ParabolicConjugateParahoricStatement.{u} := by
  intro F _ _ _ _ ϖ hϖ m B
  exact ⟨fun _ p g hg i => ordOf_det_leviProjection_eq_zero hϖ B p g hg i,
    fun _ _ α hN d p g hx i => ordOf_det_leviProjection_of_mem_rotationCoset hϖ B α hN d p g hx i,
    fun _ _ α hN d hde hB p g => not_mem_rotationCoset hϖ B α hN d hde hB p g,
    fun _ _ α hN d hde hB φ hφ x =>
      ⟨normalizedParabolicConstantTerm_eq_zero hϖ B α hN d hde hB φ hφ x,
        fun κ hκ => kappaParabolicConstantTerm_eq_zero hϖ B α hN d hde hB κ hκ φ hφ x⟩⟩

end Langlands.BaseChange.ParabolicConjugateParahoric
