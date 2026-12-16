import Langlands.Endoscopy.Parameter.GlobalGLStatement
import Langlands.Endoscopy.Parameter.Tensor
import Mathlib.Algebra.Polynomial.Homogenize

/-! # Realization of a localized general linear block -/

noncomputable section
namespace Langlands.Endoscopy.Parameter.GlobalGL

open Polynomial

private def lin (a : SL₂) (j : Fin 2) : ℂ[X] :=
  C (a.val 0 j) + C (a.val 1 j) * X

private def column (n : ℕ+) (a : SL₂) (j : Fin n) : ℂ[X] :=
  lin a 0 ^ ((n : ℕ) - 1 - j.val) * lin a 1 ^ j.val

-- `homogenize` specializes the variable at index 1 to one and index 0 to X.
private def binary (a : SL₂) (j : Fin 2) : MvPolynomial (Fin 2) ℂ :=
  MvPolynomial.C (a.val 0 j) * MvPolynomial.X 1 +
    MvPolynomial.C (a.val 1 j) * MvPolynomial.X 0

private lemma homogenize_column (n : ℕ+) (a : SL₂) (j : Fin n) :
    (column n a j).homogenize ((n : ℕ) - 1) =
      binary a 0 ^ ((n : ℕ) - 1 - j.val) * binary a 1 ^ j.val := by
  apply homogenize_eq_of_isHomogeneous
  · have h (i : Fin 2) : (binary a i).IsHomogeneous 1 :=
      (MvPolynomial.isHomogeneous_C_mul_X _ _).add (MvPolynomial.isHomogeneous_C_mul_X _ _)
    have hj : j.val ≤ (n : ℕ) - 1 := Nat.le_sub_one_of_lt j.isLt
    simpa only [one_mul, Nat.sub_add_cancel hj] using
      ((h 0).pow ((n : ℕ) - 1 - j.val)).mul ((h 1).pow j.val)
  · simp [binary, column, lin]

private lemma eval_binary (a b : SL₂) (j : Fin 2) :
    MvPolynomial.aeval ![lin a 1, lin a 0] (binary b j) = lin (a * b) j := by
  simp [binary, lin, Matrix.mul_apply, Fin.sum_univ_two]
  ring

private lemma eval_homogenize_column (n : ℕ+) (a : SL₂) (p : ℂ[X]) :
    MvPolynomial.aeval ![lin a 1, lin a 0] (p.homogenize ((n : ℕ) - 1)) =
      ∑ i : Fin n, C (p.coeff i.val) * column n a i := by
  rw [homogenize, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    show ((n : ℕ) - 1).succ = n from Nat.sub_add_cancel n.pos,
    map_sum, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [MvPolynomial.aeval_monomial, Finsupp.prod_fintype,
    Fin.prod_univ_two, column, mul_comm]

private lemma column_mul (n : ℕ+) (a b : SL₂) (j : Fin n) :
    column n (a * b) j = ∑ i : Fin n, C (arthurEntry n b i j) * column n a i := by
  refine Eq.trans ?_ (eval_homogenize_column n a (column n b j))
  rw [homogenize_column, map_mul, map_pow, map_pow, eval_binary, eval_binary]
  rfl

private def arthurMatrix (n : ℕ+) : SL₂ →* Matrix (Fin n) (Fin n) ℂ where
  toFun a := Matrix.of (arthurEntry n a)
  map_one' := by
    ext i j
    change arthurEntry n 1 i j = _
    simp [arthurEntry, Matrix.one_apply, coeff_X_pow, Fin.ext_iff, eq_comm]
  map_mul' a b := by
    ext i j
    change (column n (a * b) j).coeff i.val = _
    rw [column_mul, finsetSum_coeff, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [coeff_C_mul, mul_comm]
    rfl

/-- The Arthur factor on the monomial basis of the symmetric power of degree `n - 1`. -/
def arthurHom (n : ℕ+) : SL₂ →* ComplexGL n := (arthurMatrix n).toHomUnits

theorem arthurHom_apply (n : ℕ+) (a : SL₂) (i j : Fin n) :
    (arthurHom n a).val i j = arthurEntry n a i j := rfl

private lemma algebraic_arthur (n : ℕ+) (i j : Fin n) :
    ∃ q : MvPolynomial (Fin 2 × Fin 2) ℂ, ∀ a : SL₂,
      (arthurHom n a).val i j = MvPolynomial.eval (entries a) q := by
  let v (s : Fin 2) : Polynomial (MvPolynomial (Fin 2 × Fin 2) ℂ) :=
    C (MvPolynomial.X (0, s)) + C (MvPolynomial.X (1, s)) * X
  refine ⟨(v 0 ^ ((n : ℕ) - 1 - j.val) * v 1 ^ j.val).coeff i.val, fun a => ?_⟩
  rw [arthurHom_apply, ← coeff_map]
  simp [v, entries, arthurEntry]

variable {k : LocalKind} {W : Type*} [Group W] [TopologicalSpace W]

/-- Tensor a local L-representation with the `n`-dimensional Arthur factor. -/
def blockRep {m : ℕ} (n : ℕ+) (φ : LRep k W m) : PlusRep k W (m * (n : ℕ)) := by
  refine ⟨tensorGL.comp (φ.val.prodMap (arthurHom n)), ?_, ?_, ?_⟩
  · intro w
    refine semisimple_tensorMatrix (φ.property.1 w)
      (Y := (arthurHom n 1).val) ?_
    rw [map_one, Units.val_one, Matrix.toLin'_one]
    exact Module.End.isSemisimple_id
  · exact continuous_tensorGL.comp
      (φ.property.2.1.prodMk (continuous_const (y := arthurHom n 1)))
  · intro i j
    obtain ⟨p, hp⟩ := φ.property.2.2 (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm j).1
    obtain ⟨q, hq⟩ := algebraic_arthur n (finProdFinEquiv.symm i).2 (finProdFinEquiv.symm j).2
    refine ⟨MvPolynomial.rename (Prod.mk false) p * MvPolynomial.rename (Prod.mk true) q,
      fun d a => ?_⟩
    rw [map_mul, MvPolynomial.eval_rename, MvPolynomial.eval_rename]
    change _ = MvPolynomial.eval (entries d) p * MvPolynomial.eval (entries a) q
    rw [← hp, ← hq]
    rfl

theorem tensorFormula_blockRep {m : ℕ+} (n : ℕ+) (φ : LRep k W m) :
    TensorFormula m n φ (blockRep n φ).val := by
  intro t a i j r s
  change (tensorGL (φ.val t, arthurHom n a)).val _ _ = _
  rw [tensorGL_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  rfl

/-- The tensor construction descends along simultaneous change of basis. -/
def blockClass {m : ℕ} (n : ℕ+) : LClass k W m → PlusClass k W (m * (n : ℕ)) :=
  Quotient.map (blockRep n) (by
    rintro φ ρ ⟨g, hg⟩
    refine ⟨tensorGL (g, (1 : ComplexGL n)), fun x => ?_⟩
    exact tensorGL_intertwine (hg x.1) (show (1 : ComplexGL n) * arthurHom n x.2 =
      arthurHom n x.2 * 1 by simp))

private lemma eq_blockRep {m n : ℕ+} {φ : LRep k W m}
    {ψ : PlusRep k W ((m : ℕ) * (n : ℕ))} (h : TensorFormula m n φ ψ.val) :
    ψ = blockRep n φ := by
  apply Subtype.ext
  apply MonoidHom.ext
  rintro ⟨t, a⟩
  apply Units.ext
  ext i j
  obtain ⟨⟨u, r⟩, rfl⟩ := finProdFinEquiv.surjective i
  obtain ⟨⟨v, s⟩, rfl⟩ := finProdFinEquiv.surjective j
  exact (h t a u v r s).trans (tensorFormula_blockRep n φ t a u v r s).symm

/-- Each localized block determines exactly one enlarged local parameter class. -/
theorem blockRealization : BlockRealizationStatement := by
  intro k W _ _ b
  refine ⟨blockClass b.n b.label, ?_, ?_⟩
  · intro φ hφ
    rw [← hφ]
    exact ⟨blockRep b.n φ, rfl, tensorFormula_blockRep b.n φ⟩
  · intro c hc
    obtain ⟨φ, hφ⟩ := Quotient.exists_rep b.label
    obtain ⟨ψ, hψ, h⟩ := hc φ hφ
    rw [← hψ, eq_blockRep h, ← hφ]
    rfl

end Langlands.Endoscopy.Parameter.GlobalGL
