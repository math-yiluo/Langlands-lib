import Langlands.GroupScheme.Unipotent.UnitriangularFiltration
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Naturality of the truncated exponential under polynomial endomorphisms

Let `G : UnitriangularEquations F n` and let `P` be an `n × n` family of polynomials in the
matrix entries such that `g ↦ P(g)` maps solutions to solutions and is multiplicative on
solutions, over every commutative `F`-algebra. Its differential at `1` is the linear map
`polyDiff P`. In characteristic zero, `P(exp Y) = exp (dP Y)` for every tangent vector `Y`,
and `dP (log g) = log (P g)` for every rational solution `g`.

The proof compares the polynomial paths `t ↦ P(exp (t Y))` and `t ↦ exp (t dP Y)`: both solve
the linear differential equation `c' = c · dP Y` with `c(0) = 1`, whose polynomial solution is
unique in characteristic zero.
-/

noncomputable section

universe u

namespace Langlands.GroupScheme.Unipotent

open Finset

section PolyMap

variable {F : Type u} [Field F] {n : ℕ}

/-- The matrix whose `(i, j)` entry is the polynomial `P (i, j)` evaluated at the entries
of `g`. -/
def polyMap (P : Fin n × Fin n → MvPolynomial (Fin n × Fin n) F) {R : Type*} [CommRing R]
    [Algebra F R] (g : Matrix (Fin n) (Fin n) R) : Matrix (Fin n) (Fin n) R :=
  fun i j => matEval F n g (P (i, j))

theorem polyMap_map (P : Fin n × Fin n → MvPolynomial (Fin n × Fin n) F) {R R' : Type*}
    [CommRing R] [Algebra F R] [CommRing R'] [Algebra F R'] (φ : R →ₐ[F] R')
    (g : Matrix (Fin n) (Fin n) R) : polyMap P (g.map φ) = (polyMap P g).map φ := by
  ext i j
  exact matEval_map φ g (P (i, j))

open Polynomial in
theorem polyMap_map_eval (P : Fin n × Fin n → MvPolynomial (Fin n × Fin n) F)
    (c : Matrix (Fin n) (Fin n) F[X]) (t : F) :
    (polyMap P c).map (eval t) = polyMap P (c.map (eval t)) := by
  ext i j
  exact eval_matEval c t (P (i, j))

/-- The differential at `1` of `g ↦ polyMap P g`. -/
def polyDiff (P : Fin n × Fin n → MvPolynomial (Fin n × Fin n) F) :
    Matrix (Fin n) (Fin n) F →ₗ[F] Matrix (Fin n) (Fin n) F where
  toFun Y i j := ∑ p, matEval F n 1 (MvPolynomial.pderiv p (P (i, j))) * Y p.1 p.2
  map_add' Y Z := by
    ext i j
    simp only [Matrix.add_apply, mul_add, sum_add_distrib]
    rfl
  map_smul' c Y := by
    ext i j
    simp only [Matrix.smul_apply, smul_eq_mul, RingHom.id_apply, mul_left_comm _ c, ← mul_sum]
    rfl

theorem polyDiff_apply (P : Fin n × Fin n → MvPolynomial (Fin n × Fin n) F)
    (Y : Matrix (Fin n) (Fin n) F) (i j : Fin n) :
    polyDiff P Y i j = ∑ p, matEval F n 1 (MvPolynomial.pderiv p (P (i, j))) * Y p.1 p.2 :=
  rfl

/-- `g + ε g Z = g (1 + ε Z)` over the dual numbers. -/
theorem dualMat_mul_eq {R : Type*} [CommRing R] [Algebra F R]
    (g Z : Matrix (Fin n) (Fin n) R) :
    UnitriangularEquations.dualMat g (g * Z) =
      g.map (TrivSqZeroExt.inlAlgHom F R R) * UnitriangularEquations.dualMat 1 Z := by
  classical
  refine Matrix.ext fun i j => TrivSqZeroExt.ext ?_ ?_
  · simp [UnitriangularEquations.dualMat, Matrix.mul_apply, TrivSqZeroExt.fst_sum,
      Matrix.one_apply]
  · simp [UnitriangularEquations.dualMat, Matrix.mul_apply, TrivSqZeroExt.snd_sum]

/-- If `polyMap P 1 = 1`, then `polyMap P (1 + ε Y) = 1 + ε (dP Y)`. -/
theorem polyMap_dualMat_one {P : Fin n × Fin n → MvPolynomial (Fin n × Fin n) F}
    (h1 : polyMap P (1 : Matrix (Fin n) (Fin n) F) = 1) {R : Type*} [CommRing R] [Algebra F R]
    (Y : Matrix (Fin n) (Fin n) F) :
    polyMap P (UnitriangularEquations.dualMat (1 : Matrix (Fin n) (Fin n) R)
        (Y.map (algebraMap F R))) =
      UnitriangularEquations.dualMat 1 ((polyDiff P Y).map (algebraMap F R)) := by
  refine Matrix.ext fun i j => TrivSqZeroExt.ext ?_ ?_
  · rw [polyMap, UnitriangularEquations.fst_matEval_dualMat, matEval_one]
    have h := congrFun₂ h1 i j
    rw [polyMap] at h
    rw [h]
    simp [UnitriangularEquations.dualMat, Matrix.one_apply]
  · rw [polyMap, UnitriangularEquations.snd_matEval_dualMat]
    simp only [UnitriangularEquations.dualMat, TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl,
      TrivSqZeroExt.snd_inr, zero_add, Matrix.map_apply, polyDiff_apply, map_sum, map_mul]
    refine sum_congr rfl fun p _ => ?_
    rw [matEval_one]

end PolyMap

section Uniqueness

variable {F : Type u} [Field F] {n : ℕ}

open Polynomial in
/-- Uniqueness for polynomial solutions of `c' = c A` with a constant matrix `A`, in
characteristic zero. -/
theorem eq_of_derivative_eq_mul [CharZero F] {c z : Matrix (Fin n) (Fin n) F[X]}
    (A : Matrix (Fin n) (Fin n) F)
    (hc : ∀ i j, derivative (c i j) = (c * A.map C) i j)
    (hz : ∀ i j, derivative (z i j) = (z * A.map C) i j)
    (h0 : c.map (eval 0) = z.map (eval 0)) : c = z := by
  have key : ∀ m i j, (c i j).coeff m = (z i j).coeff m := by
    intro m
    induction m with
    | zero =>
      intro i j
      rw [coeff_zero_eq_eval_zero, coeff_zero_eq_eval_zero]
      exact congrFun₂ h0 i j
    | succ m ih =>
      intro i j
      have hcm := congrArg (fun q => q.coeff m) (hc i j)
      have hzm := congrArg (fun q => q.coeff m) (hz i j)
      simp only [coeff_derivative, Matrix.mul_apply, finsetSum_coeff, Matrix.map_apply,
        coeff_mul_C] at hcm hzm
      have hne : ((m : F) + 1) ≠ 0 := Nat.cast_add_one_ne_zero m
      refine mul_right_cancel₀ hne ?_
      rw [hcm, hzm]
      exact sum_congr rfl fun l _ => by rw [ih i l]
  ext i j m
  exact key m i j

end Uniqueness

namespace UnitriangularEquations

variable {F : Type u} [Field F] {n : ℕ}

/-- A family of polynomials in the matrix entries inducing an endomorphism of the solution
monoids of `G` over every commutative `F`-algebra. -/
structure PolyEndo (G : UnitriangularEquations F n) where
  /-- The polynomials giving the entries of the image matrix. -/
  P : Fin n × Fin n → MvPolynomial (Fin n × Fin n) F
  mem_points' : ∀ (R : Type u) [CommRing R] [Algebra F R] (g : Matrix (Fin n) (Fin n) R),
    g ∈ G.points R → polyMap P g ∈ G.points R
  map_mul' : ∀ (R : Type u) [CommRing R] [Algebra F R] (g h : Matrix (Fin n) (Fin n) R),
    g ∈ G.points R → h ∈ G.points R → polyMap P (g * h) = polyMap P g * polyMap P h

namespace PolyEndo

variable {G : UnitriangularEquations F n} (φ : PolyEndo G)

theorem map_one : polyMap φ.P (1 : Matrix (Fin n) (Fin n) F) = 1 := by
  set x := polyMap φ.P (1 : Matrix (Fin n) (Fin n) F) with hx
  have hmem : x ∈ G.points F := φ.mem_points' F 1 (one_mem_points F)
  have hxx : x = x * x := by
    rw [hx, ← φ.map_mul' F 1 1 (one_mem_points F) (one_mem_points F), mul_one]
  have hnil : IsNilpotent (x - 1) := ⟨n, pow_eq_zero_of_mem_nfilt (sub_one_mem_nfilt hmem)⟩
  have hunit : IsUnit x := by
    have := hnil.isUnit_add_one
    rwa [sub_add_cancel] at this
  obtain ⟨u, hu⟩ := hunit
  rw [← hu]
  have h : (u : Matrix (Fin n) (Fin n) F) * u = u * 1 := by
    rw [mul_one, hu]
    exact hxx.symm
  exact (Units.mul_right_inj u).1 h

/-- The differential at `1` of the endomorphism. -/
def diff : Matrix (Fin n) (Fin n) F →ₗ[F] Matrix (Fin n) (Fin n) F := polyDiff φ.P

theorem diff_mem_lie {Y : Matrix (Fin n) (Fin n) F} (hY : Y ∈ G.lie) : φ.diff Y ∈ G.lie := by
  rw [mem_lie_iff] at hY ⊢
  have h := polyMap_dualMat_one φ.map_one (R := F) Y
  have e : ∀ M : Matrix (Fin n) (Fin n) F, M.map (algebraMap F F) = M := fun M => by
    ext; rfl
  rw [e, e] at h
  rw [diff, ← h]
  exact φ.mem_points' _ _ hY

/-- `P(g + ε g Y) = P(g) + ε P(g) dP(Y)` for a solution `g` and a tangent vector `Y`. -/
theorem polyMap_dualMat_mul {R : Type u} [CommRing R] [Algebra F R]
    {g : Matrix (Fin n) (Fin n) R} (hg : g ∈ G.points R) {Y : Matrix (Fin n) (Fin n) F}
    (hY : Y ∈ G.lie) :
    polyMap φ.P (dualMat g (g * Y.map (algebraMap F R))) =
      dualMat (polyMap φ.P g) (polyMap φ.P g * (φ.diff Y).map (algebraMap F R)) := by
  rw [dualMat_mul_eq (F := F), dualMat_mul_eq (F := F),
    φ.map_mul' _ _ _ (map_mem_points _ hg) (dualMat_one_mem_points hY), polyMap_map,
    polyMap_dualMat_one φ.map_one]
  rfl

open Polynomial in
theorem expPath_mem_points [CharZero F] {Y : Matrix (Fin n) (Fin n) F} (hY : Y ∈ G.lie) :
    expPath Y ∈ G.points F[X] := fun _ hf => matEval_expPath_eq_zero hY hf

open Polynomial in
/-- The path `t ↦ P(exp (t Y))` solves `c' = c · dP Y`. -/
theorem derivative_polyMap_expPath [CharZero F] {Y : Matrix (Fin n) (Fin n) F}
    (hY : Y ∈ G.lie) (i j : Fin n) :
    derivative (polyMap φ.P (expPath Y) i j) =
      (polyMap φ.P (expPath Y) * (φ.diff Y).map C) i j := by
  have hYn : Y ^ n = 0 := pow_eq_zero_of_mem_nfilt (lie_mem_nfilt hY)
  have h := congrArg TrivSqZeroExt.snd
    (congrFun₂ (φ.polyMap_dualMat_mul (expPath_mem_points hY) hY) i j)
  rw [polyMap, snd_matEval_dualMat] at h
  simp only [dualMat, TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr,
    zero_add, Polynomial.algebraMap_eq] at h
  rw [polyMap, derivative_matEval, ← h]
  refine sum_congr rfl fun p _ => ?_
  rw [derivative_expPath hYn]

/-- Naturality of the exponential: `P(exp Y) = exp (dP Y)`. -/
theorem polyMap_uexp [CharZero F] {Y : Matrix (Fin n) (Fin n) F} (hY : Y ∈ G.lie) :
    polyMap φ.P (uexp F n Y) = uexp F n (φ.diff Y) := by
  have hdY : (φ.diff Y) ^ n = 0 := pow_eq_zero_of_mem_nfilt (lie_mem_nfilt (φ.diff_mem_lie hY))
  have key : polyMap φ.P (expPath Y) = expPath (φ.diff Y) := by
    refine eq_of_derivative_eq_mul (φ.diff Y) (φ.derivative_polyMap_expPath hY)
      (derivative_expPath hdY) ?_
    rw [polyMap_map_eval, eval_zero_expPath, eval_zero_expPath, φ.map_one]
  have h1 := congrArg (fun c => c.map (Polynomial.eval (1 : F))) key
  simp only [polyMap_map_eval, eval_expPath, one_smul] at h1
  exact h1

/-- `dP (log g) = log (P g)` for a rational solution `g`. -/
theorem diff_ulog [CharZero F] {g : Matrix (Fin n) (Fin n) F} (hg : g ∈ G.points F) :
    φ.diff (ulog F n g) = ulog F n (polyMap φ.P g) := by
  have hL := ulog_mem_lie hg
  have h := φ.polyMap_uexp hL
  rw [uexp_ulog (pow_eq_zero_of_mem_nfilt (sub_one_mem_nfilt hg))] at h
  rw [h, ulog_uexp (pow_eq_zero_of_mem_nfilt (lie_mem_nfilt (φ.diff_mem_lie hL)))]

theorem pow_diff_mem_lie {Y : Matrix (Fin n) (Fin n) F} (hY : Y ∈ G.lie) (m : ℕ) :
    (φ.diff ^ m) Y ∈ G.lie := by
  induction m with
  | zero => rw [pow_zero, Module.End.one_apply]; exact hY
  | succ m ih => rw [pow_succ', Module.End.mul_apply]; exact φ.diff_mem_lie ih

theorem diff_ulog_uexp_mul [CharZero F] {a b : Matrix (Fin n) (Fin n) F} (ha : a ∈ G.lie)
    (hb : b ∈ G.lie) :
    φ.diff (ulog F n (uexp F n a * uexp F n b)) =
      ulog F n (uexp F n (φ.diff a) * uexp F n (φ.diff b)) := by
  rw [φ.diff_ulog (mul_mem_points (uexp_mem_points ha) (uexp_mem_points hb)),
    φ.map_mul' F _ _ (uexp_mem_points ha) (uexp_mem_points hb), φ.polyMap_uexp ha,
    φ.polyMap_uexp hb]

theorem pow_diff_ulog_uexp_mul [CharZero F] {a b : Matrix (Fin n) (Fin n) F} (ha : a ∈ G.lie)
    (hb : b ∈ G.lie) (m : ℕ) :
    (φ.diff ^ m) (ulog F n (uexp F n a * uexp F n b)) =
      ulog F n (uexp F n ((φ.diff ^ m) a) * uexp F n ((φ.diff ^ m) b)) := by
  induction m with
  | zero => simp only [pow_zero, Module.End.one_apply]
  | succ m ih =>
    rw [pow_succ', Module.End.mul_apply, ih,
      φ.diff_ulog_uexp_mul (φ.pow_diff_mem_lie ha m) (φ.pow_diff_mem_lie hb m),
      Module.End.mul_apply, Module.End.mul_apply]

/-- The differential restricted to the tangent space. -/
def diffLie : G.lie →ₗ[F] G.lie := φ.diff.restrict fun _ hY => φ.diff_mem_lie hY

theorem coe_diffLie (w : G.lie) : (φ.diffLie w : Matrix (Fin n) (Fin n) F) = φ.diff w := rfl

/-- If `ψ` inverts `φ` on rational solutions, then `dψ` inverts `dφ` on tangent vectors. -/
theorem diff_diff_of_inverse [CharZero F] (ψ : PolyEndo G)
    (h : ∀ g ∈ G.points F, polyMap ψ.P (polyMap φ.P g) = g) {Y : Matrix (Fin n) (Fin n) F}
    (hY : Y ∈ G.lie) : ψ.diff (φ.diff Y) = Y := by
  have h1 := h _ (uexp_mem_points hY)
  rw [φ.polyMap_uexp hY, ψ.polyMap_uexp (φ.diff_mem_lie hY)] at h1
  have h2 := congrArg (ulog F n) h1
  rwa [ulog_uexp (pow_eq_zero_of_mem_nfilt (lie_mem_nfilt (ψ.diff_mem_lie (φ.diff_mem_lie hY)))),
    ulog_uexp (pow_eq_zero_of_mem_nfilt (lie_mem_nfilt hY))] at h2

theorem diffLie_injective_of_inverse [CharZero F] (ψ : PolyEndo G)
    (h : ∀ g ∈ G.points F, polyMap ψ.P (polyMap φ.P g) = g) : Function.Injective φ.diffLie := by
  intro w w' hww'
  apply Subtype.ext
  have := congrArg (fun v : G.lie => ψ.diff (v : Matrix (Fin n) (Fin n) F)) hww'
  simp only [coe_diffLie] at this
  rwa [φ.diff_diff_of_inverse ψ h w.2, φ.diff_diff_of_inverse ψ h w'.2] at this

/-- The largest `dφ`-stable subspace of the tangent space contained in the `k`-th
superdiagonal filtration step: tangent vectors all of whose images under powers of `dφ` lie
in `nfilt F n k`. -/
def flag (k : ℕ) : Submodule F G.lie :=
  ⨅ m : ℕ, (nfilt F n k).comap ((φ.diff ^ m) ∘ₗ G.lie.subtype)

theorem mem_flag {k : ℕ} {w : G.lie} :
    w ∈ φ.flag k ↔ ∀ m : ℕ, (φ.diff ^ m) (w : Matrix (Fin n) (Fin n) F) ∈ nfilt F n k := by
  simp only [flag, Submodule.mem_iInf, Submodule.mem_comap, LinearMap.comp_apply,
    Submodule.subtype_apply]

theorem flag_one : φ.flag 1 = ⊤ :=
  eq_top_iff.2 fun w _ => φ.mem_flag.2 fun m => lie_mem_nfilt (φ.pow_diff_mem_lie w.2 m)

theorem flag_zero : φ.flag 0 = ⊤ :=
  eq_top_iff.2 fun w _ => φ.mem_flag.2 fun m =>
    nfilt_anti (Nat.zero_le 1) (lie_mem_nfilt (φ.pow_diff_mem_lie w.2 m))

theorem flag_eq_bot : φ.flag n = ⊥ := by
  refine eq_bot_iff.2 fun w hw => ?_
  have h := φ.mem_flag.1 hw 0
  rw [pow_zero, Module.End.one_apply] at h
  rw [Submodule.mem_bot]
  exact Subtype.ext (eq_zero_of_mem_nfilt h)

theorem flag_antitone : Antitone φ.flag :=
  fun _ _ hab _ hw => φ.mem_flag.2 fun m => nfilt_anti hab (φ.mem_flag.1 hw m)

theorem map_diffLie_flag_le (k : ℕ) : (φ.flag k).map φ.diffLie ≤ φ.flag k := by
  rintro _ ⟨w, hw, rfl⟩
  refine φ.mem_flag.2 fun m => ?_
  rw [coe_diffLie, ← Module.End.mul_apply, ← pow_succ]
  exact φ.mem_flag.1 hw (m + 1)

theorem map_diffLie_flag (hinj : Function.Injective φ.diffLie) (k : ℕ) :
    (φ.flag k).map φ.diffLie = φ.flag k :=
  Submodule.eq_of_le_of_finrank_eq (φ.map_diffLie_flag_le k)
    (Submodule.equivMapOfInjective _ hinj _).finrank_eq.symm

end PolyEndo

/-- The coordinate of a product in exponential coordinates: `log (exp a * exp b)`. -/
def logMul [CharZero F] (G : UnitriangularEquations F n) (a b : G.lie) : G.lie :=
  ⟨ulog F n (uexp F n (a : Matrix (Fin n) (Fin n) F) * uexp F n (b : Matrix (Fin n) (Fin n) F)),
    ulog_mem_lie (mul_mem_points (uexp_mem_points a.2) (uexp_mem_points b.2))⟩

theorem coe_logMul [CharZero F] (G : UnitriangularEquations F n) (a b : G.lie) :
    (G.logMul a b : Matrix (Fin n) (Fin n) F) =
      ulog F n (uexp F n (a : Matrix (Fin n) (Fin n) F) * uexp F n (b : Matrix (Fin n) (Fin n) F)) :=
  rfl

/-- Multiplication in exponential coordinates is triangular with identity diagonal along the
flag of a polynomial endomorphism. -/
theorem PolyEndo.logMul_perturb_mem_flag [CharZero F] {G : UnitriangularEquations F n}
    (φ : PolyEndo G) {k : ℕ} (a b : G.lie) {wa wb : G.lie} (hwa : wa ∈ φ.flag k)
    (hwb : wb ∈ φ.flag k) :
    G.logMul (a + wa) (b + wb) - G.logMul a b - (wa + wb) ∈ φ.flag (k + 1) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [zero_add, φ.flag_one]
    exact Submodule.mem_top
  refine φ.mem_flag.2 fun m => ?_
  show (φ.diff ^ m) (ulog F n (uexp F n ((a : Matrix (Fin n) (Fin n) F) + wa) *
      uexp F n ((b : Matrix (Fin n) (Fin n) F) + wb)) -
      ulog F n (uexp F n (a : Matrix (Fin n) (Fin n) F) * uexp F n (b : Matrix (Fin n) (Fin n) F)) -
      ((wa : Matrix (Fin n) (Fin n) F) + wb)) ∈ nfilt F n (k + 1)
  rw [map_sub, map_sub, map_add, φ.pow_diff_ulog_uexp_mul (add_mem a.2 wa.2) (add_mem b.2 wb.2),
    φ.pow_diff_ulog_uexp_mul a.2 b.2, map_add, map_add]
  exact ulog_uexp_mul_perturb_mem_nfilt hk (lie_mem_nfilt (φ.pow_diff_mem_lie a.2 m))
    (lie_mem_nfilt (φ.pow_diff_mem_lie b.2 m)) (φ.mem_flag.1 hwa m) (φ.mem_flag.1 hwb m)

end UnitriangularEquations

end Langlands.GroupScheme.Unipotent

end
