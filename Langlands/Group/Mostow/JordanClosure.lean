import Langlands.Analysis.ExponentialPolynomialSeriesUniqueness
import Langlands.Geometry.Manifold.LinearLieGroup.ClosedSubgroup
import Langlands.Group.AlgebraicMatrixPowers
import Langlands.LinearAlgebra.JordanChevalleyFunctoriality
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.LinearAlgebra.Eigenspace.Semisimple
import Mathlib.LinearAlgebra.Matrix.Basis

/-! # Semisimple parts of one-parameter subgroups of polynomially defined matrix groups -/

noncomputable section

open Matrix NormedSpace Polynomial Filter
open scoped Matrix.Norms.Operator
open Langlands.LinearLieGroup Langlands.Group.AlgebraicMatrixPowers
  Langlands.GroupScheme.GeneralLinear

set_option autoImplicit false

namespace Langlands.Group.Mostow

/-! ## Formal exponential polynomials -/

/-- Formal exponential polynomials `∑ μ, e^{t μ} q_μ(u)` in two complex variables. -/
abbrev ExpPoly := AddMonoidAlgebra ℂ[X] ℂ

/-- The character `μ ↦ e^{t μ}` of the additive group of `ℂ`. -/
def expChar (t : ℂ) : Multiplicative ℂ →* ℂ where
  toFun μ := Complex.exp (t * μ.toAdd)
  map_one' := by simp
  map_mul' a b := by simp [mul_add, Complex.exp_add]

/-- Evaluation of a formal exponential polynomial at `(t, u)`. -/
def ev (t u : ℂ) : ExpPoly →+* ℂ :=
  AddMonoidAlgebra.liftNCRingHom (Polynomial.evalRingHom u) (expChar t)
    (fun _ _ => Commute.all _ _)

theorem ev_single (t u μ : ℂ) (q : ℂ[X]) :
    ev t u (AddMonoidAlgebra.single μ q) = q.eval u * Complex.exp (t * μ) := by
  simp [ev, AddMonoidAlgebra.liftNCRingHom, AddMonoidAlgebra.liftNC_single, expChar]

theorem ev_algebraMap (t u c : ℂ) : ev t u (algebraMap ℂ ExpPoly c) = c := by
  rw [AddMonoidAlgebra.coe_algebraMap, Function.comp_apply, ev_single]
  simp

theorem ev_comp_algebraMap (t u : ℂ) : (ev t u).comp (algebraMap ℂ ExpPoly) = RingHom.id ℂ :=
  RingHom.ext fun c => ev_algebraMap t u c

/-- A formal exponential polynomial vanishing on the real diagonal is zero. -/
theorem eq_zero_of_ev_diag (Q : ExpPoly) (hQ : ∀ t : ℝ, ev t t Q = 0) : Q = 0 := by
  classical
  let ι := Q.coeff.support
  have hsum : ∀ t : ℂ, ev t t Q = ∑ i : ι, (Q.coeff i).eval t * Complex.exp ((i : ℂ) * t) := by
    intro t
    conv_lhs => rw [← AddMonoidAlgebra.sum_coeff_single Q]
    rw [Finsupp.sum, map_sum]
    rw [← Finset.sum_coe_sort]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [ev_single, mul_comm (t : ℂ)]
  have hzero := Langlands.Analysis.eq_zero_of_eventually_hasSum_exponentialPolynomial_zero
    (fun i : ι => Q.coeff i) (fun i : ι => (i : ℂ))
    (Q.coeff.support.sup fun μ => (Q.coeff μ).natDegree)
    (fun b => Set.toFinite _) (Subtype.val_injective.injOn)
    (fun i => Finset.le_sup (f := fun μ => (Q.coeff μ).natDegree) i.2)
    (Eventually.of_forall fun t => ⟨Summable.of_finite, by
      have := hasSum_fintype
        (fun i : ι => (Q.coeff i).eval (t : ℂ) * Complex.exp ((i : ℂ) * t))
      rw [← hsum, hQ t] at this
      exact this⟩)
  rw [← AddMonoidAlgebra.coeff_inj]
  refine Finsupp.ext fun μ => ?_
  by_contra hμ
  have hmem : μ ∈ Q.coeff.support := Finsupp.mem_support_iff.mpr (by simpa using hμ)
  exact hμ (by simpa using hzero ⟨μ, hmem⟩)

/-! ## Exponentials of diagonalizable and nilpotent matrices -/

variable {ι : Type} [Fintype ι] [DecidableEq ι]

local notation "Mat" => Matrix ι ι ℂ

/-- The exponential of a multiple of a matrix with `N ^ k = 0` is a finite sum. -/
theorem exp_smul_eq_sum_of_pow_eq_zero (N : Mat) {k : ℕ} (hk : N ^ k = 0) (u : ℂ) :
    exp (u • N) = ∑ m ∈ Finset.range k, ((m.factorial : ℂ)⁻¹ * u ^ m) • N ^ m := by
  rw [exp_eq_tsum ℂ]
  beta_reduce
  rw [tsum_eq_sum (s := Finset.range k)]
  · refine Finset.sum_congr rfl fun m _ => ?_
    rw [smul_pow, smul_smul]
  · intro m hm
    rw [Finset.mem_range, not_lt] at hm
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hm
    rw [smul_pow, pow_add N, hk, zero_mul, smul_zero, smul_zero]

/-- The exponential of a multiple of a diagonalized matrix. -/
theorem exp_smul_of_mul_eq (U : Matˣ) (d : ι → ℂ) (S : Mat)
    (hS : S * U.val = U.val * diagonal d) (a : ℂ) :
    exp (a • S) = U.val * diagonal (fun l => Complex.exp (a * d l)) * (U⁻¹).val := by
  have hS' : a • S = U.val * diagonal (a • d) * (U⁻¹).val := by
    rw [diagonal_smul, Matrix.mul_smul, Matrix.smul_mul, ← hS, Matrix.mul_assoc,
      Units.mul_inv, Matrix.mul_one]
  have he : (exp (a • d) : ι → ℂ) = fun l => Complex.exp (a * d l) := by
    funext l
    rw [Pi.coe_exp, Complex.exp_eq_exp_ℂ]
    rfl
  rw [hS', Matrix.exp_units_conj, Matrix.exp_diagonal, he]

omit [Fintype ι] [DecidableEq ι] in
theorem map_smul_ringHom {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (c : R)
    (A : Matrix ι ι R) : (c • A).map f = f c • A.map f := by
  ext i j
  simp

/-- The formal exponential-polynomial matrix of `exp (t S) exp (u N)`, when `S U = U D`
for the diagonal matrix `D` with entries `d` and `N ^ k = 0`. -/
def formalMatrix (U : Matˣ) (d : ι → ℂ) (N : Mat) (k : ℕ) :
    Matrix ι ι ExpPoly :=
  U.val.map (algebraMap ℂ ExpPoly) * diagonal (fun l => AddMonoidAlgebra.single (d l) 1) *
    (U⁻¹).val.map (algebraMap ℂ ExpPoly) *
    ∑ m ∈ Finset.range k,
      AddMonoidAlgebra.single (0 : ℂ) (C ((m.factorial : ℂ)⁻¹) * X ^ m) •
        (N ^ m).map (algebraMap ℂ ExpPoly)

theorem map_ev_formalMatrix (U : Matˣ) (d : ι → ℂ) (N : Mat) (k : ℕ) (t u : ℂ) :
    (formalMatrix U d N k).map (ev t u) =
      U.val * diagonal (fun l => Complex.exp (t * d l)) * (U⁻¹).val *
        ∑ m ∈ Finset.range k, ((m.factorial : ℂ)⁻¹ * u ^ m) • N ^ m := by
  have hmap : ∀ A : Mat, (A.map (algebraMap ℂ ExpPoly)).map (ev t u) = A := fun A => by
    ext i j
    simp [ev_single]
  have hdiag : (diagonal (fun l => AddMonoidAlgebra.single (d l) (1 : ℂ[X]))).map (ev t u) =
      diagonal (fun l => Complex.exp (t * d l)) := by
    rw [Matrix.diagonal_map (map_zero _)]
    congr 1
    funext l
    rw [ev_single]
    simp
  have hsum : (∑ m ∈ Finset.range k, AddMonoidAlgebra.single (0 : ℂ)
      (C ((m.factorial : ℂ)⁻¹) * X ^ m) • (N ^ m).map (algebraMap ℂ ExpPoly)).map (ev t u) =
      ∑ m ∈ Finset.range k, ((m.factorial : ℂ)⁻¹ * u ^ m) • N ^ m := by
    rw [← RingHom.mapMatrix_apply, map_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [RingHom.mapMatrix_apply, map_smul_ringHom, hmap, ev_single]
    simp
  rw [formalMatrix, ← RingHom.mapMatrix_apply, map_mul, map_mul, map_mul]
  simp only [RingHom.mapMatrix_apply]
  rw [hmap, hmap, hdiag, hsum]

/-- The entries of `exp (t S) exp (u N)` are values of the formal matrix. -/
theorem exp_mul_exp_eq_map_ev (U : Matˣ) (d : ι → ℂ) (S N : Mat)
    (hS : S * U.val = U.val * diagonal d) {k : ℕ} (hk : N ^ k = 0) (t u : ℂ) :
    exp (t • S) * exp (u • N) = (formalMatrix U d N k).map (ev t u) := by
  rw [map_ev_formalMatrix, exp_smul_of_mul_eq U d S hS t, exp_smul_eq_sum_of_pow_eq_zero N hk u]

/-! ## Diagonalization -/

/-- A semisimple complex matrix has an eigenbasis. -/
theorem exists_eigenbasis_of_isSemisimple (g : Mat)
    (hg : Module.End.IsSemisimple g.toLin') :
    ∃ (b : Module.Basis ι ℂ (ι → ℂ)) (d : ι → ℂ),
      ∀ i, g.toLin' (b i) = d i • b i := by
  let S : Set (ι → ℂ) :=
    ⋃ z : ℂ, (Module.End.eigenspace g.toLin' z : Set (ι → ℂ))
  have hS : Submodule.span ℂ S = ⊤ := by
    change Submodule.span ℂ (⋃ z : ℂ, (Module.End.eigenspace g.toLin' z : Set (ι → ℂ))) = ⊤
    rw [← Submodule.iSup_eq_span]
    exact hg.iSup_eigenspace_eq_top
  obtain ⟨T, hTS, hspan, hli⟩ := exists_linearIndependent ℂ S
  let : Finite T := hli.finite_of_isNoetherian
  let : Fintype T := Fintype.ofFinite T
  let b₀ : Module.Basis T ℂ (ι → ℂ) := Module.Basis.mk hli (by
    rw [Subtype.range_coe_subtype, Set.ofPred_mem_eq, hspan, hS])
  have hn : Fintype.card T = Fintype.card ι :=
    (Module.finrank_eq_card_basis b₀).symm.trans (Module.finrank_fintype_fun_eq_card ℂ)
  let e := Fintype.equivOfCardEq hn
  let b := b₀.reindex e
  have hb (i : ι) : b i ∈ S := by
    change b₀.reindex e i ∈ S
    rw [Module.Basis.reindex_apply]
    change Module.Basis.mk hli _ (e.symm i) ∈ S
    rw [Module.Basis.mk_apply]
    exact hTS (e.symm i).property
  choose d hd using fun i : ι => Set.mem_iUnion.mp (hb i)
  exact ⟨b, d, fun i => Module.End.mem_eigenspace_iff.mp (hd i)⟩

/-- A semisimple complex matrix is diagonalized by an invertible matrix. -/
theorem exists_unit_mul_eq_diagonal_of_isSemisimple (g : Mat)
    (hg : Module.End.IsSemisimple g.toLin') :
    ∃ (U : Matˣ) (d : ι → ℂ), g * U.val = U.val * Matrix.diagonal d := by
  obtain ⟨b, d, hb⟩ := exists_eigenbasis_of_isSemisimple g hg
  let j := Pi.basisFun ℂ ι
  let V := j.toMatrix b
  let _ : Invertible V := j.invertibleToMatrix b
  refine ⟨unitOfInvertible V, d, ?_⟩
  ext i k
  rw [Matrix.mul_diagonal]
  have h := congrFun (hb k) i
  rw [show g.toLin' (b k) = g *ᵥ b k by rfl] at h
  change (g *ᵥ b k) i = d k * b k i at h
  simpa [V, j, Matrix.mul_apply, Matrix.mulVec, dotProduct, Module.Basis.toMatrix_apply,
    mul_comm (d k)] using h

/-! ## Semisimple parts of one-parameter subgroups -/

/-- The coordinates (entries and inverse entries) of `exp (t S) exp (u N)` as formal
exponential polynomials. -/
def formalCoords (U : Matˣ) (d : ι → ℂ) (N : Mat) (k : ℕ) : Coordinate ι → ExpPoly
  | .entry i j => formalMatrix U d N k i j
  | .inverseEntry i j => formalMatrix U (-d) (-N) k i j

theorem values_expUnit_mul_expUnit (U : Matˣ) (d : ι → ℂ) (S N : Mat)
    (hS : S * U.val = U.val * diagonal d) {k : ℕ} (hk : N ^ k = 0) (hSN : Commute S N)
    (t u : ℂ) :
    values (expUnit Mat (t • S) * expUnit Mat (u • N)) =
      fun κ => ev t u (formalCoords U d N k κ) := by
  funext κ
  cases κ with
  | entry i j =>
    change (exp (t • S) * exp (u • N)) i j = ev t u (formalMatrix U d N k i j)
    rw [exp_mul_exp_eq_map_ev U d S N hS hk t u, Matrix.map_apply]
  | inverseEntry i j =>
    have hS' : (-S) * U.val = U.val * diagonal (-d) := by
      rw [Matrix.neg_mul, hS, ← Matrix.mul_neg]
      congr 1
      ext i j
      by_cases h : i = j <;> simp [h]
    have hk' : (-N) ^ k = 0 := by rw [neg_pow, hk, mul_zero]
    have hinv : (((expUnit Mat (t • S) * expUnit Mat (u • N))⁻¹ : Matˣ) : Mat) =
        exp (t • (-S)) * exp (u • (-N)) := by
      change exp (-(u • N)) * exp (-(t • S)) = exp (t • (-S)) * exp (u • (-N))
      rw [smul_neg, smul_neg]
      exact ((((hSN.smul_left t).smul_right u).neg_left.neg_right).exp_left.exp_right).symm.eq
    change (((expUnit Mat (t • S) * expUnit Mat (u • N))⁻¹ : Matˣ) : Mat) i j =
      ev t u (formalMatrix U (-d) (-N) k i j)
    rw [hinv, exp_mul_exp_eq_map_ev U (-d) (-S) (-N) hS' hk' t u, Matrix.map_apply]

/-- **Semisimple parts of one-parameter subgroups.** Let `H` be a subgroup of `GL_ι(ℂ)` cut
out by polynomial equations in the entries and the inverse entries, and let `S + N` be a
matrix with `S` diagonalizable, `N` nilpotent and `S N = N S`. If `exp (t (S + N)) ∈ H` for
every real `t`, then `exp (a S) ∈ H` for every complex `a`. -/
theorem expUnit_smul_mem_of_forall_real (H : Subgroup (GL ι ℂ))
    (hH : IsPolynomiallyDefined H) (U : Matˣ) (d : ι → ℂ) (S N : Mat)
    (hS : S * U.val = U.val * diagonal d) {k : ℕ} (hk : N ^ k = 0) (hSN : Commute S N)
    (hX : ∀ t : ℝ, expUnit Mat ((t : ℂ) • (S + N)) ∈ H) (a : ℂ) :
    expUnit Mat (a • S) ∈ H := by
  obtain ⟨P, hP⟩ := hH
  apply (hP _).mpr
  intro p hp
  set Q : ExpPoly := MvPolynomial.eval₂ (algebraMap ℂ ExpPoly) (formalCoords U d N k) p
    with hQdef
  have hevQ : ∀ b c : ℂ, ev b c Q =
      MvPolynomial.eval (values (expUnit Mat (b • S) * expUnit Mat (c • N))) p := by
    intro b c
    rw [hQdef, MvPolynomial.eval₂_comp_left, ev_comp_algebraMap,
      values_expUnit_mul_expUnit U d S N hS hk hSN b c]
    rfl
  have hQ : Q = 0 := eq_zero_of_ev_diag Q fun t => by
    have hc : expUnit Mat ((t : ℂ) • S) * expUnit Mat ((t : ℂ) • N) =
        expUnit Mat ((t : ℂ) • (S + N)) := by
      apply Units.ext
      change exp ((t : ℂ) • S) * exp ((t : ℂ) • N) = exp ((t : ℂ) • (S + N))
      rw [smul_add, Matrix.exp_add_of_commute _ _ ((hSN.smul_left _).smul_right _)]
    rw [hevQ, hc]
    exact (hP _).mp (hX t) p hp
  have h := hevQ a 0
  have hc : expUnit Mat (a • S) * expUnit Mat ((0 : ℂ) • N) = expUnit Mat (a • S) := by
    apply Units.ext
    change exp (a • S) * exp ((0 : ℂ) • N) = exp (a • S)
    rw [zero_smul, NormedSpace.exp_zero, Matrix.mul_one]
  rw [hQ, map_zero, hc] at h
  exact h.symm

/-- **Jordan closure of the Lie algebra.** The Lie algebra of a closed subgroup of `GL_ι(ℂ)`
cut out by polynomial equations in the entries and inverse entries contains the semisimple
part of each of its elements. -/
theorem jordanSemisimplePart_mem_lieSubmodule (H : Subgroup (GL ι ℂ))
    (hpoly : IsPolynomiallyDefined H) (hH : IsClosed (H : Set (GL ι ℂ))) (X : Mat)
    (hX : X ∈ lieSubmodule H hH) :
    LinearMap.toMatrix' (Langlands.LinearAlgebra.jordanSemisimplePart (Matrix.toLin' X)) ∈
      lieSubmodule H hH := by
  set f : Module.End ℂ (ι → ℂ) := Matrix.toLin' X with hf
  obtain ⟨-, hn, hss, hc⟩ := Langlands.LinearAlgebra.jordanSemisimplePart_properties f
  set S : Mat := LinearMap.toMatrix' (Langlands.LinearAlgebra.jordanSemisimplePart f)
  set N : Mat := LinearMap.toMatrix' (Langlands.LinearAlgebra.jordanNilpotentPart f)
  have hS : Module.End.IsSemisimple S.toLin' := by
    rw [Matrix.toLin'_toMatrix']
    exact hss
  obtain ⟨U, d, hU⟩ := exists_unit_mul_eq_diagonal_of_isSemisimple S hS
  have hN : IsNilpotent N := hn.map (LinearMap.toMatrixAlgEquiv' (R := ℂ) (n := ι))
  obtain ⟨k, hk⟩ := hN
  have hSN : Commute S N :=
    (hc.map (LinearMap.toMatrixAlgEquiv' (R := ℂ) (n := ι))).symm
  have hsum : S + N = X := by
    rw [← LinearMap.toMatrix'_toLin' X]
    change LinearMap.toMatrix' _ + LinearMap.toMatrix' (f - _) = LinearMap.toMatrix' f
    rw [← map_add, add_sub_cancel]
  show ∀ t : ℝ, expUnit Mat (t • S) ∈ H
  intro t
  rw [← Complex.coe_smul]
  refine expUnit_smul_mem_of_forall_real H hpoly U d S N hU hk hSN (fun s => ?_) _
  rw [hsum, Complex.coe_smul]
  exact (mem_lieSubmodule hH).mp hX s

end Langlands.Group.Mostow
