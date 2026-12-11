import Langlands.Representation.RealReductive.ParabolicLeviCartanDiagonalImage

/-!
# Coefficient conjugation on the complex Levi Cartan centralizer
-/

noncomputable section

open scoped TensorProduct Matrix
open Langlands.LinearLieGroup Multiplicative

namespace Langlands.RealReductive.ParabolicPair

open private leftMulMatrix_eq_diagonal
  from Langlands.Representation.RealReductive.ParabolicLeviCartanDiagonalImage

universe u v

variable {A : Type u} [Ring A] [Algebra ℝ A]
  [FiniteDimensional ℝ A] [TopologicalSpace A] [IsModuleTopology ℝ A]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup A G} (P : ParabolicPair R)

local notation "B" => ℂ ⊗[ℝ] A
local notation "M₀" => P.zeroLevi.identityComponent
local notation "ι" => Fin (Module.finrank ℂ B)
local notation "c" => Algebra.TensorProduct.map Complex.conjAe.toAlgHom (AlgHom.id ℝ A)
local notation "realEmbed" => (Algebra.TensorProduct.includeRight : A →ₐ[ℝ] B)
local notation "σ" => Units.map (RingHom.toMonoidHom (AlgHom.toRingHom c))
local notation "bar" => Units.map Complex.conjAe.toAlgHom.toMonoidHom

omit [FiniteDimensional ℝ A] [TopologicalSpace A] [IsModuleTopology ℝ A] in
private theorem ambientConj_smul (z : ℂ) (x : B) : c (z • x) = star z • c x := by
  induction x using TensorProduct.inductionOn with
  | tmul w a =>
      simp [TensorProduct.smul_tmul', smul_eq_mul]
  | add x y hx hy =>
      simp only [smul_add, map_add, hx, hy]

omit [FiniteDimensional ℝ A] [TopologicalSpace A] [IsModuleTopology ℝ A] in
private theorem ambientConj_involutive (x : B) : c (c x) = x := by
  induction x using TensorProduct.inductionOn with
  | tmul z a => simp
  | add x y hx hy => simp only [map_add, hx, hy]

private theorem conj_mem_complexLeviCartanCentralizer {T : LieSubalgebra ℝ (M₀).lieAlgebra}
    {x : Bˣ} (hx : x ∈ P.complexLeviCartanCentralizer T) :
    σ x ∈ P.complexLeviCartanCentralizer T := by
  refine ⟨P.leviGroup.complexHull_conj hx.1, fun X => ?_⟩
  have h := (hx.2 X).map c
  have hj : c (realEmbed ((X : (M₀).lieAlgebra) : A)) =
      realEmbed ((X : (M₀).lieAlgebra) : A) := by
    rw [Algebra.TensorProduct.includeRight_apply, Algebra.TensorProduct.map_tmul]
    simp
  rw [hj] at h
  exact h

/-- Coefficient conjugation restricted to the complex Levi Cartan centralizer. -/
def complexLeviCartanConj {T : LieSubalgebra ℝ (M₀).lieAlgebra}
    (x : P.complexLeviCartanCentralizer T) : P.complexLeviCartanCentralizer T :=
  ⟨σ (x : Bˣ), P.conj_mem_complexLeviCartanCentralizer x.property⟩

private theorem complexLeviCartanConj_involutive {T : LieSubalgebra ℝ (M₀).lieAlgebra}
    (x : P.complexLeviCartanCentralizer T) :
    P.complexLeviCartanConj (P.complexLeviCartanConj x) = x :=
  Subtype.ext (Units.ext (ambientConj_involutive ((x : Bˣ) : B)))

omit [FiniteDimensional ℝ A] [TopologicalSpace A] [IsModuleTopology ℝ A] in
private theorem exists_conjugate_basis_coordinate_ne_zero (b : Module.Basis ι ℂ B) (i : ι) :
    ∃ k, b.repr (c (b k)) i ≠ 0 := by
  by_contra! h
  have he := congrArg (fun x => c x) (b.sum_repr (c (b i)))
  simp only [map_sum, ambientConj_smul, ambientConj_involutive] at he
  have hi := congrArg (fun x => b.repr x i) he
  simp only [map_sum, Finsupp.finsetSum_apply, map_smul, Finsupp.smul_apply, smul_eq_mul,
    h, mul_zero, Finset.sum_const_zero, b.repr_self, Finsupp.single_eq_same] at hi
  exact zero_ne_one hi

omit [FiniteDimensional ℝ A] [TopologicalSpace A] [IsModuleTopology ℝ A] in
private theorem repr_mul_of_diagonal (b : Module.Basis ι ℂ B) {x : B} {w : ι → ℂ}
    (hw : Algebra.leftMulMatrix b x = Matrix.diagonal w) (y : B) (i : ι) :
    b.repr (x * y) i = w i * b.repr y i := by
  have h := congrFun (Algebra.leftMulMatrix_mulVec_repr b x y) i
  rw [hw, Matrix.mulVec_diagonal] at h
  exact h.symm

set_option maxHeartbeats 600000 in
private theorem exists_complexLeviCartanDiagonalHom_conj_coordinate
    {T : LieSubalgebra ℝ (M₀).lieAlgebra} (hR : R.IsConnectedRealPoints)
    (hT : (M₀).IsCompactCartan T) (i : ι) :
    ∃ k, ∀ x : P.complexLeviCartanCentralizer T,
      P.complexLeviCartanDiagonalHom hR hT (P.complexLeviCartanConj x) i =
        bar (P.complexLeviCartanDiagonalHom hR hT x k) := by
  let b := P.complexLeviCartanBasis hT
  let D := P.complexLeviCartanDiagonalHom hR hT
  obtain ⟨k, hk⟩ := exists_conjugate_basis_coordinate_ne_zero b i
  refine ⟨k, fun x => Units.ext ?_⟩
  have hx := leftMulMatrix_eq_diagonal P hR hT x
  have he : ((x : Bˣ) : B) * b k = (D x k : ℂ) • b k := by
    apply b.repr.injective
    ext l
    rw [repr_mul_of_diagonal b hx, map_smul, Finsupp.smul_apply, smul_eq_mul]
    by_cases h : l = k
    · subst l
      rfl
    · simp [b.repr_self, Finsupp.single_eq_of_ne h]
  have hc : ((P.complexLeviCartanConj x : Bˣ) : B) * c (b k) =
      star (D x k : ℂ) • c (b k) := by
    change c ((x : Bˣ) : B) * c (b k) = _
    rw [← map_mul, he, ambientConj_smul]
  have h := congrArg (fun y => b.repr y i) hc
  change b.repr (((P.complexLeviCartanConj x : Bˣ) : B) * c (b k)) i =
    b.repr (star (D x k : ℂ) • c (b k)) i at h
  rw [repr_mul_of_diagonal b (leftMulMatrix_eq_diagonal P hR hT _),
    map_smul, Finsupp.smul_apply, smul_eq_mul] at h
  exact mul_right_cancel₀ hk h

private theorem eval_monomials {I J : Type*} [Fintype I] [Fintype J] (w : I → J → ℤ)
    (t : J → ℂˣ) (a : I → ℤ) :
    dualTorusEvaluation (fun i => dualTorusEvaluation t (ofAdd (w i))) (ofAdd a) =
      dualTorusEvaluation t (ofAdd (fun k => ∑ i, a i * w i k)) := by
  change (∏ i, (∏ k, t k ^ w i k) ^ a i) = ∏ k, t k ^ (∑ i, a i * w i k)
  simp only [← Finset.prod_zpow, ← zpow_mul]
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun k _ => ?_
  change (∏ i, zpowersHom ℂˣ (t k) (ofAdd (w i k * a i))) =
    zpowersHom ℂˣ (t k) (ofAdd (∑ i, a i * w i k))
  rw [ofAdd_sum, map_prod]
  simp only [mul_comm]

private theorem conj_eval {I : Type*} [Fintype I] (t : I → ℂˣ) (a : I → ℤ) :
    bar (dualTorusEvaluation t (ofAdd a)) =
      dualTorusEvaluation (fun k => bar (t k)) (ofAdd a) := by
  change bar (∏ i, t i ^ a i) = ∏ i, bar (t i) ^ a i
  simp only [map_prod, map_zpow]

private theorem conj_unit_involutive (z : ℂˣ) : bar (bar z) = z := by
  apply Units.ext
  exact star_star (z : ℂ)

private theorem evaluation_separates {I : Type*} [Fintype I] {a b : I → ℤ}
    (h : ∀ t : I → ℂˣ, dualTorusEvaluation t (ofAdd a) = dualTorusEvaluation t (ofAdd b)) :
    a = b := by
  classical
  let two := Units.mk0 (2 : ℂ) (by norm_num)
  funext k
  let t (j : I) := if j = k then two else 1
  have hprod (e : I → ℤ) : dualTorusEvaluation t (ofAdd e) = two ^ e k := by
    change (∏ j, t j ^ e j) = _
    rw [Finset.prod_eq_single k (fun j _ hj => by simp [t, hj]) (by simp)]
    simp [t]
  have he := h t
  rw [hprod, hprod] at he
  have hn := congrArg (fun z : ℂˣ => ‖(z : ℂ)‖) he
  simp only [Units.val_zpow_eq_zpow_val, Complex.norm_zpow] at hn
  exact (zpow_right_strictMono₀ (show 1 < ‖(two : ℂ)‖ by change 1 < ‖(2 : ℂ)‖; norm_num)).injective hn

set_option maxHeartbeats 800000 in
/-- In monomial coordinates, coefficient conjugation is scalar conjugation followed by the
monomial action of an involutive integer matrix. -/
theorem exists_complexLeviCartanConjugation {r : ℕ} {T : LieSubalgebra ℝ (M₀).lieAlgebra}
    (hR : R.IsConnectedRealPoints) (hT : (M₀).IsCompactCartan T)
    (C : (Fin r → ℂˣ) ≃* P.complexLeviCartanCentralizer T)
    (lift : Fin r → (ι → ℤ)) (weights : ι → Fin r → ℤ)
    (hlift : ∀ (t : Fin r → ℂˣ) i,
      dualTorusEvaluation (P.complexLeviCartanDiagonalHom hR hT (C t))
        (ofAdd (lift i)) = t i)
    (hweights : ∀ (t : Fin r → ℂˣ) i, P.complexLeviCartanDiagonalHom hR hT (C t) i =
      dualTorusEvaluation t (ofAdd (weights i))) :
    ∃ S : Matrix (Fin r) (Fin r) ℤ, S * S = 1 ∧ ∀ (t : Fin r → ℂˣ),
      σ (C t : Bˣ) = (C (fun i => ∏ k, bar (t k) ^ S i k) : Bˣ) := by
  let D := P.complexLeviCartanDiagonalHom hR hT
  choose j hj using P.exists_complexLeviCartanDiagonalHom_conj_coordinate hR hT
  let W (i : ι) := weights (j i)
  let S : Matrix (Fin r) (Fin r) ℤ := fun i k => ∑ l, lift i l * W l k
  let F (t : Fin r → ℂˣ) (i : Fin r) := dualTorusEvaluation (fun k => bar (t k)) (ofAdd (S i))
  have hF (t : Fin r → ℂˣ) : P.complexLeviCartanConj (C t) = C (F t) := by
    apply C.symm.injective
    rw [C.symm_apply_apply]
    funext i
    rw [← hlift (C.symm (P.complexLeviCartanConj (C t))) i, C.apply_symm_apply]
    have hentries (l : ι) : D (P.complexLeviCartanConj (C t)) l =
        dualTorusEvaluation (fun k => bar (t k)) (ofAdd (W l)) := by
      change P.complexLeviCartanDiagonalHom hR hT (P.complexLeviCartanConj (C t)) l = _
      rw [hj, hweights, conj_eval]
    rw [funext hentries, eval_monomials]
  have hFF (t : Fin r → ℂˣ) : F (F t) = t := by
    apply C.injective
    rw [← hF, ← hF, P.complexLeviCartanConj_involutive]
  have hS (i : Fin r) : (S * S) i = (1 : Matrix (Fin r) (Fin r) ℤ) i := by
    refine evaluation_separates fun t => ?_
    have he (k : Fin r) : bar (F t k) = dualTorusEvaluation t (ofAdd (S k)) := by
      change bar (dualTorusEvaluation (fun l => bar (t l)) (ofAdd (S k))) = _
      rw [conj_eval]
      simp only [conj_unit_involutive]
    have hcomp := congrFun (hFF t) i
    change dualTorusEvaluation (fun k => bar (F t k)) (ofAdd (S i)) = t i at hcomp
    rw [funext he, eval_monomials] at hcomp
    have hrow : (S * S) i = fun k => ∑ l, S i l * S l k := rfl
    rw [hrow, hcomp]
    symm
    change (∏ k, t k ^ (1 : Matrix (Fin r) (Fin r) ℤ) i k) = t i
    simp [Matrix.one_apply]
  exact ⟨S, funext hS, fun t => congrArg Subtype.val (hF t)⟩

end Langlands.RealReductive.ParabolicPair
