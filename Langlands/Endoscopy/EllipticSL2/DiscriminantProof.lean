import Langlands.Endoscopy.EllipticSL2.Discriminant
import Langlands.GroupScheme.SpecialLinearTorus
import Langlands.GroupScheme.Lie.InnerAdjoint
import Langlands.GroupScheme.Lie.SpecialLinearRootColumn
import Langlands.Weil.Representation.Semisimplification
import Mathlib.LinearAlgebra.Charpoly.BaseChange
import Mathlib.Tactic.LinearCombination

/-! # The signed moving determinant and the elliptic discriminant in SL₂ -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj MatrixGroups

namespace Langlands.Endoscopy.EllipticSL2

open GroupScheme SimultaneousTransfer

universe u

variable {F : Type u} [Field F]

section Quotient

open Polynomial

/-- A simple zero root of the characteristic polynomial accounts for the entire
kernel. The other factor has constant term equal to the moving determinant in
dimension three. -/
private theorem movingDet_of_simple_zero {V : Type u} [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] (a : Module.End F V) (hdim : Module.finrank F V = 3)
    (q : F[X]) (hq : q.eval 0 ≠ 0) (h : (LinearMap.id - a).charpoly = X * q) :
    movingDet a = q.eval 0 := by
  let b := LinearMap.id - a
  let W := LinearMap.ker b
  have hw : W ≤ W.comap b := by
    intro x hx
    change b x ∈ W
    rw [LinearMap.mem_ker.mp hx]
    exact W.zero_mem
  have hz : (b.restrict hw : W →ₗ[F] W) = 0 := by
    exact LinearMap.ext fun v => Subtype.ext (LinearMap.mem_ker.mp v.property)
  let c := W.mapQ W b hw
  have he : X * q = X ^ Module.finrank F W * c.charpoly := by
    rw [← h]
    change b.charpoly = _
    rw [FiniteRepresentation.charpoly_eq_charpoly_restrict_mul_charpoly_mapQ W b hw,
      hz, LinearMap.charpoly_zero]
  have hn : W ≠ ⊥ := by
    apply LinearMap.det_eq_zero_iff_ker_ne_bot.mp
    rw [LinearMap.det_eq_sign_charpoly_coeff, coeff_zero_eq_eval_zero]
    change _ * (LinearMap.id - a).charpoly.eval 0 = 0
    simp [h]
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (mt Submodule.finrank_eq_zero.mp hn)
  rw [hk, pow_succ', mul_assoc] at he
  have hq' := mul_left_cancel₀ X_ne_zero he
  have hk0 : k = 0 := by
    by_contra hne
    apply hq
    rw [hq', eval_mul, eval_pow, eval_X, zero_pow hne, zero_mul]
  have hdim' : Module.finrank F (V ⧸ W) = 2 := by
    have := W.finrank_quotient_add_finrank
    rw [hdim, hk, hk0] at this
    omega
  change c.det = _
  rw [LinearMap.det_eq_sign_charpoly_coeff, hdim', coeff_zero_eq_eval_zero, hq', hk0]
  simp

end Quotient

section Matrices

private def entries (Y : Matrix (Fin 2) (Fin 2) F) : Fin 3 → F :=
  ![Y 0 0, Y 0 1, Y 1 0]

private theorem last_entry (Y : Matrix (Fin 2) (Fin 2) F) (hY : Y.trace = 0) :
    Y 1 1 = -Y 0 0 := by
  simpa [Matrix.trace, Fin.sum_univ_two, eq_neg_iff_add_eq_zero, add_comm] using hY

/-- Adjoint matrix in the order diagonal, upper, lower. -/
private def adjMatrix (a b c d : F) : Matrix (Fin 3) (Fin 3) F :=
  !![a * d + b * c, -(a * c), b * d;
     -(2 * a * b), a ^ 2, -(b ^ 2);
     2 * c * d, -(c ^ 2), d ^ 2]

private theorem entries_conjugate (δ : SL(2, F)) (Y : Matrix (Fin 2) (Fin 2) F)
    (hY : Y.trace = 0) :
    entries (δ.val * Y * (δ⁻¹).val) =
      (adjMatrix (δ.val 0 0) (δ.val 0 1) (δ.val 1 0) (δ.val 1 1)).toLin' (entries Y) := by
  simp only [entries, Matrix.mul_apply, Fin.sum_univ_two]
  rw [Matrix.SpecialLinearGroup.SL2_inv_expl, Matrix.toLin'_apply]
  funext i
  fin_cases i <;>
    simp [adjMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_three, last_entry Y hY] <;> ring

open Polynomial

set_option maxHeartbeats 800000 in
private theorem charpoly_displacement [CharZero F] (a b c d : F) (hdet : a * d - b * c = 1) :
    (1 - adjMatrix a b c d).charpoly =
      X * (X ^ 2 - C (4 - (a + d) ^ 2) * X + C (4 - (a + d) ^ 2)) := by
  apply Polynomial.funext
  intro t
  rw [Matrix.eval_charpoly, Matrix.det_fin_three]
  simp [Matrix.scalar_apply, adjMatrix]
  calc
    _ = (t - 1) ^ 3 + (t - 1) ^ 2 * ((a + d) ^ 2 - (a * d - b * c)) +
        (t - 1) * (a * d - b * c) * ((a + d) ^ 2 - (a * d - b * c)) +
        (a * d - b * c) ^ 3 := by ring
    _ = _ := by rw [hdet]; ring

private theorem conj_displacement {V : Type u} [AddCommGroup V] [Module F V]
    (e : V ≃ₗ[F] (Fin 3 → F)) (a : Module.End F V) (M : Matrix (Fin 3) (Fin 3) F)
    (h : ∀ x, e (a x) = M.toLin' (e x)) :
    e.conj (LinearMap.id - a) = (1 - M).toLin' := by
  apply LinearMap.ext
  intro v
  obtain ⟨x, rfl⟩ := e.surjective v
  rw [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearMap.comp_apply,
    LinearEquiv.coe_coe, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply,
    map_sub, Matrix.toLin'_one, LinearMap.sub_apply, LinearMap.sub_apply,
    LinearMap.id_apply, LinearMap.id_apply, map_sub, h]

end Matrices

set_option backward.isDefEq.respectTransparency false

local instance (F : Type u) [Field F] : IsAffineHom (group F).X.hom :=
  SpecialLinear.isAffineHom_groupScheme (Fin 2) (CommRingCat.of F)

local instance (F : Type u) [Field F] : LocallyOfFiniteType (group F).X.hom :=
  SpecialLinear.locallyOfFiniteType_groupScheme (Fin 2) (CommRingCat.of F)

section LieCoordinates

open SpecialLinear

local notation "L" => Additive (lieKernel (group F) F)

private def coordinates : L →ₗ[F] (Fin 3 → F) where
  toFun x := entries (lieMatrix x)
  map_add' x y := by
    rw [map_add]
    funext i
    fin_cases i <;> rfl
  map_smul' c x := by
    rw [map_smul]
    funext i
    fin_cases i <;> rfl

private def lieCoordinates : L ≃ₗ[F] (Fin 3 → F) := by
  apply LinearEquiv.ofBijective coordinates
  constructor
  · intro x y h
    have h₀ : lieMatrix x 0 0 = lieMatrix y 0 0 := congrFun h 0
    have h₁ : lieMatrix x 0 1 = lieMatrix y 0 1 := congrFun h 1
    have h₂ : lieMatrix x 1 0 = lieMatrix y 1 0 := congrFun h 2
    apply lieMatrix_injective (R := CommRingCat.of F) (A := F)
    ext i j
    fin_cases i <;> fin_cases j
    · exact h₀
    · exact h₁
    · exact h₂
    · exact (last_entry _ (trace_lieMatrix x)).trans
        ((congrArg Neg.neg h₀).trans (last_entry _ (trace_lieMatrix y)).symm)
  · intro v
    obtain ⟨x, hx⟩ := exists_lieMatrix_eq (R := CommRingCat.of F)
      !![v 0, v 1; v 2, -v 0] (by simp [Matrix.trace, Fin.sum_univ_two])
    refine ⟨x, ?_⟩
    change entries (lieMatrix x) = v
    rw [hx]
    funext i
    fin_cases i <;> rfl

set_option maxHeartbeats 800000 in
private theorem lieMatrix_differential (p : rationalPoints (group F)) (x : L) :
    lieMatrix (adjointDifferential (Iso.refl (group F)) p x) =
      (rationalMatrix F p).val * lieMatrix x * ((rationalMatrix F p)⁻¹).val := by
  rw [adjointDifferential, adjointAt, Iso.trans_hom, Iso.refl_hom,
    Category.id_comp, Lie.targetMapLinear_innerIso]
  have hp : (group F).constantPoint p ((algSpec (CommRingCat.of F)).obj
      (Opposite.op (CommAlgCat.of F F))) = GaloisPointComparison.rationalCoeffEquiv F (group F) p := by
    apply Over.OverMorphism.ext
    rw [GaloisPointComparison.rationalCoeffEquiv_left]
    change Spec.map (CommRingCat.ofHom (algebraMap F F)) ≫ p.left = p.left
    simp
  rw [hp]
  exact SpecialLinear.FinSucc.lieMatrix_adjoint (k := F) (n := 1)
    (GaloisPointComparison.rationalCoeffEquiv F (group F) p) x

set_option maxHeartbeats 800000 in
private theorem coordinates_displacement (δ : SL(2, F)) :
    (lieCoordinates (F := F)).conj
        (LinearMap.id - adjointDifferential (Iso.refl (group F)) ((rationalMatrix F).symm δ)) =
      (1 - adjMatrix (δ.val 0 0) (δ.val 0 1) (δ.val 1 0) (δ.val 1 1)).toLin' := by
  apply conj_displacement
  intro x
  change entries (lieMatrix (adjointDifferential (Iso.refl (group F))
    ((rationalMatrix F).symm δ) x)) = _
  rw [lieMatrix_differential, MulEquiv.apply_symm_apply]
  exact entries_conjugate δ _ (trace_lieMatrix x)

end LieCoordinates

open Polynomial in
set_option maxHeartbeats 800000 in
/-- The signed determinant of `1 - Ad(δ)` on the moving quotient of the Lie algebra. -/
theorem signedDiscriminant_eq [CharZero F] (δ : SL(2, F)) (hδ : δ.val.trace ^ 2 ≠ 4) :
    signedDiscriminant ((rationalMatrix F).symm δ) = 4 - δ.val.trace ^ 2 := by
  let D := 4 - δ.val.trace ^ 2
  let q : F[X] := X ^ 2 - C D * X + C D
  have hq : q.eval 0 = D := by simp [q]
  have hdim : Module.finrank F (Additive (lieKernel (group F) F)) = 3 :=
    (lieCoordinates (F := F)).finrank_eq.trans (Module.finrank_fin_fun F)
  unfold signedDiscriminant
  refine (movingDet_of_simple_zero _ hdim q ?_ ?_).trans hq
  · rw [hq]
    exact sub_ne_zero.mpr (Ne.symm hδ)
  · rw [← (lieCoordinates (F := F)).charpoly_conj, coordinates_displacement,
      Matrix.charpoly_toLin']
    have hd := δ.property
    rw [Matrix.det_fin_two] at hd
    simpa only [q, D, Matrix.trace_fin_two] using charpoly_displacement _ _ _ _ hd

/-- The trace determines the square of the difference of the two eigenvalues. -/
theorem trace_sq_sub_four {d : F} (z : Torus d) (δ : SL(2, F))
    (ht : δ.val.trace = (embed d z).val.trace) :
    δ.val.trace ^ 2 - 4 = 4 * d * z.val.val.im ^ 2 := by
  have hz := (embed d z).property
  rw [embed_val, matrix_apply, Matrix.det_fin_two_of] at hz
  rw [ht, embed_val, matrix_apply, Matrix.trace_fin_two_of]
  linear_combination 4 * hz

set_option maxHeartbeats 800000 in
/-- Signed and residue-normalized absolute discriminants for regular SL₂. -/
theorem discriminant : DiscriminantStatement.{u} := by
  constructor
  · intro F _ _ δ hδ
    exact signedDiscriminant_eq δ hδ
  · intro F _ _ _ _ _ d hd z hb δ ht
    let v := LocalField.residueNormalizedAbsoluteValue F
    have hd0 : d ≠ 0 := by
      intro h
      apply hd.out
      rw [h]
      exact IsSquare.zero
    have ht' := trace_sq_sub_four z δ ht
    have hne : δ.val.trace ^ 2 - 4 ≠ 0 := by
      rw [ht']
      exact mul_ne_zero (mul_ne_zero (by norm_num) hd0) (pow_ne_zero _ hb)
    refine ⟨ht', ?_, ?_, ?_⟩
    · change (Real.sqrt (v (signedDiscriminant ((rationalMatrix F).symm δ))) : ℂ) =
        (Real.sqrt (v (δ.val.trace ^ 2 - 4)) : ℂ)
      rw [signedDiscriminant_eq δ (sub_ne_zero.mp hne), v.map_sub]
    · have hfac : δ.val.trace ^ 2 - 4 = (2 * z.val.val.im) ^ 2 * d := by rw [ht']; ring
      change (Real.sqrt (v (δ.val.trace ^ 2 - 4)) : ℂ) = _
      rw [hfac, map_mul, map_pow, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (v.nonneg _)]
    · exact Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (v.pos hne)).ne'

end Langlands.Endoscopy.EllipticSL2
