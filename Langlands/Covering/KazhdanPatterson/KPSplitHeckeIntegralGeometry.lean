import Langlands.AllField.Group.GL.BlockModulus
import Langlands.BaseChange.GeneralLinearLeviDiscriminant
import Langlands.BaseChange.SplitMatchingQuotient
import Langlands.BaseChange.TwistedLocalDescent.DiscriminantWeight
import Langlands.BaseChange.WeylHaarScaling
import Langlands.Covering.KazhdanPatterson.KPHeckeIntegralStatement
import Langlands.Covering.KazhdanPatterson.KPRootPowerCharacter
import Langlands.Group.GL.RankOneDeterminant
import Langlands.Representation.Exponents.ArbitraryParabolicLeviPoints
import Mathlib.Analysis.Real.Sqrt

/-! # The diagonal Levi and the factors in the split Hecke integral -/

noncomputable section

namespace Langlands.KazhdanPatterson

open BaseChange GeneralLinear GeneralLinear.BlockShape GeneralLinear.Iwasawa JacquetLanglands
open Aubert.General.RepresentedParabolic (subgroupCongrContinuous)
open scoped NNReal

universe u

variable {F : Type u} [Field F] {r : ℕ}

/-- Diagonal regular semisimplicity is the distinctness of the diagonal entries. -/
theorem kp_isRegularSemisimple_diagonalUnits_iff (a : Fin r → Fˣ) :
    IsRegularSemisimple (diagonalUnits a) ↔ Function.Injective a := by
  change (diagonalUnits a).val.charpoly.Separable ↔ _
  rw [diagonalUnits_val, Matrix.charpoly_diagonal, Polynomial.separable_prod_X_sub_C_iff]
  constructor
  · intro h i j hij
    exact h (congrArg Units.val hij)
  · intro h i j hij
    exact h (Units.ext hij)

/-- The base centralizer of a diagonal matrix with distinct entries is the singleton block Levi. -/
theorem kp_glCentralizer_diagonalUnits (a : Fin r → Fˣ) (ha : Function.Injective a) :
    glCentralizer (diagonalUnits a) = (singletons r).leviSubgroup F := by
  classical
  ext g
  rw [glCentralizer_eq_centralizer, Subgroup.mem_centralizer_singleton_iff]
  constructor
  · intro hg
    have hg' : g * diagonalUnits a = diagonalUnits a * g := hg
    have hoff (i j : Fin r) (hij : i ≠ j) : g.val i j = 0 := by
      have h := congrArg (fun x : GeneralLinear r F => x.val i j) hg'
      change (g.val * (diagonalUnits a).val) i j = ((diagonalUnits a).val * g.val) i j at h
      rw [diagonalUnits_val, Matrix.mul_diagonal, Matrix.diagonal_mul] at h
      by_contra hn
      exact hij (ha (Units.ext (mul_left_cancel₀ hn (h.trans (mul_comm _ _))))).symm
    have hdiag : g.val = Matrix.diagonal (fun i => g.val i i) := by
      ext i j
      by_cases h : i = j
      · subst j
        simp
      · rw [Matrix.diagonal_apply_ne _ h, hoff i j h]
    have hunit (i : Fin r) : g.val i i ≠ 0 := by
      have h : (g.val * (g⁻¹).val) i i = (1 : Matrix (Fin r) (Fin r) F) i i := by
        simp only [← Units.val_mul, mul_inv_cancel, Units.val_one]
      rw [hdiag, Matrix.diagonal_mul, Matrix.one_apply_eq] at h
      exact left_ne_zero_of_mul_eq_one h
    let b (i : Fin r) : Fˣ := Units.mk0 (g.val i i) (hunit i)
    refine ⟨singletonLevi F b, ?_⟩
    rw [leviEmbedding_singletonLevi_eq_diagonalUnits]
    exact Units.ext ((diagonalUnits_val b).trans hdiag.symm)
  · rintro ⟨m, rfl⟩
    let b (i : Fin r) := determinant (m i)
    have hm : singletonLevi F b = m :=
      funext fun i => RankinSelberg.scalar_determinant_rankOne (m i)
    rw [← hm, leviEmbedding_singletonLevi_eq_diagonalUnits]
    exact (Commute.all b a).map diagonalUnits

variable [TopologicalSpace F] [IsTopologicalRing F] [T2Space F]

/-- The singleton Levi product identifies with the centralizer on the split regular locus. -/
def kpSplitLeviCentralizerEquiv (a : Fin r → Fˣ) (ha : Function.Injective a) :
    (singletons r).Levi F ≃ₜ* glCentralizer (diagonalUnits a) :=
  ((singletons r).leviEquivContinuous F).trans
    (subgroupCongrContinuous (kp_glCentralizer_diagonalUnits a ha).symm)

omit [T2Space F] in
@[simp]
theorem kpSplitLeviCentralizerEquiv_val (a : Fin r → Fˣ) (ha : Function.Injective a)
    (m : (singletons r).Levi F) :
    (kpSplitLeviCentralizerEquiv a ha m).val = (singletons r).leviEmbedding F m := rfl

omit [TopologicalSpace F] [IsTopologicalRing F] [T2Space F] in
/-- The ambient Weyl discriminant of a diagonal matrix is the relative discriminant
for the diagonal Levi. Each singleton block contributes a factor one. -/
theorem kp_weylDiscriminant_diagonal (a : Fin r → Fˣ) :
    weylDiscriminant (diagonalUnits a) =
      relativeParabolicDiscriminant (singletons r) F (singletonLevi F a) := by
  let B := singletons r
  let m := singletonLevi F a
  have hscalar (i : Fin r) : m i = diagonalUnits (fun _ : Fin 1 => a i) := by
    apply Units.ext
    rw [diagonalUnits_val]
    rfl
  have hreg (i : Fin B.length) : IsRegularSemisimple (m i) := by
    rw [hscalar, kp_isRegularSemisimple_diagonalUnits_iff]
    exact fun _ _ _ => Subsingleton.elim _ _
  have hdisc (i : Fin B.length) : weylDiscriminant (m i) = 1 := by
    rw [hscalar, weylDiscriminant_diagonalUnits]
    simp
  rw [← leviEmbedding_singletonLevi_eq_diagonalUnits, weylDiscriminant_leviEmbedding B m hreg]
  simp only [hdisc, Finset.prod_const_one, one_mul]
  rfl

omit [IsTopologicalRing F] [T2Space F] in
/-- The split Weyl factor is the square root of the normalized absolute value of the
relative discriminant for the diagonal Levi. -/
theorem kpWeylDiscriminantFactor_diagonal [ValuativeRel F] [IsNonarchimedeanLocalField F]
    (a : Fin r → Fˣ) :
    kpWeylDiscriminantFactor (diagonalUnits a) =
      (NNReal.sqrt (residueAbsoluteNNReal F
        (relativeParabolicDiscriminant (singletons r) F (singletonLevi F a))) : ℝ) := by
  rw [kpWeylDiscriminantFactor, kp_weylDiscriminant_diagonal, Real.coe_sqrt]
  rfl

omit [IsTopologicalRing F] [T2Space F] in
/-- The half modulus used in the spherical basis is the square root of the ordinary
singleton Levi modulus. -/
theorem kpDiagonalHalfModulus_eq_sqrt_leviModulus [ValuativeRel F] [IsNonarchimedeanLocalField F]
    (a : Fin r → Fˣ) :
    kpDiagonalHalfModulus F a =
      (NNReal.sqrt ((LocalFieldData.ofInstances F).leviModulus (singletons r)
        (singletonLevi F a) : ℝ≥0) : ℝ) := by
  let D := LocalFieldData.ofInstances F
  let S : ℝ≥0ˣ →* ℝ :=
    (NNReal.toRealHom.toMonoidHom.comp NNReal.sqrtHom.toMonoidHom).comp (Units.coeHom ℝ≥0)
  change kpDiagonalHalfModulus F a = S (D.leviModulus _ _)
  rw [kpDiagonalHalfModulus, LocalFieldData.leviModulus_apply]
  simp_rw [map_prod, ← Finset.prod_filter]
  refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => ?_
  simp only [singletonLevi_apply, singletons_size, LocalFieldData.determinantNorm_scalar, pow_one]
  rw [← map_div]
  change Real.sqrt _ = ((NNReal.sqrt (D.normalizedAbsUnits (a i / a j) : ℝ≥0)) : ℝ)
  rw [Real.coe_sqrt, LocalFieldData.normalizedAbsUnits_coe, Units.val_div_eq_div_val]
  exact congrArg Real.sqrt (TwistedLocalDescent.normalizedAbs_ofInstances _).symm

end Langlands.KazhdanPatterson
