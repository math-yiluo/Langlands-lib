import Langlands.Global.ArchimedeanPlaceRootFactors
import Langlands.Covering.KazhdanPatterson.KPExceptionalRootCharacterPowers
import Langlands.Covering.KazhdanPatterson.KPRealRankOneAngleLift
import Langlands.Global.ArchimedeanPlaceModel

/-! # The root power character on a lifted one-parameter coroot -/

noncomputable section

set_option autoImplicit false

namespace Langlands.Global.ArchimedeanPlaceModel

open NumberField Langlands.GeneralLinear Langlands.Archimedean
open scoped Classical

universe u

variable {K : Type u} [Field K] [NumberField K] {L : Type} [RCLike L] {r : ℕ}
  (P : ArchimedeanPlaceModel K L)

/-- Insertion at an infinite place preserves the diagonal tuple in the idele coordinates. -/
theorem inclusion_diagonalUnits (d : Fin r → Lˣ) :
    P.inclusion r (Iwasawa.diagonalUnits d) =
      GroupScheme.GeneralLinear.diagonalMatrixUnits (Adeles K)
        (fun i => P.unitIdele.toMonoidHom (d i)) :=
  (congrArg (P.inclusion r) (show Iwasawa.diagonalUnits d =
    GroupScheme.GeneralLinear.diagonalMatrixUnits L d from Units.ext rfl)).trans
    (P.inclusion_diagonalMatrixUnits d)

end Langlands.Global.ArchimedeanPlaceModel

namespace Langlands.KazhdanPatterson

open Langlands.Global Langlands.GeneralLinear Langlands.Archimedean KTheory
open Langlands.NormalizedIntertwining.Archimedean
open scoped Classical commutatorElement

attribute [local instance] trivialCoefficientAction

universe u w

variable {K : Type u} [Field K] [NumberField K] {r : ℕ}

/-- The adelic projection of the positive coroot inserted at a real place. -/
theorem inclusion_realAnglePositiveCoroot (P : ArchimedeanPlaceModel K ℝ)
    {i j : Fin r} (hij : i ≠ j) (t : ℝ) :
    P.inclusion r (realAnglePositiveCoroot i j t) =
      kpCorootMatrix i j (P.unitIdele.toMonoidHom (Units.mk0 (Real.exp t) (Real.exp_pos t).ne')) := by
  rw [realAnglePositiveCoroot, P.inclusion_diagonalUnits, kpCorootMatrix, MonoidHom.comp_apply]
  congr 1
  rw [← kpCorootTuple_map]
  funext k
  congr 1
  have hinv : Units.mk0 (Real.exp (-t)) (Real.exp_pos (-t)).ne' =
      (Units.mk0 (Real.exp t) (Real.exp_pos t).ne')⁻¹ := Units.ext (Real.exp_neg t)
  change adjacentDiagonal ℝ i j (Units.mk0 (Real.exp t) (Real.exp_pos t).ne')
    (Units.mk0 (Real.exp (-t)) (Real.exp_pos (-t)).ne') k =
      kpCorootTuple i j (Units.mk0 (Real.exp t) (Real.exp_pos t).ne') k
  rw [hinv]
  by_cases hi : k = i
  · subst k
    simp [adjacentDiagonal, kpCorootTuple_apply, Pi.mulSingle_eq_of_ne hij]
  by_cases hj : k = j
  · subst k
    simp [adjacentDiagonal, kpCorootTuple_apply, hi]
  · simp [adjacentDiagonal, kpCorootTuple_apply, Pi.mulSingle_eq_of_ne, hi, hj]

variable {n : ℕ} [NeZero n]
  {A : Type w} [CommGroup A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A)

local notation "E" => D.cocycle.Extension
local notation "p" => kpNumberFieldAdelicProjection D

private theorem oneParameter_nat_mul {G : Type*} [Group G] {a : ℝ → G}
    (h₀ : a 0 = 1) (hadd : ∀ s t, a (s + t) = a s * a t) (m : ℕ) (t : ℝ) :
    a (m * t) = a t ^ m := by
  induction m with
  | zero => simpa using h₀
  | succ m ih => rw [Nat.cast_succ, add_mul, one_mul, hadd, ih, pow_succ]

/-- In a lifted one-parameter coroot, evaluating the root power element at parameter `t`
gives the lift at parameter `n * t`. Divisibility of the one-parameter subgroup makes its
commutator with the coordinate sign trivial. -/
theorem kpRootPowerElement_oneParameterCoroot (c : ℤ) (hA : ∀ z : A, z ^ n = 1)
    (i j : Fin r) {x : ℝ → Ideles K} {a : ℝ → E}
    (h₀ : a 0 = 1) (hadd : ∀ s t, a (s + t) = a s * a t)
    (hproj : ∀ t, p (a t) = kpCorootMatrix i j (x t)) (t : ℝ) :
    (kpRootPowerElement D c hA i j (x t) : E) = a ((n : ℝ) * t) := by
  obtain ⟨b, hb⟩ := kpNumberFieldAdelicProjection_surjective D (kpSignMatrix K i)
  have hcomm (s : ℝ) : p ⁅a s, b⁆ = 1 := by
    rw [map_commutatorElement, hproj, hb]
    exact diagonalMatrixUnits_commutatorElement _ _ _
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  have hdiv : a t = a (t / n) ^ n := by
    rw [← oneParameter_nat_mul h₀ hadd, mul_div_cancel₀ _ hn]
  have hsign : ⁅a t, b⁆ = 1 := by
    rw [hdiv, commutatorElement_pow_left_of_mem_center
      (kpNumberFieldAdelicProjection_ker_le_center D (MonoidHom.mem_ker.mpr (hcomm _)))]
    exact kpNumberFieldAdelicProjection_ker_pow D hA _ (hcomm _)
  change kpRootPowerLift D (kpSignMatrix K i) (kpCorootMatrix i j (x t)) = a ((n : ℝ) * t)
  rw [← hb, ← hproj t, kpRootPowerLift_eq D hA, hsign, one_pow, mul_one,
    oneParameter_nat_mul h₀ hadd]

/-- On the positive real coroot, the root power element at `exp t` is the lift at parameter
`n * t`. The real unit is inserted into the ideles only at the given place. -/
def KPRealPositiveCorootPowerStatement : Prop :=
  ∀ (c : ℤ) (hA : ∀ z : A, z ^ n = 1) (P : ArchimedeanPlaceModel K ℝ)
    {i j : Fin r}, i ≠ j → ∀ (a : ℝ → E), a 0 = 1 →
      (∀ s t, a (s + t) = a s * a t) →
      (∀ t, p (a t) = P.inclusion r (realAnglePositiveCoroot i j t)) →
      ∀ t : ℝ,
        (kpRootPowerElement D c hA i j
          (P.unitIdele.toMonoidHom (Units.mk0 (Real.exp t) (Real.exp_pos t).ne')) : E) =
          a ((n : ℝ) * t)

theorem kpRealPositiveCorootPower : KPRealPositiveCorootPowerStatement D := by
  intro c hA P i j hij a h₀ hadd hproj t
  exact kpRootPowerElement_oneParameterCoroot D c hA i j h₀ hadd
    (fun s => (hproj s).trans (inclusion_realAnglePositiveCoroot P hij s)) t

end Langlands.KazhdanPatterson
