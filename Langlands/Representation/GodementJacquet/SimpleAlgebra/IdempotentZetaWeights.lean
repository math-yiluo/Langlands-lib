import Langlands.Representation.GodementJacquet.SimpleAlgebra.IdempotentParabolicZetaModulus
import Langlands.HarmonicAnalysis.UnitConjugation.SliceDiscriminantFactor
import Langlands.Group.GL.LeviCentralQuotientMeasure

/-! # The common spectral weight in the two idempotent zeta charts -/

noncomputable section

namespace Langlands.GodementJacquet.SimpleAlgebra

open MeasureTheory MeasureTheory.Measure Set _root_.Topology
open Langlands.HarmonicAnalysis Langlands.LocalField Langlands.CentralSimple
open Langlands.HarmonicAnalysis.UnitConjugation
open Langlands.HarmonicAnalysis.UnitConjugation.IdempotentCentralizer
open Langlands.Automorphic.DivisionHeckeClass
open scoped NNReal

universe u

variable (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
variable {B : Type u} [Ring B] [Algebra F B] [FiniteDimensional F B]
variable [TopologicalSpace B] [IsModuleTopology F B] [Algebra.IsCentral F B] [IsSimpleRing B]

/-- The absolute reduced norm on units is continuous for the module topology. -/
theorem continuous_reducedNormAbs : Continuous (reducedNormAbs (F := F) (B := B) : Bˣ → ℝ) := by
  let : IsTopologicalRing B := IsModuleTopology.isTopologicalRing F B
  let b := Module.finBasis F B
  let M (g : Bˣ) := LinearMap.toMatrix b b (LinearMap.mulLeft F (g : B))
  have hM : Continuous M := by
    apply continuous_matrix
    intro i j
    simp only [M, LinearMap.toMatrix_apply, LinearMap.mulLeft_apply]
    change Continuous fun g : Bˣ => b.coord i ((g : B) * b j)
    exact (continuous_of_linearMap' (b.coord i)).comp (Units.continuous_val.mul continuous_const)
  let t (g : Bˣ) := residueNormalizedAbsoluteValue F (M g).det
  have ht : Continuous t := (Plancherel.continuous_residueNormalizedAbsoluteValue F).comp hM.matrix_det
  let n := reducedDegree F B
  have hn := (reducedDegree_pos F B).ne'
  have hp (g : Bˣ) : t g = reducedNormAbs (F := F) g ^ n := by
    dsimp only [t, M]
    rw [LinearMap.det_toMatrix, det_mulLeft_eq_reducedNormOf_pow, map_pow]
    rfl
  have H := ht.rpow_const (p := ((n : ℝ)⁻¹)) (fun _ => Or.inr (by positivity))
  apply H.congr
  intro g
  rw [hp, Real.pow_rpow_inv_natCast (reducedNormAbs_pos (F := F) g).le hn]

/-- The norm factor of a multiplicative zeta integrand is continuous on units. -/
theorem continuous_reducedNormAbs_cpow (s : ℂ) :
    Continuous (fun g : Bˣ => (reducedNormAbs (F := F) g : ℂ) ^ s) := by
  refine (Complex.continuous_ofReal.comp (continuous_reducedNormAbs F)).cpow continuous_const ?_
  intro g
  exact Or.inl (reducedNormAbs_pos (F := F) g)

omit [Algebra.IsCentral F B] in
/-- A Haar measure on the units of a characteristic-zero local simple algebra is invariant
under inversion. -/
theorem isInvInvariant_simpleUnits [CharZero F] [MeasurableSpace Bˣ] [BorelSpace Bˣ]
    (μ : Measure Bˣ) [μ.IsHaarMeasure] : μ.IsInvInvariant := by
  let : IsTopologicalRing B := IsModuleTopology.isTopologicalRing F B
  let : IsTopologicalGroup Bˣ := isTopologicalGroup_units F (B := B)
  let : T2Space B := t2Space_of_finiteDimensional F B
  let : SecondCountableTopology B := secondCountableTopology_of_finiteDimensional F B
  let h := BaseChange.finiteAlgebra_isOpenEmbedding_unitsVal (F := F) (A := B)
  let : T2Space Bˣ := h.isEmbedding.t2Space
  let : SecondCountableTopology Bˣ := h.isEmbedding.secondCountableTopology
  let : LocallyCompactSpace Bˣ := locallyCompactSpace_units F (B := B)
  let : IsSemisimpleRing B := IsSimpleRing.isSemisimpleRing_iff_isArtinianRing.mpr
    (IsArtinianRing.of_finite F B)
  let : μ.IsMulRightInvariant := unitGroupUnimodularity F B μ
  exact Langlands.isInvInvariant_of_isMulRightInvariant μ

section Shift

private theorem sqrt_pow_cpow {t : ℝ} (ht : 0 < t) (n : ℕ) :
    (Real.sqrt (t ^ n) : ℂ) = (t : ℂ) ^ ((n : ℂ) / 2) := by
  rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow (pow_nonneg ht.le _), Complex.ofReal_pow]
  have hlt : -Real.pi < n * (t : ℂ).arg := by
    rw [Complex.arg_ofReal_of_nonneg ht.le, mul_zero]
    exact neg_lt_zero.mpr Real.pi_pos
  have hle : n * (t : ℂ).arg ≤ Real.pi := by
    rw [Complex.arg_ofReal_of_nonneg ht.le, mul_zero]
    exact Real.pi_pos.le
  rw [← Complex.cpow_nat_mul' hlt hle]
  congr 1
  push_cast
  ring

private theorem zetaShift_split {a d : ℝ} (ha : 0 < a) (hd : 0 < d) (r t : ℕ) (s : ℂ) :
    (((Real.sqrt (a ^ t) * Real.sqrt (d ^ r))⁻¹ : ℝ) : ℂ) *
      ((a : ℂ) * (d : ℂ)) ^ (s + simpleZetaShift (r + t)) =
        (a : ℂ) ^ (s + simpleZetaShift r) * (d : ℂ) ^ (s + simpleZetaShift t) := by
  have h₁ : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  have h₂ : (d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd.ne'
  rw [Complex.ofReal_inv, Complex.ofReal_mul, sqrt_pow_cpow ha, sqrt_pow_cpow hd,
    Complex.mul_cpow_ofReal_nonneg ha.le hd.le, mul_inv, mul_mul_mul_comm,
    ← Complex.cpow_neg, ← Complex.cpow_neg, ← Complex.cpow_add _ _ h₁, ← Complex.cpow_add _ _ h₂]
  unfold simpleZetaShift
  push_cast
  congr 2 <;> ring

private theorem sqrt_left_right {l r : ℝ} (hl : 0 < l) (hr : 0 < r) :
    l⁻¹ * Real.sqrt (l / r) = (Real.sqrt l * Real.sqrt r)⁻¹ ∧
    r⁻¹ * Real.sqrt (r / l) = (Real.sqrt l * Real.sqrt r)⁻¹ := by
  have hl' : 0 < Real.sqrt l := Real.sqrt_pos.2 hl
  have hr' : 0 < Real.sqrt r := Real.sqrt_pos.2 hr
  constructor
  · rw [Real.sqrt_div hl.le]
    nth_rw 1 [← Real.mul_self_sqrt hl.le]
    field_simp [hl'.ne', hr'.ne']
  · rw [Real.sqrt_div hr.le]
    nth_rw 1 [← Real.mul_self_sqrt hr.le]
    field_simp [hl'.ne', hr'.ne']

variable {e : B} (he : IsIdempotentElem e)
variable [Algebra.IsCentral F he.Corner] [IsSimpleRing he.Corner]
variable [Algebra.IsCentral F he.one_sub.Corner] [IsSimpleRing he.one_sub.Corner]

local notation "Levi" => Subalgebra.centralizer F (Set.singleton e)
local notation "Upper" => offDiagonalCorner F e

/-- The two Jacobians and half-moduli give the same shifted product of powers of the
corner norms. The first equality is for `z ↦ m z` and the second for `z ↦ z m`. -/
theorem idempotentZetaWeights (m : Leviˣ) (z : Upper) (s : ℂ)
    (hn : reducedDegree F B = reducedDegree F he.Corner + reducedDegree F he.one_sub.Corner) :
    let x := (diagonalCornerUnitsEquiv F he).symm m
    let a := reducedNormAbs (F := F) x.1
    let d := reducedNormAbs (F := F) x.2
    let W := ((a * d : ℝ) : ℂ) ^ (s + simpleZetaShift (reducedDegree F B))
    let V := (a : ℂ) ^ (s + simpleZetaShift (reducedDegree F he.Corner)) *
      (d : ℂ) ^ (s + simpleZetaShift (reducedDegree F he.one_sub.Corner))
    letI : IsTopologicalRing B := IsModuleTopology.isTopologicalRing F B
    (((upperCornerJacobian F m 1)⁻¹ : ℝ≥0) : ℝ) • (parabolicHalfModulus F he
      (zetaParabolicPoint F he m z) * W) = V ∧
    (((upperCornerJacobian F 1 m)⁻¹ : ℝ≥0) : ℝ) • (parabolicHalfModulus F he
      (zetaParabolicPoint F he m⁻¹ (-z)) * W) = V := by
  let : IsTopologicalRing B := IsModuleTopology.isTopologicalRing F B
  let x := (diagonalCornerUnitsEquiv F he).symm m
  let a := reducedNormAbs (F := F) x.1
  let d := reducedNormAbs (F := F) x.2
  let r := reducedDegree F he.Corner
  let t := reducedDegree F he.one_sub.Corner
  let l := a ^ t
  let j := d ^ r
  let W := ((a * d : ℝ) : ℂ) ^ (s + simpleZetaShift (reducedDegree F B))
  let V := (a : ℂ) ^ (s + simpleZetaShift r) * (d : ℂ) ^ (s + simpleZetaShift t)
  have ha : 0 < a := reducedNormAbs_pos _
  have hd : 0 < d := reducedNormAbs_pos _
  have hL : (upperCornerJacobian F m 1 : ℝ) = l := by
    rw [upperCornerJacobian_eq F he, map_one]
    simp [l, a, t, x]
  have hR : (upperCornerJacobian F 1 m : ℝ) = j := by
    rw [upperCornerJacobian_eq F he, map_one]
    simp [j, d, r, x]
  have hLR : (upperCornerJacobian F m m⁻¹ : ℝ) = l / j := by
    rw [upperCornerJacobian_eq F he, map_inv, Prod.snd_inv, map_inv, inv_pow, div_eq_mul_inv]
  have hRL : (upperCornerJacobian F m⁻¹ m : ℝ) = j / l := by
    rw [upperCornerJacobian_eq F he, map_inv, Prod.fst_inv, map_inv, inv_pow, div_eq_mul_inv]
    exact mul_comm _ _
  have hf := (sqrt_left_right (pow_pos ha t) (pow_pos hd r)).1
  have hb := (sqrt_left_right (pow_pos ha t) (pow_pos hd r)).2
  have hp : (((Real.sqrt l * Real.sqrt j)⁻¹ : ℝ) : ℂ) * W = V := by
    dsimp only [W]
    rw [hn, Complex.ofReal_mul]
    exact zetaShift_split ha hd r t s
  change (((upperCornerJacobian F m 1)⁻¹ : ℝ≥0) : ℝ) • (parabolicHalfModulus F he
    (zetaParabolicPoint F he m z) * W) = V ∧
    (((upperCornerJacobian F 1 m)⁻¹ : ℝ≥0) : ℝ) • (parabolicHalfModulus F he
    (zetaParabolicPoint F he m⁻¹ (-z)) * W) = V
  constructor
  · rw [parabolicHalfModulus_zetaParabolicPoint, Complex.real_smul, NNReal.coe_inv,
      Real.coe_sqrt, hL, hLR, ← mul_assoc, ← Complex.ofReal_mul, hf]
    exact hp
  · rw [parabolicHalfModulus_zetaParabolicPoint, inv_inv, Complex.real_smul, NNReal.coe_inv,
      Real.coe_sqrt, hR, hRL, ← mul_assoc, ← Complex.ofReal_mul, hb]
    exact hp

end Shift

end Langlands.GodementJacquet.SimpleAlgebra
