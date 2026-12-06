import Langlands.Shimura.Unitary.HarrisCompactArithmeticComponents
import Mathlib.GroupTheory.QuotientGroup.Basic

/-! # The rational action on the normalized adelic level set -/

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

namespace Langlands.Shimura.CentralSimpleUnitaryData

open NumberField _root_.Algebra AlgebraInvolution Langlands.Global KottwitzReal MulAction

variable {E F A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F] [Ring A] [Algebra F A] [Algebra E A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A] [IsScalarTower E F A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

local notation "σ" => D.rationalInvolution
local notation "Gℚ" => (σ).similitudes
local notation "G₁" => normOne σ
local notation "Gf" => (σ).FiniteAdelicPoints
local notation "ν₁" => (AlgebraInvolution.Points.multiplier σ ℝ).comp (G₁).subtype

/-- The product of the normalized real sign quotient and the finite right level classes. -/
def NormalizedLevelSet (U : CompactOpenLevel Gf) : Type :=
  (G₁ ⧸ D.normalizedUnitaryOpen.toSubgroup) × (Gf ⧸ U.subgroup)

/-- The rational group acts on each coordinate through its normalized diagonal. -/
instance normalizedLevelSetMulAction (U : CompactOpenLevel Gf) :
    MulAction Gℚ (D.NormalizedLevelSet U) where
  smul γ s := ((D.normalizedRationalDiagonal γ).1 • s.1, (D.normalizedRationalDiagonal γ).2 • s.2)
  one_smul s := by
    change ((D.normalizedRationalDiagonal 1).1 • s.1,
      (D.normalizedRationalDiagonal 1).2 • s.2) = s
    rw [_root_.map_one]
    exact Prod.ext (one_smul _ _) (one_smul _ _)
  mul_smul γ δ s := by
    change ((D.normalizedRationalDiagonal (γ * δ)).1 • s.1,
      (D.normalizedRationalDiagonal (γ * δ)).2 • s.2) =
      ((D.normalizedRationalDiagonal γ).1 • ((D.normalizedRationalDiagonal δ).1 • s.1),
        (D.normalizedRationalDiagonal γ).2 • ((D.normalizedRationalDiagonal δ).2 • s.2))
    rw [_root_.map_mul]
    exact Prod.ext (mul_smul _ _ _) (mul_smul _ _ _)

/-- The pair of right classes represented by a normalized adelic point. -/
def normalizedLevelPoint (U : CompactOpenLevel Gf) (x : G₁ × Gf) :
    D.NormalizedLevelSet U := (x.1, x.2)

omit [IsScalarTower ℚ F A] [IsScalarTower E F A] in
/-- The normalized rational action on the level classes represented by a point. -/
theorem smul_normalizedLevelPoint (U : CompactOpenLevel Gf) (γ : Gℚ) (x : G₁ × Gf) :
    γ • D.normalizedLevelPoint U x =
      D.normalizedLevelPoint U (D.normalizedRationalDiagonal γ * x) := rfl

omit [IsScalarTower ℚ F A] [IsScalarTower E F A] in
/-- Level points agree precisely when the representatives differ by a right level element. -/
theorem normalizedLevelPoint_eq (U : CompactOpenLevel Gf) (x y : G₁ × Gf) :
    D.normalizedLevelPoint U x = D.normalizedLevelPoint U y ↔
      x⁻¹ * y ∈ D.normalizedLevelOpen U := by
  change ((x.1 : G₁ ⧸ D.normalizedUnitaryOpen.toSubgroup), (x.2 : Gf ⧸ U.subgroup)) =
    ((y.1 : G₁ ⧸ D.normalizedUnitaryOpen.toSubgroup), (y.2 : Gf ⧸ U.subgroup)) ↔
    x.1⁻¹ * y.1 ∈ D.normalizedUnitaryOpen.toSubgroup ∧ x.2⁻¹ * y.2 ∈ U.subgroup
  rw [Prod.ext_iff, QuotientGroup.eq, QuotientGroup.eq]

omit [IsScalarTower ℚ F A] [IsScalarTower E F A] in
/-- The chosen double coset representatives meet every rational orbit of the level set. -/
theorem normalizedLevelPoint_cover (U : CompactOpenLevel Gf) (s : D.NormalizedLevelSet U) :
    ∃ (i : D.NormalizedChartIndex U) (γ : Gℚ), γ • D.normalizedLevelPoint U i.out = s := by
  let e := QuotientGroup.prodEquiv D.normalizedUnitaryOpen.toSubgroup U.subgroup
  obtain ⟨x, hx⟩ := QuotientGroup.mk_surjective (e.symm s)
  have hxs : D.normalizedLevelPoint U x = s := (congrArg e hx).trans (e.apply_symm_apply s)
  let i := DoubleCoset.mk D.normalizedRationalDiagonal.range (D.normalizedLevelOpen U).toSubgroup x
  have hi : DoubleCoset.mk D.normalizedRationalDiagonal.range
      (D.normalizedLevelOpen U).toSubgroup i.out = i := DoubleCoset.out_eq' i
  obtain ⟨_, ⟨γ, rfl⟩, k, hk, h⟩ := DoubleCoset.eq.mp hi
  refine ⟨i, γ, ?_⟩
  rw [D.smul_normalizedLevelPoint, ← hxs, D.normalizedLevelPoint_eq, h, inv_mul_cancel_left]
  exact hk

omit [IsScalarTower ℚ F A] [IsScalarTower E F A] in
/-- Two chosen representatives in the same rational orbit index the same double coset. -/
theorem normalizedLevelPoint_separate (U : CompactOpenLevel Gf)
    (i j : D.NormalizedChartIndex U) (γ : Gℚ)
    (h : γ • D.normalizedLevelPoint U i.out = D.normalizedLevelPoint U j.out) : i = j := by
  rw [D.smul_normalizedLevelPoint, D.normalizedLevelPoint_eq] at h
  rw [← DoubleCoset.out_eq' i, ← DoubleCoset.out_eq' j, DoubleCoset.eq]
  exact ⟨_, ⟨γ, rfl⟩, _, h, (mul_inv_cancel_left _ _).symm⟩

omit [IsScalarTower ℚ F A] [IsScalarTower E F A] in
include C in
/-- The stabilizer of a normalized level point is cut out by the finite level and
the rational multiplier-one equation. -/
theorem stabilizer_normalizedLevelPoint (U : CompactOpenLevel Gf) (x : G₁ × Gf) :
    stabilizer Gℚ (D.normalizedLevelPoint U x) = D.rationalChartSubgroup U x.2 := by
  ext γ
  rw [mem_stabilizer_iff, D.smul_normalizedLevelPoint, eq_comm, D.normalizedLevelPoint_eq]
  change (ν₁ (x.1⁻¹ * ((D.normalizedRationalDiagonal γ).1 * x.1)) = 1 ∧
      x.2⁻¹ * ((σ).finiteAdelicDiagonal γ * x.2) ∈ U.subgroup) ↔
    γ ∈ (σ).arithmeticSubgroup U.subgroup x.2 ∧ (σ).multiplier γ = 1
  rw [AlgebraInvolution.mem_arithmeticSubgroup_iff, mul_assoc]
  rw [_root_.map_mul, map_inv, _root_.map_mul,
    mul_comm (ν₁ (D.normalizedRationalDiagonal γ).1), inv_mul_cancel_left]
  constructor
  · rintro ⟨hν, hU⟩
    refine ⟨hU, ?_⟩
    have hγ : γ ∈ (σ).arithmeticSubgroup U.subgroup x.2 :=
      AlgebraInvolution.mem_arithmeticSubgroup_iff.mpr (by simpa only [mul_assoc] using hU)
    change AlgebraInvolution.Points.multiplier σ ℝ (D.normalizedRationalDiagonal γ).1.val = 1 at hν
    rw [D.normalizedRationalDiagonal_real_of_mem C U x.2 γ hγ, diagonalPoints_multiplier] at hν
    exact (Units.map_injective (algebraMap ℚ ℝ).injective) (hν.trans (_root_.map_one _).symm)
  · rintro ⟨hU, hν⟩
    refine ⟨?_, hU⟩
    have hγ : γ ∈ (σ).arithmeticSubgroup U.subgroup x.2 :=
      AlgebraInvolution.mem_arithmeticSubgroup_iff.mpr (by simpa only [mul_assoc] using hU)
    change AlgebraInvolution.Points.multiplier σ ℝ (D.normalizedRationalDiagonal γ).1.val = 1
    rw [D.normalizedRationalDiagonal_real_of_mem C U x.2 γ hγ,
      diagonalPoints_multiplier, hν, _root_.map_one]

end Langlands.Shimura.CentralSimpleUnitaryData
