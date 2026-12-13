import Langlands.Representation.Shahidi.AdjacentExchangeReflection
import Langlands.Representation.Shahidi.EqualRankPrincipalRows
import Langlands.Representation.Shahidi.EqualRankMatrixCutoffs
import Langlands.Representation.Whittaker.MirabolicFiniteLengthCharacters

/-! # Stabilization of the adjacent column integral on a conductor box -/

noncomputable section

set_option autoImplicit false

namespace Langlands.Shahidi

open GeneralLinear HarmonicAnalysis MeasureTheory RankinSelberg Whittaker
open RankinSelberg.UniformRankOneTwist

universe uF

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{uF} p) (m : ℕ)

local notation "T" => F.canonicalTopologicalData
private local instance fieldTopology : TopologicalSpace F.Carrier := (T).topology
private local instance fieldValuativeRel : ValuativeRel F.Carrier := (T).valuativeRel
private local instance fieldLocal : IsNonarchimedeanLocalField F.Carrier := (T).localField
private local instance fieldT2 : T2Space F.Carrier := (T).fieldT2
private local instance fieldSecondCountable : SecondCountableTopology F.Carrier :=
  (T).secondCountableTopology
private local instance fieldMeasurable : MeasurableSpace F.Carrier := borel _
private local instance fieldBorel : BorelSpace F.Carrier := ⟨rfl⟩
private local instance matrixBorel : BorelSpace (Matrix (Fin (m + 1)) (Fin 1) F.Carrier) :=
  inferInstanceAs (BorelSpace (Fin (m + 1) → Fin 1 → F.Carrier))

local notation "r" => (m + 1)
local notation "G" => GeneralLinear (m + 1) F.Carrier
local notation "XMat" => Matrix (Fin (m + 1)) (Fin 1) F.Carrier
local notation "K" => Conductor.principalLevelOpenSubgroup F.Carrier m

variable (ψ : UnitaryAdditiveCharacter F.Carrier)

/-- The box dual to the level `j` row lattice. -/
def adjacentColumnBox (j : ℕ) : OpenAddSubgroup XMat :=
  jacquetMatrixLattice F r 1 ((T).additiveConductor ψ + j)

local notation "P₀" => adjacentColumnBox F m ψ

/-- Outside the box a fixed last-entry translation is realized by a
principal matrix, which may depend on the column. -/
theorem exists_adjacentColumn_shift {j : ℕ} (hj : 0 < j) :
    ∃ Y ∈ P₀ j, ψ.complex (-(Y (Fin.last m) 0)) ≠ 1 ∧
      ∀ X : XMat, X ∉ P₀ j → ∃ k : K j, k.val.val * X = X + Y := by
  obtain ⟨z, hz, hψz⟩ := (T).exists_nontrivial_at_conductor_succ ψ
  let Y : XMat := Matrix.of fun a _ => if a = Fin.last m then -z else 0
  refine ⟨Y, (mem_jacquetMatrixLattice F).mpr ?_, ?_, ?_⟩
  · intro a b
    simp only [Y, Matrix.of_apply]
    split
    · exact (T).additiveLattice_mono (by omega) (((T).additiveLattice _).neg_mem hz)
    · exact ((T).additiveLattice _).zero_mem
  · simp only [Y, Matrix.of_apply, ite_true, neg_neg]
    intro h
    apply hψz
    exact Subtype.ext h
  intro X hx
  rw [adjacentColumnBox, mem_jacquetMatrixLattice] at hx
  push Not at hx
  obtain ⟨i, b, hi⟩ := hx
  have hb : b = 0 := Subsingleton.elim _ _
  subst b
  have hne : X i 0 ≠ 0 := fun h => hi (h ▸ ((T).additiveLattice _).zero_mem)
  let A : Matrix (Fin r) (Fin r) F.Carrier := Matrix.of fun a l =>
    if l = i then Y a 0 / X i 0 else 0
  have hA (a l : Fin r) : A a l ∈ (T).additiveLattice (-(j : ℤ)) := by
    have hY : Y a 0 ∈ (T).additiveLattice ((T).additiveConductor ψ + 1) := by
      simp only [Y, Matrix.of_apply]
      split
      · exact ((T).additiveLattice _).neg_mem hz
      · exact ((T).additiveLattice _).zero_mem
    simp only [A, Matrix.of_apply]
    split
    · simpa only [sub_add_cancel_left] using MirabolicFiniteLength.div_mem_additiveLattice T hY hi
    · exact ((T).additiveLattice _).zero_mem
  obtain ⟨k, hk, hval⟩ := UnequalRankMirabolicUnitTest.exists_mem_principalLevelSubgroup hj (1 + A)
    (fun a l => by rw [RankOneBox.levelSet_eq_additiveLattice F j, Matrix.add_apply, add_sub_cancel_left]; exact hA a l)
  refine ⟨⟨k, hk⟩, ?_⟩
  change k.val * X = _
  rw [hval, Matrix.add_mul, Matrix.one_mul]
  congr 1
  ext a b
  have hb : b = 0 := Subsingleton.elim _ _
  subst b
  simp [Matrix.mul_apply, A, ite_mul, div_mul_cancel₀ _ hne]

set_option maxHeartbeats 1400000 in
/-- The outer character annihilates the region between the box and any
larger additive subgroup for a level-invariant column function. -/
theorem adjacentColumnIntegral_stable {j : ℕ} (hj : 0 < j)
    (μ : Measure XMat) [μ.IsAddRightInvariant] (P : OpenAddSubgroup XMat) (hP : P₀ j ≤ P)
    (H : XMat → ℂ) (hH : ∀ (k : K j) (X : XMat), H (k.val.val * X) = H X)
    (hi : IntegrableOn (fun X => ψ.complex (-(X (Fin.last m) 0)) * H X) (P : Set XMat) μ) :
    (∫ X in (P : Set XMat), ψ.complex (-(X (Fin.last m) 0)) * H X ∂μ) =
      ∫ X in (P₀ j : Set XMat), ψ.complex (-(X (Fin.last m) 0)) * H X ∂μ := by
  obtain ⟨Y, hY, hχ, hshift⟩ := exists_adjacentColumn_shift F m ψ hj
  let S := (P : Set XMat) \ (P₀ j : Set XMat)
  let f (X : XMat) := ψ.complex (-(X (Fin.last m) 0)) * H X
  let c := ψ.complex (-(Y (Fin.last m) 0))
  have he (X : XMat) : S.indicator f (X + Y) = c * S.indicator f X := by
    have hxy : X + Y ∈ S ↔ X ∈ S := by
      change X + Y ∈ P ∧ X + Y ∉ P₀ j ↔ X ∈ P ∧ X ∉ P₀ j
      exact and_congr (P.add_mem_cancel_right (hP hY)) (not_congr ((P₀ j).add_mem_cancel_right hY))
    by_cases h : X ∈ S
    · rw [Set.indicator_of_mem (hxy.mpr h), Set.indicator_of_mem h]
      obtain ⟨k, hk⟩ := hshift X h.2
      have hh : H (X + Y) = H X := hk ▸ hH k X
      simp only [f, c, Matrix.add_apply, neg_add_rev, AddChar.map_add_eq_mul, hh, mul_assoc]
    · rw [Set.indicator_of_notMem (mt hxy.mp h), Set.indicator_of_notMem h, mul_zero]
  have hz : (∫ X, S.indicator f X ∂μ) = 0 := by
    have h := integral_add_right_eq_self (μ := μ) (S.indicator f) Y
    simp_rw [he] at h
    rw [integral_const_mul] at h
    by_contra hn
    exact hχ (mul_right_cancel₀ hn (h.trans (one_mul _).symm))
  rw [integral_indicator (P.isOpen.measurableSet.diff (P₀ j).isOpen.measurableSet),
    setIntegral_sdiff (P₀ j).isOpen.measurableSet hi hP] at hz
  exact sub_eq_zero.mp hz

end Langlands.Shahidi
