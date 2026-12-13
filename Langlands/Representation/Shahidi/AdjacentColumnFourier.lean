import Langlands.Representation.Shahidi.AdjacentColumnStability
import Langlands.Representation.Shahidi.EqualRankPrincipalFourier
import Langlands.Representation.Shahidi.EqualRankNormalizedLastRow

/-! # Fourier evaluation of the adjacent column box -/

noncomputable section

set_option autoImplicit false

namespace Langlands.Shahidi

open GeneralLinear HarmonicAnalysis MeasureTheory QuotientIntegration RankinSelberg Whittaker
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
local notation "Row" => Fin (m + 1) → F.Carrier

/-- The negative reversed row corresponding to a single column. -/
def adjacentColumnRow : XMat ≃ᵐ Row where
  toFun X i := -(X i.rev 0)
  invFun x := Matrix.of fun i _ => -(x i.rev)
  left_inv X := by
    ext i j
    have hj : j = 0 := Subsingleton.elim _ _
    simp [hj]
  right_inv x := by ext i; simp
  measurable_toFun := by
    change Measurable (fun (X : Fin r → Fin 1 → F.Carrier) (i : Fin r) => -(X i.rev 0))
    apply Measurable.of_eval
    intro i
    fun_prop
  measurable_invFun := by
    change Measurable (fun (x : Row) (i : Fin r) (_ : Fin 1) => -(x i.rev))
    exact Measurable.of_eval fun i => Measurable.of_eval fun _ =>
      (measurable_pi_apply i.rev).neg

local notation "e" => adjacentColumnRow F m
variable (μ : AdditiveHaarMeasure F.Carrier)

theorem adjacentColumnRow_preserving :
    MeasurePreserving e (rectangularMeasure μ r 1) (rowMeasure μ r) := by
  have hr := measurePreserving_pi (fun _ : Fin r => rowMeasure μ 1)
    (fun _ : Fin r => μ.measure)
    (fun _ => measurePreserving_piUnique (fun _ : Fin 1 => μ.measure))
  have he := measurePreserving_piCongrLeft (fun _ : Fin r => μ.measure) Fin.revPerm
  have hrev : (MeasurableEquiv.piCongrLeft (fun _ : Fin r => F.Carrier) Fin.revPerm) =
      (fun x : Row => fun i : Fin r => x i.rev) := by
    funext x i
    simpa only [Fin.revPerm_apply, Fin.rev_rev] using
      MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ => F.Carrier) Fin.revPerm x i.rev
  rw [hrev] at he
  have hn := measurePreserving_pi (fun _ : Fin r => μ.measure) (fun _ : Fin r => μ.measure)
    (fun _ => Measure.measurePreserving_neg μ.measure)
  exact hn.comp (he.comp hr)

variable (ψ : UnitaryAdditiveCharacter F.Carrier)
local notation "P" => adjacentColumnBox F m ψ

theorem equalRankRowPhaseCutoff_adjacentColumnRow (j : ℕ) (X : XMat) :
    equalRankRowPhaseCutoff F m ψ j (e X) =
      (P j : Set XMat).indicator (fun Y => ψ.complex (-(Y (Fin.last m) 0))) X := by
  let S : Set Row := Set.univ.pi fun _ =>
    ((T).additiveLattice ((T).additiveConductor ψ + j) : Set F.Carrier)
  have h : e X ∈ S ↔ X ∈ P j := by
    change (∀ i : Fin r, i ∈ Set.univ → -(X i.rev 0) ∈ (T).additiveLattice ((T).additiveConductor ψ + j)) ↔
      X ∈ jacquetMatrixLattice F r 1 _
    rw [mem_jacquetMatrixLattice]
    simp only [Set.mem_univ, forall_const, neg_mem_iff]
    constructor
    · intro ha i a
      have ha0 : a = 0 := Subsingleton.elim _ _
      simpa only [Fin.rev_rev, ha0] using ha i.rev
    · exact fun ha i => ha i.rev 0
  change S.indicator (fun x => ψ.complex (x 0)) (e X) = _
  by_cases hx : X ∈ P j
  · rw [Set.indicator_of_mem (h.mpr hx), Set.indicator_of_mem hx]
    change ψ.complex (-(X (Fin.rev (0 : Fin r)) 0)) = _
    rw [Fin.rev_zero]
  · rw [Set.indicator_of_notMem (mt h.mp hx), Set.indicator_of_notMem hx]

/-- The phase from the upper column and the inverse corner character give
exactly the principal row test with reciprocal row volume. -/
theorem adjacentColumnBox_fourier (hμ : IsRowSelfDual ψ μ r) (j : ℕ) (x : Row) :
    (∫ X in (P j : Set XMat), ψ.complex (-(X (Fin.last m) 0)) *
      ψ.complex (∑ i, x i * X i 0) ∂rectangularMeasure μ r 1) =
      equalRankNormalizedLastRowTest F μ m j x := by
  let y : Row := fun i => -(x i.rev)
  have hy : -y = fun i => x i.rev := by ext i; simp [y]
  have hp (X : XMat) : rowPairing (e X) y = ∑ i, x i * X i 0 := by
    change (∑ i : Fin r, -(X i.rev 0) * -(x i.rev)) = _
    simp only [neg_mul_neg, mul_comm (X _ _)]
    exact Equiv.sum_comp Fin.revPerm (fun i => x i * X i 0)
  have he := funext (equalRankFirstRowTest_fourierPair F m μ ψ j)
  rw [← equalRankFirstRowTest_reverse_eq, ← hy, ← (hμ (equalRankFirstRowTest F m μ j)).2 y,
    ← he, rowFourierIntegral, ← (adjacentColumnRow_preserving F m μ).integral_comp',
    ← integral_indicator (P j).isOpen.measurableSet]
  apply integral_congr_ae
  filter_upwards with X
  rw [hp, equalRankRowPhaseCutoff_adjacentColumnRow, mul_comm]
  by_cases hx : X ∈ P j
  · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx]
  · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, zero_mul]

end Langlands.Shahidi
