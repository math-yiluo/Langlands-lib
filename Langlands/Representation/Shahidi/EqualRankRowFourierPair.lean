import Langlands.HarmonicAnalysis.RowFourierCompatibilityProof
import Langlands.Representation.Shahidi.EqualRankPrincipalFourier

/-! # The row Fourier pair for the equal-rank corner average -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types true

namespace Langlands.Shahidi

open HarmonicAnalysis MeasureTheory

universe uF

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{uF} p) (n : ℕ)

local notation "T" => F.canonicalTopologicalData
private local instance fieldTopology : TopologicalSpace F.Carrier := (T).topology
private local instance fieldValuativeRel : ValuativeRel F.Carrier := (T).valuativeRel
private local instance fieldLocal : IsNonarchimedeanLocalField F.Carrier := (T).localField
private local instance fieldT2 : T2Space F.Carrier := (T).fieldT2
private local instance fieldSecondCountable : SecondCountableTopology F.Carrier :=
  (T).secondCountableTopology
private local instance fieldMeasurable : MeasurableSpace F.Carrier := borel _
private local instance fieldBorel : BorelSpace F.Carrier := ⟨rfl⟩

local notation "r" => n + 1
local notation "Row" => Fin (n + 1) → F.Carrier

private def firstRowCentre : Row := fun i => if i = 0 then 1 else 0

/-- The row box centered at the first standard basis vector. -/
def equalRankFirstRowBox (j : ℕ) : Set Row :=
  Set.univ.pi fun i => {x | x - firstRowCentre F n i ∈ (T).additiveLattice (-(j : ℤ))}

theorem equalRankFirstRowBox_isCompact (j : ℕ) : IsCompact (equalRankFirstRowBox F n j) := by
  apply isCompact_univ_pi
  intro i
  let e := Homeomorph.addRight (-(firstRowCentre F n i))
  have h : IsCompact {x : F.Carrier |
      x + -(firstRowCentre F n i) ∈ (T).additiveLattice (-(j : ℤ))} :=
    e.isCompact_preimage.mpr ((T).isCompact_additiveLattice (-(j : ℤ)))
  simpa only [sub_eq_add_neg] using h

theorem equalRankFirstRowBox_isOpen (j : ℕ) : IsOpen (equalRankFirstRowBox F n j) :=
  isOpen_set_pi Set.finite_univ fun _ _ =>
    ((T).isOpen_additiveLattice _).preimage (continuous_id.sub continuous_const)

private def firstRowBoxVolume (ν : AdditiveHaarMeasure F.Carrier) (j : ℕ) : ℂ :=
  ∏ _ : Fin r, ((ν.measure ((T).additiveLattice (-(j : ℤ)) : Set F.Carrier)).toReal : ℂ)

/-- The normalized characteristic function of the first-coordinate row box. -/
def equalRankFirstRowTest (ν : AdditiveHaarMeasure F.Carrier) (j : ℕ) : SchwartzBruhat Row :=
  (firstRowBoxVolume F n ν j)⁻¹ • Hecke.TestFunction.characteristic
    ⟨(equalRankFirstRowBox_isCompact F n j).isClosed, equalRankFirstRowBox_isOpen F n j⟩
    (equalRankFirstRowBox_isCompact F n j)

private theorem indicator_rowBox_product (C : Fin r → Set F.Carrier) (x : Row) :
    (Set.univ.pi C).indicator (fun _ => (1 : ℂ)) x =
      ∏ i, (C i).indicator (fun _ => (1 : ℂ)) (x i) := by
  simpa only [Finset.coe_univ, Pi.one_def] using
    (Set.indicator_pi_one_apply (M₀ := ℂ) Finset.univ C x)

private theorem rowFourierIntegral_product (ν : AdditiveHaarMeasure F.Carrier)
    (ψ : UnitaryAdditiveCharacter F.Carrier) (f : Fin r → F.Carrier → ℂ) (y : Row) :
    rowFourierIntegral ψ ν r (fun x => ∏ i, f i (x i)) y =
      ∏ i, fourierIntegral ψ ν (f i) (y i) := by
  have hchar (a : Row) (s : Finset (Fin r)) :
      ψ.complex (∑ i ∈ s, a i) = ∏ i ∈ s, ψ.complex (a i) := by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      simp only [Finset.sum_insert hi, Finset.prod_insert hi, AddChar.map_add_eq_mul, ih]
  have he (x : Row) : ψ.complex (rowPairing x y) * ∏ i, f i (x i) =
      ∏ i, ψ.complex (x i * y i) * f i (x i) := by
    rw [rowPairing, hchar (fun i => x i * y i), Finset.prod_mul_distrib]
  unfold rowFourierIntegral rowMeasure fourierIntegral
  simp_rw [he]
  exact integral_fintype_prod_eq_prod (μ := fun _ : Fin r => ν.measure)
    (fun i x => ψ.complex (x * y i) * f i x)

set_option maxHeartbeats 2300000 in
/-- The row cutoff obtained by principal averaging is the plus Fourier
transform of the normalized first-coordinate box, for the supplied scalar Haar measure. -/
theorem equalRankFirstRowTest_fourierPair
    (ν : AdditiveHaarMeasure F.Carrier) (ψ : UnitaryAdditiveCharacter F.Carrier) (j : ℕ) :
    IsRowFourierPair ψ ν (equalRankFirstRowTest F n ν j) (equalRankRowPhaseCutoff F n ψ j) := by
  let C (i : Fin r) : Set F.Carrier :=
    {x | x - firstRowCentre F n i ∈ (T).additiveLattice (-(j : ℤ))}
  let S : Set Row := Set.univ.pi fun _ => ((T).additiveLattice ((T).additiveConductor ψ + j) : Set F.Carrier)
  let W := (Set.univ.pi C).indicator fun _ => (1 : ℂ)
  let v := firstRowBoxVolume F n ν j
  have hv : v ≠ 0 := by
    unfold v firstRowBoxVolume
    apply Finset.prod_ne_zero_iff.mpr
    intro i _
    exact Complex.ofReal_ne_zero.mpr ((padicLatticeHaar F T).1 ν _).2.1.ne'
  intro y
  have hscale : rowFourierIntegral ψ ν r (equalRankFirstRowTest F n ν j) y =
      v⁻¹ * rowFourierIntegral ψ ν r W y := by
    unfold rowFourierIntegral
    change (∫ x, ψ.complex (rowPairing x y) * (v⁻¹ * W x) ∂rowMeasure ν r) = _
    simp_rw [mul_left_comm (ψ.complex _) v⁻¹]
    rw [integral_const_mul]
  have hW : W = fun x => ∏ i, (C i).indicator (fun _ => (1 : ℂ)) (x i) :=
    funext (indicator_rowBox_product F n C)
  have hf (i : Fin r) : fourierIntegral ψ ν ((C i).indicator fun _ => (1 : ℂ)) (y i) =
      ((ν.measure ((T).additiveLattice (-(j : ℤ)) : Set F.Carrier)).toReal : ℂ) *
        ψ.complex (firstRowCentre F n i * y i) *
        (((T).additiveLattice ((T).additiveConductor ψ + j) : Set F.Carrier).indicator
          (fun _ => (1 : ℂ)) (y i)) := by
    simpa only [C, sub_neg_eq_add] using
      (padicLatticeFourier F T ψ ν (-(j : ℤ)) (firstRowCentre F n i) (y i)).2
  have hchar : (∏ i : Fin r, ψ.complex (firstRowCentre F n i * y i)) = ψ.complex (y 0) := by
    rw [Finset.prod_eq_single (0 : Fin r)]
    · simp [firstRowCentre]
    · intro i _ hi
      simp [firstRowCentre, hi]
    · simp
  rw [hscale, hW, rowFourierIntegral_product, Finset.prod_congr rfl fun i _ => hf i,
    Finset.prod_mul_distrib, Finset.prod_mul_distrib, hchar, ← indicator_rowBox_product F n]
  change S.indicator (fun x => ψ.complex (x 0)) y =
    v⁻¹ * (v * ψ.complex (y 0) * S.indicator (fun _ => (1 : ℂ)) y)
  by_cases hy : y ∈ S
  · rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy, mul_one, ← mul_assoc,
      inv_mul_cancel₀ hv, one_mul]
  · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy, mul_zero, mul_zero]

end Langlands.Shahidi
