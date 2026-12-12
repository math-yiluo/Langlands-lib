import Langlands.Representation.Shahidi.EqualRankRowFourierPair
import Langlands.Representation.RankinSelberg.EqualRankLastRowReductionProof

/-! # Principal last rows and column masses -/

noncomputable section

set_option autoImplicit false

namespace Langlands.Shahidi

open GeneralLinear HarmonicAnalysis MeasureTheory RankinSelberg
open RankinSelberg.UniformRankOneTwist RankinSelberg.LastRowReduction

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
local notation "G" => GeneralLinear (n + 1) F.Carrier
local notation "Row" => Fin (n + 1) → F.Carrier
local notation "K" => Conductor.principalLevelOpenSubgroup F.Carrier n
local notation "K₊" => Conductor.principalLevelOpenSubgroup F.Carrier (n + 1)
local notation "𝔭^" j => PadicField.TopologicalData.additiveLattice T (-(j : ℤ))

/-- The real mass of one scalar principal lattice. -/
def equalRankPrincipalScalarMass (ν : AdditiveHaarMeasure F.Carrier) (j : ℕ) : ℝ :=
  ν.measure.real (𝔭^j)

theorem equalRankPrincipalScalarMass_pos (ν : AdditiveHaarMeasure F.Carrier) (j : ℕ) :
    0 < equalRankPrincipalScalarMass F ν j := by
  have ho := (T).isOpen_additiveLattice (-(j : ℤ))
  have hc := (T).isCompact_additiveLattice (-(j : ℤ))
  have hpos := ho.measure_pos ν.measure ⟨0, ((T).additiveLattice _).zero_mem⟩
  exact ENNReal.toReal_pos hpos.ne' hc.measure_lt_top.ne

/-- The box of rows congruent to the last basis vector at a principal level. -/
def equalRankLastRowBox (j : ℕ) : Set Row :=
  Set.univ.pi fun i => {x | x - lastRow (1 : G) i ∈ 𝔭^j}

theorem equalRankLastRowBox_isCompact (j : ℕ) : IsCompact (equalRankLastRowBox F n j) := by
  apply isCompact_univ_pi
  intro i
  let e := Homeomorph.addRight (-(lastRow (1 : G) i))
  have h : IsCompact {x : F.Carrier | x + -(lastRow (1 : G) i) ∈ 𝔭^j} :=
    e.isCompact_preimage.mpr ((T).isCompact_additiveLattice (-(j : ℤ)))
  simpa only [sub_eq_add_neg] using h

theorem equalRankLastRowBox_isOpen (j : ℕ) : IsOpen (equalRankLastRowBox F n j) :=
  isOpen_set_pi Set.finite_univ fun _ _ =>
    ((T).isOpen_additiveLattice _).preimage (continuous_id.sub continuous_const)

/-- The unscaled characteristic function of the principal last-row box. -/
def equalRankLastRowIndicator (j : ℕ) : SchwartzBruhat Row :=
  Hecke.TestFunction.characteristic
    ⟨(equalRankLastRowBox_isCompact F n j).isClosed, equalRankLastRowBox_isOpen F n j⟩
    (equalRankLastRowBox_isCompact F n j)

theorem equalRankLastRowIndicator_apply (j : ℕ) (x : Row) :
    equalRankLastRowIndicator F n j x =
      (equalRankLastRowBox F n j).indicator (fun _ => (1 : ℂ)) x := rfl

set_option maxHeartbeats 1300000 in
/-- In positive level every row in the box lifts to a principal matrix by
changing just the last row of the identity. -/
theorem equalRankLastRowBox_eq_image {j : ℕ} (hj : 0 < j) :
    equalRankLastRowBox F n j = lastRow '' (K j : Set G) := by
  classical
  ext x
  simp only [equalRankLastRowBox, Set.mem_univ_pi, Set.mem_ofPred_eq]
  constructor
  · intro hx
    let X : Matrix (Fin r) (Fin r) F.Carrier := Matrix.of fun i k =>
      if i = Fin.last n then x k else (1 : Matrix (Fin r) (Fin r) F.Carrier) i k
    have hX (i k : Fin r) :
        X i k - (1 : Matrix (Fin r) (Fin r) F.Carrier) i k ∈ 𝔭^j := by
      by_cases hi : i = Fin.last n
      · subst i
        simpa [X, lastRow] using hx k
      · simp only [X, Matrix.of_apply, ite_eq_right hi, sub_self]
        exact ((T).additiveLattice _).zero_mem
    obtain ⟨g, hg, hval⟩ := UnequalRankMirabolicUnitTest.exists_mem_principalLevelSubgroup hj X
      (fun i k => by rw [RankOneBox.levelSet_eq_additiveLattice F j]; exact hX i k)
    refine ⟨g, hg, ?_⟩
    funext k
    change g.val (Fin.last n) k = x k
    rw [hval]
    simp only [X, Matrix.of_apply, ite_true]
  · rintro ⟨g, hg, rfl⟩ i
    exact ((val_mem_principalSet_iff F hj g).mpr hg) (Fin.last n) i

theorem equalRankLastRowIndicator_eq_image {j : ℕ} (hj : 0 < j) :
    (equalRankLastRowIndicator F n j : Row → ℂ) =
      (lastRow '' (K j : Set G)).indicator (fun _ => (1 : ℂ)) := by
  funext x
  rw [equalRankLastRowIndicator_apply, equalRankLastRowBox_eq_image F n hj]

theorem lastRow_mul_weylLong (g : G) :
    lastRow (g * weylLong r F.Carrier) = fun i => lastRow g i.rev := by
  funext i
  rw [lastRow_mul_eq_vecMul]
  simp [Matrix.vecMul, dotProduct, weylLong_entry, eq_comm]

/-- The normalized first-row box becomes the last-row indicator divided by
its row volume when the coordinates are reversed. -/
theorem equalRankFirstRowTest_reverse (ν : AdditiveHaarMeasure F.Carrier) (j : ℕ) (x : Row) :
    equalRankFirstRowTest F n ν j (fun i => x i.rev) =
      ((equalRankPrincipalScalarMass F ν j ^ r : ℝ) : ℂ)⁻¹ *
        equalRankLastRowIndicator F n j x := by
  have hentry (i : Fin r) :
      (if i = 0 then (1 : F.Carrier) else 0) = lastRow (1 : G) i.rev := by
    simp [lastRow, Matrix.one_apply, ← Fin.rev_zero, Fin.rev_inj, eq_comm]
  have hbox : (fun i => x i.rev) ∈ equalRankFirstRowBox F n j ↔
      x ∈ equalRankLastRowBox F n j := by
    simp only [equalRankFirstRowBox, equalRankLastRowBox, Set.mem_univ_pi, Set.mem_ofPred_eq]
    change (∀ i : Fin r, x i.rev - (if i = 0 then (1 : F.Carrier) else 0) ∈ 𝔭^j) ↔
      (∀ i : Fin r, x i - lastRow (1 : G) i ∈ 𝔭^j)
    simp only [hentry]
    exact ⟨fun h i => by simpa only [Fin.rev_rev] using h i.rev, fun h i => h i.rev⟩
  change ((∏ _ : Fin r, (equalRankPrincipalScalarMass F ν j : ℂ)) : ℂ)⁻¹ *
      (equalRankFirstRowBox F n j).indicator (fun _ => (1 : ℂ)) (fun i => x i.rev) = _
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, Complex.ofReal_pow,
    equalRankLastRowIndicator_apply]
  by_cases hx : x ∈ equalRankLastRowBox F n j
  · rw [Set.indicator_of_mem hx, Set.indicator_of_mem (hbox.mpr hx)]
  · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem (mt hbox.mp hx)]

/-- The last-column fiber above the identity at a positive principal level. -/
theorem col_preimage_principalLevel {j : ℕ} (hj : 0 < j) :
    col ⁻¹' (K₊ j : Set (GeneralLinear (r + 1) F.Carrier)) =
      Set.univ.pi (fun _ : Fin r => 𝔭^j) := by
  ext v
  change col v ∈ Conductor.principalLevelSubgroup F.Carrier (n + 1) j ↔ _
  rw [← val_mem_principalSet_iff F hj, Set.mem_univ_pi]
  constructor
  · intro hv i
    change v i ∈ 𝔭^j
    have h := hv i.castSucc (Fin.last r)
    change (Mirabolic.radicalElement v).val.val.val i.castSucc (Fin.last r) -
      (1 : Matrix (Fin (r + 1)) (Fin (r + 1)) F.Carrier) i.castSucc (Fin.last r) ∈ 𝔭^j at h
    simpa only [Mirabolic.radicalElement_last, Matrix.one_apply,
      ite_eq_right (Fin.castSucc_ne_last i), sub_zero] using h
  · intro hv i k
    change (Mirabolic.radicalElement v).val.val.val i k -
      (1 : Matrix (Fin (r + 1)) (Fin (r + 1)) F.Carrier) i k ∈ 𝔭^j
    induction k using Fin.lastCases with
    | cast k =>
      rw [Mirabolic.radicalElement_first, Matrix.one_apply, sub_self]
      exact ((T).additiveLattice _).zero_mem
    | last =>
      induction i using Fin.lastCases with
      | cast i =>
        rw [Mirabolic.radicalElement_last, Matrix.one_apply, ite_eq_right (Fin.castSucc_ne_last i),
          sub_zero]
        exact hv i
      | last =>
        rw [Mirabolic.radicalElement_bottom, Matrix.one_apply, sub_self]
        exact ((T).additiveLattice _).zero_mem

theorem equalRankPrincipalColumn_mass (ν : AdditiveHaarMeasure F.Carrier)
    {j : ℕ} (hj : 0 < j) :
    (rowMeasure ν r).real (col ⁻¹' (K₊ j : Set (GeneralLinear (r + 1) F.Carrier))) =
      equalRankPrincipalScalarMass F ν j ^ r := by
  rw [col_preimage_principalLevel F n hj, rowMeasure, measureReal_def, Measure.pi_pi,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, ENNReal.toReal_pow,
    equalRankPrincipalScalarMass, measureReal_def]

/-- The projected mirabolic part has exactly the smaller principal level. -/
theorem levelOpen_principalLevel {j : ℕ} (hj : 0 < j) : levelOpen (K₊ j) = K j := by
  ext g
  constructor
  · rintro ⟨a, ha, rfl⟩
    have h := (val_mem_principalSet_iff F hj a.val).mpr ha
    apply (val_mem_principalSet_iff F hj _).mp
    intro i k
    change a.val i.castSucc k.castSucc -
      (1 : Matrix (Fin r) (Fin r) F.Carrier) i k ∈ 𝔭^j
    simpa only [Matrix.sub_apply, Matrix.one_apply, Fin.castSucc_inj] using h i.castSucc k.castSucc
  · intro hg
    refine ⟨Mirabolic.levi g, ?_, Mirabolic.projection_levi g⟩
    have h := (val_mem_principalSet_iff F hj g).mpr hg
    apply (val_mem_principalSet_iff F hj _).mp
    intro i k
    change (Mirabolic.levi g).val i k -
      (1 : Matrix (Fin (r + 1)) (Fin (r + 1)) F.Carrier) i k ∈ 𝔭^j
    induction i using Fin.lastCases with
    | last =>
      have he : (Mirabolic.levi g).val (Fin.last r) k =
          (1 : Matrix (Fin (r + 1)) (Fin (r + 1)) F.Carrier) (Fin.last r) k := by
        rw [Mirabolic.levi_bottom, Matrix.one_apply]
        simp only [eq_comm]
      rw [he, sub_self]
      exact ((T).additiveLattice _).zero_mem
    | cast i =>
      induction k using Fin.lastCases with
      | last =>
        rw [Mirabolic.levi_last, Matrix.one_apply, ite_eq_right (Fin.castSucc_ne_last i), sub_zero]
        exact ((T).additiveLattice _).zero_mem
      | cast k =>
        rw [Mirabolic.levi_first]
        simpa only [Matrix.sub_apply, Matrix.one_apply, Fin.castSucc_inj] using h i k

end Langlands.Shahidi
