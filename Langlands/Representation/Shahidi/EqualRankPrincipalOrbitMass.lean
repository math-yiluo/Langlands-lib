import Langlands.Representation.Shahidi.EqualRankPrincipalRows
import Langlands.Analysis.Local.QuotientMass

/-! # The quotient mass at a principal last-row level -/

noncomputable section

set_option autoImplicit false

namespace Langlands.Shahidi

open GeneralLinear HarmonicAnalysis MeasureTheory MeasureTheory.Measure QuotientIntegration RankinSelberg
open RankinSelberg.GLDeterminantDensity RankinSelberg.LastRowReduction
open scoped NNReal ENNReal

universe uF

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{uF} p)

local notation "T" => F.canonicalTopologicalData
private local instance fieldTopology : TopologicalSpace F.Carrier := (T).topology
private local instance fieldValuativeRel : ValuativeRel F.Carrier := (T).valuativeRel
private local instance fieldLocal : IsNonarchimedeanLocalField F.Carrier := (T).localField
private local instance fieldT2 : T2Space F.Carrier := (T).fieldT2
private local instance fieldSecondCountable : SecondCountableTopology F.Carrier :=
  (T).secondCountableTopology
private local instance fieldMeasurable : MeasurableSpace F.Carrier := borel _
private local instance fieldBorel : BorelSpace F.Carrier := ⟨rfl⟩
private local instance fieldMeasurableAdd : MeasurableAdd₂ F.Carrier := ⟨continuous_add.measurable⟩
private local instance glLocallyCompact (d : ℕ) :
    LocallyCompactSpace (GeneralLinear d F.Carrier) := (T).generalLinearLocallyCompactSpace d
private local instance glSecondCountable (d : ℕ) :
    SecondCountableTopology (GeneralLinear d F.Carrier) := (T).generalLinearSecondCountableTopology d
private local instance glMeasurable (d : ℕ) : MeasurableSpace (GeneralLinear d F.Carrier) := borel _
private local instance glBorel (d : ℕ) : BorelSpace (GeneralLinear d F.Carrier) := ⟨rfl⟩
private local instance unipotentMeasurable (d : ℕ) :
    MeasurableSpace (upperUnipotent d F.Carrier) := borel _
private local instance unipotentBorel (d : ℕ) :
    BorelSpace (upperUnipotent d F.Carrier) := ⟨rfl⟩
private local instance quotientMeasurable (d : ℕ) :
    MeasurableSpace (LeftQuotient (upperUnipotent d F.Carrier)) := borel _
private local instance quotientBorel (d : ℕ) :
    BorelSpace (LeftQuotient (upperUnipotent d F.Carrier)) := ⟨rfl⟩

local notation "G[" d "]" => GeneralLinear d F.Carrier
local notation "U[" d "]" => upperUnipotent d F.Carrier
local notation "Q[" d "]" => LeftQuotient (upperUnipotent d F.Carrier)
local notation "K[" d "," j "]" => Conductor.principalLevelOpenSubgroup F.Carrier d j

variable (ν : AdditiveHaarMeasure F.Carrier)

local notation "η[" d "]" =>
  equalRankExchangeHaar F d (rectangularMeasure ν (d + 1) (d + 1))

theorem equalRankExchangeHaar_isHaarMeasure (d : ℕ) : (η[d]).IsHaarMeasure := by
  obtain ⟨c, hc, h⟩ := padic_exists_weightedRestriction_eq_generalLinearHaar F T d
    (rectangularMeasure ν (d + 1) (d + 1))
  change η[d] = c • generalLinearHaar F.Carrier d at h
  rw [h]
  exact IsHaarMeasure.nnreal_smul _ hc.ne'

theorem equalRankExchangeHaar_regular (d : ℕ) : (η[d]).Regular := by
  obtain ⟨c, _, h⟩ := padic_exists_weightedRestriction_eq_generalLinearHaar F T d
    (rectangularMeasure ν (d + 1) (d + 1))
  change η[d] = c • generalLinearHaar F.Carrier d at h
  rw [h]
  exact Measure.Regular.smul ENNReal.coe_ne_top

private theorem levelMass (ψ : UnitaryAdditiveCharacter F.Carrier) (d : ℕ)
    {j : ℕ} (hj : 0 < j) :
    (η[d]).real (K[d, j] : Set G[d + 1]) = equalRankPrincipalScalarMass F ν j ^ ((d + 1)^2) := by
  have h := equalRankPrincipalLevel_measureReal F d ψ ν hj
  simp only [rectangularLatticeVolume, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← pow_mul, ← Complex.ofReal_pow] at h
  rw [pow_two (d + 1)]
  exact_mod_cast h

variable (n : ℕ)

local notation "r" => n + 1
local notation "O[" d "," j "]" =>
  compactOpenQuotientOrbit (GeneralLinear.upperUnipotent (d + 1) F.Carrier)
    (Conductor.principalLevelOpenSubgroup F.Carrier d j)

/-- The principal identity-orbit ratio after division by the mass of its
last-row box. The scalar is the same at every positive level. -/
def HasUniformPrincipalOrbitMass
    (μ : Measure Q[r + 1]) (μ' : Measure Q[r]) (κ : ℝ) : Prop :=
  0 < κ ∧ ∀ j : ℕ, 0 < j →
    μ.real (O[n + 1, j]) =
      κ * equalRankPrincipalScalarMass F ν j ^ (r + 1) * μ'.real (O[n, j])

set_option maxHeartbeats 6500000 in
set_option maxRecDepth 3000 in
/-- The last-column coordinate normalization of the upper-unipotent Haar
measures is the entire quotient orbit scalar after the row normalization. -/
theorem exists_uniformPrincipalOrbitMass (ψ : UnitaryAdditiveCharacter F.Carrier)
    (dn : Measure U[r + 1]) [dn.IsHaarMeasure] [dn.IsMulRightInvariant]
    (dn' : Measure U[r]) [dn'.IsHaarMeasure] [dn'.IsMulRightInvariant]
    (μ : Measure Q[r + 1]) (μ' : Measure Q[r])
    (hμ : IsCompatible U[r + 1] η[n + 1] dn μ)
    (hμ' : IsCompatible U[r] η[n] dn' μ') :
    ∃ κ : ℝ, HasUniformPrincipalOrbitMass F ν n μ μ' κ := by
  let vol := rowMeasure ν r
  have hscalar (a : F.Carrier) (ha : a ≠ 0) :
      ν.measure.map (fun x => a * x) = ((T).normalizedAbsHom a)⁻¹ • ν.measure :=
    padicScalarHaarScaling F T ν.measure (Units.mk0 a ha)
  have hdet (M : Matrix (Fin r) (Fin r) F.Carrier) (hM : M.det ≠ 0) :
      vol.map (Matrix.toLin' M) = ((T).normalizedAbsHom M.det)⁻¹ • vol :=
    haarMeasure_map_matrix ν.measure (T).normalizedAbsHom hscalar vol hM
  let : (η[n + 1]).IsHaarMeasure := equalRankExchangeHaar_isHaarMeasure F ν (n + 1)
  let : (η[n]).IsHaarMeasure := equalRankExchangeHaar_isHaarMeasure F ν n
  let : (η[n + 1]).Regular := equalRankExchangeHaar_regular F ν (n + 1)
  let : (η[n]).Regular := equalRankExchangeHaar_regular F ν n
  let : LocallyCompactSpace U[r + 1] := UpperUnipotent.locallyCompactSpace
  let : LocallyCompactSpace U[r] := UpperUnipotent.locallyCompactSpace
  obtain ⟨κ, hκ⟩ := exists_coordinateMeasure_eq_smul (T).normalizedAbsHom vol hdet dn' dn
  let A (j : ℕ) : Set U[r + 1] := {u | u.val ∈ K[n + 1, j]}
  let A' (j : ℕ) : Set U[r] := {u | u.val ∈ K[n, j]}
  have hcoordinate (j : ℕ) (hj : 0 < j) :
      (κ : ℝ) * dn.real (A j) =
        equalRankPrincipalScalarMass F ν j ^ r * dn'.real (A' j) := by
    have h := coordinateMeasure_conj (T).normalizedAbsHom vol hdet dn' (K[n + 1, j]) (1 : G[r])
    simp only [map_one, inv_one, mul_one, one_mul, Units.val_one, Matrix.det_one,
      ENNReal.coe_one, levelOpen_principalLevel F n hj, hκ, Measure.coe_nnreal_smul_apply] at h
    have hreal := congrArg ENNReal.toReal h
    simp only [ENNReal.toReal_mul, ENNReal.coe_toReal, ← measureReal_def] at hreal
    change (κ : ℝ) * dn.real (A j) =
      (rowMeasure ν r).real (col ⁻¹' (K[n + 1, j] : Set G[r + 1])) * dn'.real (A' j) at hreal
    rwa [equalRankPrincipalColumn_mass F n ν hj] at hreal
  have horbit (j : ℕ) :
      0 < dn.real (A j) ∧ μ.real (O[n + 1, j]) =
        (dn.real (A j))⁻¹ * (η[n + 1]).real (K[n + 1, j] : Set G[r + 1]) := by
    obtain ⟨hpos, hfin, he⟩ := orbit_measure U[r + 1] UpperUnipotent.isClosed η[n + 1] dn
      (K[n + 1, j]) (Conductor.isCompact_principalLevelOpenSubgroup F.Carrier (n + 1) j)
      μ hμ 1
    simp only [inv_one, one_mul, mul_one] at hpos hfin he
    refine ⟨ENNReal.toReal_pos hpos.ne' hfin.ne, ?_⟩
    have h := congrArg ENNReal.toReal he
    simpa only [A, compactOpenQuotientOrbit, ENNReal.toReal_mul, ENNReal.toReal_inv,
      measureReal_def] using h
  have horbit' (j : ℕ) :
      0 < dn'.real (A' j) ∧ μ'.real (O[n, j]) =
        (dn'.real (A' j))⁻¹ * (η[n]).real (K[n, j] : Set G[r]) := by
    obtain ⟨hpos, hfin, he⟩ := orbit_measure U[r] UpperUnipotent.isClosed η[n] dn'
      (K[n, j]) (Conductor.isCompact_principalLevelOpenSubgroup F.Carrier n j) μ' hμ' 1
    simp only [inv_one, one_mul, mul_one] at hpos hfin he
    refine ⟨ENNReal.toReal_pos hpos.ne' hfin.ne, ?_⟩
    have h := congrArg ENNReal.toReal he
    simpa only [A', compactOpenQuotientOrbit, ENNReal.toReal_mul, ENNReal.toReal_inv,
      measureReal_def] using h
  have hκpos : 0 < (κ : ℝ) := by
    have hm := hcoordinate 1 Nat.one_pos
    have hp := mul_pos (pow_pos (equalRankPrincipalScalarMass_pos F ν 1) r) (horbit' 1).1
    exact pos_of_mul_pos_left (hm ▸ hp) (horbit 1).1.le
  refine ⟨κ, hκpos, fun j hj => ?_⟩
  let M := equalRankPrincipalScalarMass F ν j
  have hexp : (r + 1)^2 = r^2 + r + (r + 1) := by ring
  rw [(horbit j).2, (horbit' j).2, levelMass F ν ψ _ hj, levelMass F ν ψ _ hj,
    hexp, pow_add, pow_add]
  change (dn.real (A j))⁻¹ * (M ^ r^2 * M ^ r * M ^ (r + 1)) =
    (κ : ℝ) * M ^ (r + 1) * ((dn'.real (A' j))⁻¹ * M ^ r^2)
  field_simp [(horbit j).1.ne', (horbit' j).1.ne']
  linear_combination -(M ^ r^2 * M ^ (r + 1)) * hcoordinate j hj

end Langlands.Shahidi
