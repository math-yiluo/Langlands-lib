import Langlands.Representation.GodementJacquet.SimpleAlgebra.SimpleZetaUnitHaar
import Langlands.HarmonicAnalysis.UnitConjugation.IdempotentParabolicCoordinates
import Langlands.HarmonicAnalysis.HaarConjugacy
import Langlands.HarmonicAnalysis.TriangularHaarModulus

/-! # The half-modulus and the two upper-corner Jacobians -/

noncomputable section

namespace Langlands.GodementJacquet.SimpleAlgebra

open MeasureTheory MeasureTheory.Measure Set _root_.Topology
open Langlands.CentralSimple Langlands.LocalField Langlands.HarmonicAnalysis
open Langlands.HarmonicAnalysis.UnitConjugation.IdempotentCentralizer
open scoped NNReal ENNReal

universe u

variable (F : Type u) [Field F] {B : Type u} [Ring B] [Algebra F B] {e : B}

local notation "Levi" => Subalgebra.centralizer F (Set.singleton e)
local notation "Upper" => offDiagonalCorner F e

private abbrev diagonalIncl : Leviˣ →* Bˣ := Units.map (Levi).val.toMonoidHom

local notation "diagIncl" => diagonalIncl F (e := e)

section Coordinates

variable [FiniteDimensional F B] [TopologicalSpace B] [IsTopologicalRing B]
variable (he : IsIdempotentElem e)

/-- The parabolic point with Levi component `m` and unipotent component `1+z`. -/
def zetaParabolicPoint (m : Leviˣ) (z : Upper) : parabolicUnits F he :=
  parabolicUnitsHomeomorph F he (leviUnitsEquiv F m,
    upperCornerUnitsEquiv F he (Multiplicative.ofAdd z))

@[simp] theorem zetaParabolicPoint_val (m : Leviˣ) (z : Upper) :
    (zetaParabolicPoint F he m z).val = diagIncl m * upperCornerUnit F he z := rfl

/-- In additive coordinates the point is `m + m z`. -/
theorem zetaParabolicPoint_add (m : Leviˣ) (z : Upper) :
    ((zetaParabolicPoint F he m z).val : B) = m.val.val + (upperCornerMulEquiv F m 1 z).val := by
  change m.val.val * (1 + z.val) = m.val.val + (m.val.val * z.val * 1)
  rw [mul_add, mul_one, mul_one]

/-- The parabolic projection extracts the two units of the diagonal corners. -/
theorem parabolicCornerHom_zetaParabolicPoint (m : Leviˣ) (z : Upper) :
    parabolicCornerHom F he (zetaParabolicPoint F he m z) =
      (diagonalCornerUnitsEquiv F he).symm m := by
  let w := upperCornerMulEquiv F m 1 z
  have hw₁ : e * w.val * e = 0 := by
    obtain ⟨x, hx⟩ := w.property
    rw [← hx, cornerProjection_apply]
    calc
      e * (e * x * (1 - e)) * e = (e * e) * x * ((1 - e) * e) := by noncomm_ring
      _ = 0 := by rw [(idempotent_mul_rules he).2.1, mul_zero]
  have hw₂ : (1 - e) * w.val * (1 - e) = 0 := by
    obtain ⟨x, hx⟩ := w.property
    rw [← hx, cornerProjection_apply]
    calc
      (1 - e) * (e * x * (1 - e)) * (1 - e) = ((1 - e) * e) * x * (1 - e) * (1 - e) := by
        noncomm_ring
      _ = 0 := by rw [(idempotent_mul_rules he).2.1, zero_mul, zero_mul, zero_mul]
  apply Prod.ext <;> apply Units.ext <;> apply Subtype.ext
  · rw [parabolicCornerHom_fst_val, zetaParabolicPoint_add, mul_add, add_mul, hw₁, add_zero]
    rfl
  · rw [parabolicCornerHom_snd_val, zetaParabolicPoint_add, mul_add, add_mul, hw₂, add_zero]
    rfl

end Coordinates

section Modulus

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
variable [FiniteDimensional F B] [TopologicalSpace B] [IsModuleTopology F B]
variable (he : IsIdempotentElem e)

local notation "Unipotent" => upperCornerUnits F he
local notation "Parabolic" => parabolicUnits F he

/-- The residue-normalized absolute value of the determinant of `z ↦ a z d`.
On a finite-dimensional upper corner with its module topology, it measures the
Haar scaling of this linear automorphism. -/
def upperCornerJacobian (a d : Leviˣ) : ℝ≥0 :=
  distribHaarChar F (LinearEquiv.det (upperCornerMulEquiv F a d))

omit [FiniteDimensional F B] [TopologicalSpace B] [IsModuleTopology F B] in
/-- The upper-corner Jacobian is positive. -/
theorem upperCornerJacobian_pos (a d : Leviˣ) : 0 < upperCornerJacobian F a d :=
  distribHaarChar_pos

private def upperCornerMulTopological (a d : Leviˣ) :
    Multiplicative Upper ≃ₜ* Multiplicative Upper :=
  let C := linearEquivToContinuousAddEquiv (upperCornerMulEquiv F a d)
  { toMulEquiv := C.toAddEquiv.toMultiplicative
    continuous_toFun := C.continuous
    continuous_invFun := C.symm.continuous }

private theorem mulEquivHaarChar_upperCorner (a d : Leviˣ) :
    letI : IsTopologicalAddGroup Upper := IsModuleTopology.isTopologicalAddGroup F Upper
    letI : MeasurableSpace (Multiplicative Upper) := borel (Multiplicative Upper)
    letI : BorelSpace (Multiplicative Upper) := ⟨rfl⟩
    letI : LocallyCompactSpace (Multiplicative Upper) := locallyCompactSpace_of_finiteDimensional F Upper
    mulEquivHaarChar (upperCornerMulTopological F a d) = upperCornerJacobian F a d := by
  let : IsTopologicalAddGroup Upper := IsModuleTopology.isTopologicalAddGroup F Upper
  let : LocallyCompactSpace Upper := locallyCompactSpace_of_finiteDimensional F Upper
  let : T2Space Upper := t2Space_of_finiteDimensional F Upper
  let : SecondCountableTopology Upper := secondCountableTopology_of_finiteDimensional F Upper
  let : MeasurableSpace Upper := borel Upper
  let : BorelSpace Upper := ⟨rfl⟩
  let : MeasurableSpace (Multiplicative Upper) := borel (Multiplicative Upper)
  let : BorelSpace (Multiplicative Upper) := ⟨rfl⟩
  let : LocallyCompactSpace (Multiplicative Upper) := locallyCompactSpace_of_finiteDimensional F Upper
  let ν : Measure Upper := addHaar
  let ν' : Measure (Multiplicative Upper) := ν
  let : ν'.IsHaarMeasure :=
    { toIsFiniteMeasureOnCompacts := inferInstanceAs (IsFiniteMeasureOnCompacts ν)
      map_mul_left_eq_self := fun x => map_add_left_eq_self ν x.toAdd
      toIsOpenPosMeasure := inferInstanceAs ν.IsOpenPosMeasure }
  let : ν'.Regular := inferInstanceAs ν.Regular
  change mulEquivHaarChar (upperCornerMulTopological F a d) = upperCornerJacobian F a d
  apply mulEquivHaarChar_eq_of_smul_map ν'
  change upperCornerJacobian F a d • ν.map (upperCornerMulEquiv F a d) = ν
  rw [map_linearEquiv_addHaar, smul_smul]
  change (upperCornerJacobian F a d * (upperCornerJacobian F a d)⁻¹) • ν = ν
  rw [mul_inv_cancel₀ (upperCornerJacobian_pos F a d).ne', one_smul]

private theorem parabolicConjugation_eq (m : Leviˣ) (z w : Upper) :
    letI : IsTopologicalRing B := IsModuleTopology.isTopologicalRing F B
    let p : Parabolic := zetaParabolicPoint F he m z
    let pN : Subgroup.normalizer (Unipotent : Set Bˣ) :=
      ⟨p.val, parabolicUnits_le_normalizer F he p.property⟩
    HaarModulus.normalizerConj Unipotent pN
        (upperCornerUnitsEquiv F he (Multiplicative.ofAdd w)) =
      upperCornerUnitsEquiv F he (Multiplicative.ofAdd (upperCornerMulEquiv F m m⁻¹ w)) := by
  let : IsTopologicalRing B := IsModuleTopology.isTopologicalRing F B
  apply Subtype.ext
  have hc : Commute (upperCornerUnit F he z) (upperCornerUnit F he w) := by
    exact (Commute.all (Multiplicative.ofAdd z) (Multiplicative.ofAdd w)).map (upperCornerUnitsHom F he)
  change (diagIncl m * upperCornerUnit F he z) * upperCornerUnit F he w *
    (diagIncl m * upperCornerUnit F he z)⁻¹ = _
  rw [mul_inv_rev, mul_assoc (diagIncl m), hc.eq, mul_assoc,
    mul_assoc (upperCornerUnit F he w), ← mul_assoc (upperCornerUnit F he z),
    mul_inv_cancel, one_mul]
  apply Units.ext
  change m.val.val * ((1 + w.val) * m.inv.val) = 1 + (m.val.val * w.val * m.inv.val)
  rw [add_mul, one_mul, mul_add, ← mul_assoc m.val.val w.val,
    show m.val.val * m.inv.val = 1 from congrArg Subtype.val m.val_inv]

/-- On a Levi–unipotent point the half-modulus is the positive square root of the
Jacobian of conjugation by the Levi component on the upper corner. -/
theorem parabolicHalfModulus_zetaParabolicPoint (m : Leviˣ) (z : Upper) :
    letI : IsTopologicalRing B := IsModuleTopology.isTopologicalRing F B
    (parabolicHalfModulus F he (zetaParabolicPoint F he m z) : ℂ) =
      ((NNReal.sqrt (upperCornerJacobian F m m⁻¹) : ℝ) : ℂ) := by
  let : IsTopologicalRing B := IsModuleTopology.isTopologicalRing F B
  let : LocallyCompactSpace Bˣ := locallyCompactSpace_units F (B := B)
  let : LocallyCompactSpace Unipotent := (isClosed_upperCornerUnits F he).locallyCompactSpace
  let : LocallyCompactSpace (Multiplicative Upper) := locallyCompactSpace_of_finiteDimensional F Upper
  let : IsTopologicalAddGroup Upper := IsModuleTopology.isTopologicalAddGroup F Upper
  let : MeasurableSpace (Multiplicative Upper) := borel (Multiplicative Upper)
  let : BorelSpace (Multiplicative Upper) := ⟨rfl⟩
  let : MeasurableSpace Unipotent := borel Unipotent
  let : BorelSpace Unipotent := ⟨rfl⟩
  let E := upperCornerMulTopological F m m⁻¹
  let p := zetaParabolicPoint F he m z
  let pN : Subgroup.normalizer (Unipotent : Set Bˣ) :=
    ⟨p.val, parabolicUnits_le_normalizer F he p.property⟩
  have hh : mulEquivHaarChar (HaarModulus.normalizerConj Unipotent pN) =
      upperCornerJacobian F m m⁻¹ := by
    rw [← Langlands.Geometric.haarChar_eq_of_conjugacy (upperCornerUnitsEquiv F he) E
      (HaarModulus.normalizerConj Unipotent pN) (fun w =>
        (parabolicConjugation_eq F he m z w.toAdd).symm)]
    exact mulEquivHaarChar_upperCorner F m m⁻¹
  change (((NNReal.sqrt (mulEquivHaarChar (HaarModulus.normalizerConj Unipotent pN)) : ℝ)) : ℂ) = _
  rw [hh]

section ReducedNorm

variable [Algebra.IsCentral F B] [IsSimpleRing B]
variable [Algebra.IsCentral F he.Corner] [IsSimpleRing he.Corner]
variable [Algebra.IsCentral F he.one_sub.Corner] [IsSimpleRing he.one_sub.Corner]

omit [TopologicalSpace B] [IsModuleTopology F B] in
/-- The upper-corner Jacobian in terms of the two diagonal reduced norms. -/
theorem upperCornerJacobian_eq (a d : Leviˣ) :
    (upperCornerJacobian F a d : ℝ) =
      reducedNormAbs (F := F) ((diagonalCornerUnitsEquiv F he).symm a).1 ^ reducedDegree F he.one_sub.Corner *
        reducedNormAbs (F := F) ((diagonalCornerUnitsEquiv F he).symm d).2 ^ reducedDegree F he.Corner := by
  rw [upperCornerJacobian,
    Langlands.HarishChandraSchwartz.distribHaarChar_eq_residueNormalizedAbsoluteValue F,
    LinearEquiv.coe_det]
  change residueNormalizedAbsoluteValue F (LinearMap.det (upperCornerMul F a.val d.val)) = _
  rw [det_upperCornerMul F he, map_mul, map_pow, map_pow]
  rfl

/-- The absolute reduced norm of a parabolic point is the product of those of its
Levi components. -/
theorem reducedNormAbs_zetaParabolicPoint (m : Leviˣ) (z : Upper) :
    letI : IsTopologicalRing B := IsModuleTopology.isTopologicalRing F B
    reducedNormAbs (F := F) ((zetaParabolicPoint F he m z).val : Bˣ) =
      reducedNormAbs (F := F) ((diagonalCornerUnitsEquiv F he).symm m).1 *
        reducedNormAbs (F := F) ((diagonalCornerUnitsEquiv F he).symm m).2 := by
  let : IsTopologicalRing B := IsModuleTopology.isTopologicalRing F B
  let x := (diagonalCornerUnitsEquiv F he).symm m
  have h := congrArg (fun m : Leviˣ => m.val.val) ((diagonalCornerUnitsEquiv F he).apply_symm_apply m)
  change x.1.val.val + x.2.val.val = m.val.val at h
  simp only [reducedNormAbs_apply, zetaParabolicPoint_add, ← h]
  rw [reducedNormOf_block_sum F he, map_mul]

end ReducedNorm
end Modulus

end Langlands.GodementJacquet.SimpleAlgebra
