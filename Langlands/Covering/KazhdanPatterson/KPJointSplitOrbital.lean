import Langlands.Covering.KazhdanPatterson.KPJointSplitAbel

/-! # Rational split orbital integrals as Abel transforms -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 300000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
namespace Langlands.KazhdanPatterson.RankTwoMoments
open _root_.MeasureTheory _root_.MeasureTheory.Measure
open Langlands.Global Langlands.Global.GeneralLinearGroupPoints Langlands.TraceFormula
open scoped Pointwise Classical CompactlySupported
open Langlands.QuotientIntegration Langlands.Global.AdelicBlockDeterminantCharacter
open Langlands.Global.RankinSelbergGlobal.AdelicDiagonalUnipotentModulus
open Langlands.GroupScheme.GeneralLinear (diagonalMatrixUnits diagonalMatrixUnits_val)
open scoped NNReal _root_.Matrix
attribute [local instance high] BaseChange.leftQuotientMeasurableSpace
attribute [local instance] BaseChange.leftQuotient_borelSpace
variable (F : Type) [Field F] [NumberField F]
local notation "N" => AdelicGL.determinantNormOne F 2
local notation "A" => Adeles F
local notation "Z" => ordinaryDiagonal F
local notation "K" => jordanCompact F
local notation "B" => jordanBorel F
local notation "P" => Adeles F × (↥K)
local notation "U" => fun x : A => normOneShear F (Multiplicative.ofAdd x)
private local instance : T2Space (N) := (normOneAdelicHomeomorph F 2).symm.toHomeomorph.isEmbedding.t2Space
private local instance : LocallyCompactSpace (Adeles F) := adeles_locallyCompactSpace F
private local instance : SecondCountableTopology (Adeles F) := adeles_secondCountableTopology F
private local instance : T2Space (Adeles F) := adeles_t2Space F
private local instance : CompactSpace (K) := isCompact_iff_compactSpace.mp (isCompact_jordanCompact F)
local notation "δ" => diagonalMatrixUnits (n := Fin 2) (Adeles F)
local notation "D" => rationalDiagonal F
local notation "S" => RegularSplitPair F

/-- The inverse of the relative difference of an ordered pair of distinct entries. -/
def splitShearScale (s : S) : Fˣ :=
  s.val 0 / Units.mk0 ((s.val 0 : F) - (s.val 1 : F)) (sub_ne_zero.mpr fun h =>
    (by decide : (0 : Fin 2) ≠ 1) (s.property (Units.ext h)))

omit [NumberField F] in
private theorem splitShearScale_spec (s : S) :
    ((s.val 0 : F) - (s.val 1 : F)) * (splitShearScale F s : F) = s.val 0 := by
  have hn : (s.val 0 : F) - (s.val 1 : F) ≠ 0 := sub_ne_zero.mpr fun h =>
    (by decide : (0 : Fin 2) ≠ 1) (s.property (Units.ext h))
  simp [splitShearScale, div_eq_mul_inv, mul_left_comm, hn]

local notation "r" => fun s => Units.val (diagonalUnits F (splitShearScale F s))

theorem splitShear_conjugate (s : S) (x : A) :
    ((U) ((r) s * x))⁻¹ * (D s.val).val * (U) ((r) s * x) = (D s.val).val * (U) x := by
  apply Subtype.ext
  change (splitShear ((r) s * x))⁻¹ * (D s.val).val.val * splitShear ((r) s * x) =
    (D s.val).val.val * splitShear x
  rw [← diagonalIdeles_val,diagonalIdeles_rational]
  let a := fun i => (diagonalUnits F (s.val i)).val
  have he : (a 0 - a 1) * (r) s = a 0 := by
    change (Global.diagonal F (s.val 0) - Global.diagonal F (s.val 1)) *
      Global.diagonal F (splitShearScale F s) = Global.diagonal F (s.val 0)
    rw [← map_sub, ← map_mul, splitShearScale_spec]
  apply Units.ext
  rw [Units.val_mul, Units.val_mul, Units.val_mul, diagonalMatrixUnits_val]
  ext i j
  rw [Matrix.mul_apply, Matrix.diagonal_mul]
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_diagonal, Fin.sum_univ_two, splitShear]
  change a 0 * ((r) s * x) + -((r) s * x * a 1) = a 0 * x
  calc
    _ = ((a 0 - a 1) * (r) s) * x := by ring
    _ = _ := by rw [he]

/-- Coset representative for the diagonal quotient with the shear rescaled
so the triangular kernel has coordinate `x` independent of the diagonal. -/
def splitAbelOrbit (s : S) : P → LeftQuotient Z :=
  splitShearOrbit F ∘ Prod.map (fun x => (r) s * x) id

theorem continuous_splitAbelOrbit (s : S) : Continuous (splitAbelOrbit F s) :=
  (continuous_splitShearOrbit F).comp ((continuous_const_mul _).prodMap continuous_id)

theorem splitOrbitTest_abel (s : S) (u : C_c(↥N, ℂ)) (p : P) :
    splitOrbitTest F s.val u (splitAbelOrbit F s p) = splitAbelKernel F u (D s.val) p := by
  let g := (U) ((r) s * p.1)
  change u ((g * p.2.val)⁻¹ * (D s.val).val * (g * p.2.val)) =
    u (p.2.val⁻¹ * ((D s.val).val * (U) p.1) * p.2.val)
  rw [← splitShear_conjugate F s p.1, mul_inv_rev]
  simp only [g, mul_assoc]

private local instance : MeasurableSpace (Adeles F) := borel _
private local instance : BorelSpace (Adeles F) := ⟨rfl⟩

private theorem sFinite_compact {Y : Type} [TopologicalSpace Y] [MeasurableSpace Y] [CompactSpace Y]
    (ν : Measure Y) [IsFiniteMeasureOnCompacts ν] : SFinite ν := inferInstance

variable [LocallyCompactSpace (AdelicGL.determinantNormOne F 2)]
  [SecondCountableTopology (AdelicGL.determinantNormOne F 2)]
  [MeasurableSpace (AdelicGL.determinantNormOne F 2)] [BorelSpace (AdelicGL.determinantNormOne F 2)]
  {μN : Measure (AdelicGL.determinantNormOne F 2)} [IsHaarMeasure μN]
  (m : CommonCentralizerMeasures (adelicDeterminantNormOneRational F 2) (ordinaryDiagonal F) μN)
  (μA : Measure (Adeles F)) [IsAddHaarMeasure μA]
  (μK : Measure (↥(jordanCompact F))) [IsHaarMeasure μK]

private local instance : SecondCountableTopology (K) := TopologicalSpace.Subtype.secondCountableTopology (K : Set N)

omit [LocallyCompactSpace (N)] [SecondCountableTopology (N)] [BorelSpace (N)] [IsHaarMeasure μK] in
theorem map_principal_shear (t : Fˣ) [SFinite μK] :
    (μA.prod μK).map (Prod.map (fun x => (diagonalUnits F t).val * x) id) = μA.prod μK := by
  have : CompactSpace (AdeleQuotient F) := compactSpace_adeleQuotient F
  let e := ContinuousAddEquiv.mulLeft (diagonalUnits F t)
  have hs := addEquivAddHaarChar_smul_map μA e
  unfold e at hs
  rw [addEquivAddHaarChar_mulLeft_eq_full F, IdeleAbsoluteValue.full_diagonalUnits, Units.val_one,
    one_smul] at hs
  change (μA.prod μK).map (Prod.map e id) = μA.prod μK
  rw [← Measure.map_prod_map _ _ (show Measurable e from e.continuous.measurable) measurable_id, show μA.map e = μA from hs,Measure.map_id]

theorem splitOrbital_eq_abel_map : ∃ c : ℝ≥0, 0 < c ∧ ∀ s : S,
    m.orbital = c • (μA.prod μK).map (splitAbelOrbit F s) := by
  obtain ⟨c,hc,he⟩ := splitOrbital_eq_map F m μA μK
  refine ⟨c,hc,fun s => ?_⟩
  have : SFinite μK := sFinite_compact μK
  have ht : Measurable (fun x : A => (r) s * x) := (continuous_const_mul _).measurable
  rw [splitAbelOrbit, ← Measure.map_map (continuous_splitShearOrbit F).measurable
    (ht.prodMap measurable_id), map_principal_shear, he]

theorem splitOrbital_eq_abel : ∃ c : ℝ≥0, 0 < c ∧ ∀ (s : S) (u : C_c(↥N, ℂ))
    (w : LeftQuotient Z → ℂ), Continuous w →
    (∫ q, w q * splitOrbitTest F s.val u q ∂m.orbital) =
      (c : ℂ) * splitAbelTransform F μA μK u (fun _ p => w (splitAbelOrbit F s p)) (D s.val) := by
  obtain ⟨c,hc,he⟩ := splitOrbital_eq_abel_map F m μA μK
  refine ⟨c,hc,fun s u w hw => ?_⟩
  have h : Continuous (fun q => w q * splitOrbitTest F s.val u q) := hw.mul (continuous_splitOrbitTest F s.val u)
  rw [he s, integral_smul_nnreal_measure, integral_map (continuous_splitAbelOrbit F s).measurable.aemeasurable
    h.aestronglyMeasurable]
  simp only [splitAbelTransform, splitOrbitTest_abel, NNReal.smul_def, Complex.real_smul]

/-- A common multiple of the unweighted Abel transform gives all ordinary
regular split orbital integrals, for every compact test. -/
theorem splitOrbitIntegral_eq_abel : ∃ c : ℝ≥0, 0 < c ∧ ∀ (s : S) (u : C_c(↥N, ℂ)),
    splitOrbitIntegral F m.orbital u s =
      (c : ℂ) * splitAbelTransform F μA μK u (fun _ _ => 1) (D s.val) := by
  obtain ⟨c,hc,he⟩ := splitOrbital_eq_abel F m μA μK
  refine ⟨c,hc,fun s u => ?_⟩
  simpa only [one_mul, splitOrbitIntegral] using he s u (fun _ => 1) continuous_const

end Langlands.KazhdanPatterson.RankTwoMoments
