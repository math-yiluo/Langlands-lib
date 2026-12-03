import Langlands.Representation.GodementJacquet.SimpleAlgebra.IdempotentZetaHaarCoordinates
import Langlands.Representation.GodementJacquet.SimpleAlgebra.IdempotentZetaWeights
import Langlands.Representation.GodementJacquet.SimpleAlgebra.IdempotentZetaFourier

/-! # Upper-corner integration with the common spectral weight -/

noncomputable section

namespace Langlands.GodementJacquet.SimpleAlgebra

open MeasureTheory MeasureTheory.Measure Set _root_.Topology
open Langlands.HarmonicAnalysis Langlands.LocalField Langlands.CentralSimple
open Langlands.HarmonicAnalysis.UnitConjugation.IdempotentCentralizer
open Langlands.Automorphic.DivisionHeckeClass
open scoped NNReal

universe u

variable (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
variable {B : Type u} [Ring B] [Algebra F B] [FiniteDimensional F B]
variable [TopologicalSpace B] [IsModuleTopology F B] {e : B} (he : IsIdempotentElem e)

local notation "Levi" => Subalgebra.centralizer F (Set.singleton e)
local notation "Upper" => offDiagonalCorner F e
local notation "Lower" => offDiagonalCorner F (1 - e)
local notation "BlockUnits[" h "]" => (IsIdempotentElem.Corner h)ˣ × (IsIdempotentElem.Corner (IsIdempotentElem.one_sub h))ˣ
local notation "Blocks[" h "]" => IsIdempotentElem.Corner h × IsIdempotentElem.Corner (IsIdempotentElem.one_sub h)

variable [TopologicalSpace he.Corner] [IsModuleTopology F he.Corner]
variable [TopologicalSpace he.one_sub.Corner] [IsModuleTopology F he.one_sub.Corner]

omit [ValuativeRel F] [IsNonarchimedeanLocalField F] [FiniteDimensional F B] in
/-- The restriction of an ambient test to the diagonal and upper corners. -/
def zetaTriangularTest (Φ : SchwartzBruhat B) [T2Space B] [T2Space he.Corner]
    [T2Space he.one_sub.Corner] : SchwartzBruhat (Blocks[he] × Upper) :=
  let L := diagonalCornerHomeomorph F he
  let E := parabolicFourierHomeomorph F he
  let T (p : Blocks[he] × Upper) := E ((L p.1, p.2), 0)
  let I (x : B) : Blocks[he] × Upper := (L.symm (E.symm x).1.1, (E.symm x).1.2)
  Φ.compLeftInverse T I
    (E.continuous.comp (((L.continuous.comp continuous_fst).prodMk continuous_snd).prodMk continuous_const))
    (((L.symm.continuous.comp (continuous_fst.comp continuous_fst)).prodMk
      (continuous_snd.comp continuous_fst)).comp E.symm.continuous)
    (fun p => by simp only [I, T, E.symm_apply_apply, L.symm_apply_apply])

omit [ValuativeRel F] [IsNonarchimedeanLocalField F] [FiniteDimensional F B] in
@[simp] theorem zetaTriangularTest_apply (Φ : SchwartzBruhat B) [T2Space B] [T2Space he.Corner]
    [T2Space he.one_sub.Corner] (a : Blocks[he]) (z : Upper) :
    zetaTriangularTest F he Φ (a, z) = (Φ : B → ℂ) ((diagonalCornerEquiv F he a).val + z.val) :=
  congrArg Φ (add_zero _)

omit [ValuativeRel F] [IsNonarchimedeanLocalField F] [FiniteDimensional F B] in
/-- The upper integral of the restriction is the parabolic marginal in diagonal coordinates. -/
theorem integral_zetaTriangularTest (Φ : SchwartzBruhat B) [T2Space B] [T2Space he.Corner]
    [T2Space he.one_sub.Corner] [MeasurableSpace B] (ν : Measure Upper)
    [IsFiniteMeasureOnCompacts ν] [OpensMeasurableSpace Upper] (a : Blocks[he]) :
    (∫ z, zetaTriangularTest F he Φ (a, z) ∂ν) =
      parabolicConstantTerm F he ν Φ (diagonalCornerEquiv F he a) := by
  simp only [zetaTriangularTest_apply, parabolicConstantTerm_apply]

section UpperChange

variable [IsTopologicalRing B] [MeasurableSpace (he.Corner)ˣ] [BorelSpace (he.Corner)ˣ]
variable [MeasurableSpace (he.one_sub.Corner)ˣ] [BorelSpace (he.one_sub.Corner)ˣ]
variable [Algebra.IsCentral F B] [IsSimpleRing B]
variable [Algebra.IsCentral F he.Corner] [IsSimpleRing he.Corner]
variable [Algebra.IsCentral F he.one_sub.Corner] [IsSimpleRing he.one_sub.Corner]

/-- In the forward chart the raw upper coordinate is multiplied on the left by the Levi
unit. In the dual chart it is multiplied on the right. -/
def zetaUpperChange (dual : Bool) (x : BlockUnits[he]) : Upper ≃ₗ[F] Upper :=
  let m := diagonalCornerUnitsEquiv F he x
  if dual then upperCornerMulEquiv F 1 m else upperCornerMulEquiv F m 1

/-- The raw norm weight is the ambient shifted norm power times the half-modulus,
with the Levi element inverted in the dual inducing representation. -/
def zetaRawWeight (dual : Bool) (s : ℂ) (x : BlockUnits[he]) : ℂ :=
  let m := diagonalCornerUnitsEquiv F he x
  parabolicHalfModulus F he (zetaParabolicPoint F he (if dual then m⁻¹ else m) 0) *
    ((reducedNormAbs (F := F) x.1 * reducedNormAbs (F := F) x.2 : ℝ) : ℂ) ^
      (s + simpleZetaShift (reducedDegree F B))

/-- After taking the Jacobian into account, the norm weight splits across the two
corners with their own degree shifts. -/
def zetaShiftedCornerWeight (s : ℂ) (x : BlockUnits[he]) : ℂ :=
  (reducedNormAbs (F := F) x.1 : ℂ) ^ (s + simpleZetaShift (reducedDegree F he.Corner)) *
    (reducedNormAbs (F := F) x.2 : ℂ) ^ (s + simpleZetaShift (reducedDegree F he.one_sub.Corner))

private def upperDensity (dual : Bool) (x : BlockUnits[he]) : ℝ≥0 :=
  let m := diagonalCornerUnitsEquiv F he x
  (if dual then upperCornerJacobian F 1 m else upperCornerJacobian F m 1)⁻¹

omit [ValuativeRel F] [IsNonarchimedeanLocalField F] [FiniteDimensional F B]
  [MeasurableSpace (he.Corner)ˣ] [BorelSpace (he.Corner)ˣ]
  [MeasurableSpace (he.one_sub.Corner)ˣ] [BorelSpace (he.one_sub.Corner)ˣ]
  [Algebra.IsCentral F B] [IsSimpleRing B] [Algebra.IsCentral F he.Corner] [IsSimpleRing he.Corner]
  [Algebra.IsCentral F he.one_sub.Corner] [IsSimpleRing he.one_sub.Corner] in
private theorem continuous_zetaUpperChange (dual : Bool) :
    Continuous (fun p : BlockUnits[he] × Upper => zetaUpperChange F he dual p.1 p.2) := by
  let E := diagonalCornerUnitsHomeomorph F he
  have hm : Continuous fun x : BlockUnits[he] × Upper => (E x.1).val.val :=
    continuous_subtype_val.comp (Units.continuous_val.comp (E.continuous.comp continuous_fst))
  have hz : Continuous fun x : BlockUnits[he] × Upper => x.2.val :=
    continuous_subtype_val.comp continuous_snd
  apply Continuous.subtype_mk
  cases dual
  · change Continuous fun x : BlockUnits[he] × Upper => (E x.1).val.val * x.2.val * 1
    exact (hm.mul hz).congr (fun x => (mul_one ((E x.1).val.val * x.2.val)).symm)
  · change Continuous fun x : BlockUnits[he] × Upper => 1 * x.2.val * (E x.1).val.val
    exact (hz.mul hm).congr (fun x => congrArg (fun a : B => a * (E x.1).val.val) (one_mul x.2.val).symm)

omit [TopologicalSpace B] [IsModuleTopology F B] [IsTopologicalRing B]
  [MeasurableSpace (he.Corner)ˣ] [BorelSpace (he.Corner)ˣ]
  [MeasurableSpace (he.one_sub.Corner)ˣ] [BorelSpace (he.one_sub.Corner)ˣ] in
private theorem continuous_upperDensity (dual : Bool) : Continuous (upperDensity F he dual) := by
  let a (x : BlockUnits[he]) := reducedNormAbs (F := F) x.1
  let d (x : BlockUnits[he]) := reducedNormAbs (F := F) x.2
  have ha : Continuous a := (continuous_reducedNormAbs F).comp continuous_fst
  have hd : Continuous d := (continuous_reducedNormAbs F).comp continuous_snd
  have hL (x : BlockUnits[he]) :
      (upperCornerJacobian F (diagonalCornerUnitsEquiv F he x) 1 : ℝ) =
        a x ^ reducedDegree F he.one_sub.Corner := by
    rw [upperCornerJacobian_eq F he, MulEquiv.symm_apply_apply, map_one]
    simp [a]
  have hR (x : BlockUnits[he]) :
      (upperCornerJacobian F 1 (diagonalCornerUnitsEquiv F he x) : ℝ) =
        d x ^ reducedDegree F he.Corner := by
    rw [upperCornerJacobian_eq F he, MulEquiv.symm_apply_apply, map_one]
    simp [d]
  apply continuous_induced_rng.2
  change Continuous (fun x => (upperDensity F he dual x : ℝ))
  cases dual
  · have H := (ha.pow (reducedDegree F he.one_sub.Corner)).inv₀ (fun x =>
      (pow_pos (reducedNormAbs_pos (F := F) x.1) _).ne')
    refine H.congr fun x => ?_
    change (a x ^ reducedDegree F he.one_sub.Corner)⁻¹ =
      (((upperCornerJacobian F (diagonalCornerUnitsEquiv F he x) 1)⁻¹ : ℝ≥0) : ℝ)
    rw [NNReal.coe_inv, hL]
  · have H := (hd.pow (reducedDegree F he.Corner)).inv₀ (fun x =>
      (pow_pos (reducedNormAbs_pos (F := F) x.2) _).ne')
    refine H.congr fun x => ?_
    change (d x ^ reducedDegree F he.Corner)⁻¹ =
      (((upperCornerJacobian F 1 (diagonalCornerUnitsEquiv F he x))⁻¹ : ℝ≥0) : ℝ)
    rw [NNReal.coe_inv, hR]

omit [TopologicalSpace he.Corner] [IsModuleTopology F he.Corner]
  [TopologicalSpace he.one_sub.Corner] [IsModuleTopology F he.one_sub.Corner]
  [MeasurableSpace (he.Corner)ˣ] [BorelSpace (he.Corner)ˣ]
  [MeasurableSpace (he.one_sub.Corner)ˣ] [BorelSpace (he.one_sub.Corner)ˣ]
  [Algebra.IsCentral F B] [IsSimpleRing B] [Algebra.IsCentral F he.Corner] [IsSimpleRing he.Corner]
  [Algebra.IsCentral F he.one_sub.Corner] [IsSimpleRing he.one_sub.Corner] in
/-- The half-modulus in a parabolic chart depends only on the diagonal unit. -/
theorem parabolicHalfModulus_zetaParabolicPoint_eq_zero (m : Leviˣ) (z : Upper) :
    parabolicHalfModulus F he (zetaParabolicPoint F he m z) =
      parabolicHalfModulus F he (zetaParabolicPoint F he m 0) := by
  apply Units.ext
  exact (parabolicHalfModulus_zetaParabolicPoint F he m z).trans
    (parabolicHalfModulus_zetaParabolicPoint F he m 0).symm

omit [MeasurableSpace (he.Corner)ˣ] [BorelSpace (he.Corner)ˣ]
  [MeasurableSpace (he.one_sub.Corner)ˣ] [BorelSpace (he.one_sub.Corner)ˣ] in
private theorem continuous_zetaRawWeight (dual : Bool) (s : ℂ) :
    Continuous (zetaRawWeight F he dual s) := by
  let : IsTopologicalRing he.Corner := IsModuleTopology.isTopologicalRing F he.Corner
  let : IsTopologicalRing he.one_sub.Corner := IsModuleTopology.isTopologicalRing F he.one_sub.Corner
  let E := diagonalCornerUnitsEquiv F he
  let a (x : BlockUnits[he]) := reducedNormAbs (F := F) x.1
  let d (x : BlockUnits[he]) := reducedNormAbs (F := F) x.2
  let l (x : BlockUnits[he]) := a x ^ reducedDegree F he.one_sub.Corner
  let r (x : BlockUnits[he]) := d x ^ reducedDegree F he.Corner
  have ha : Continuous a := (continuous_reducedNormAbs F).comp continuous_fst
  have hd : Continuous d := (continuous_reducedNormAbs F).comp continuous_snd
  have hl : Continuous l := ha.pow _
  have hr : Continuous r := hd.pow _
  have hp (x : BlockUnits[he]) : 0 < a x * d x :=
    mul_pos (reducedNormAbs_pos (F := F) x.1) (reducedNormAbs_pos (F := F) x.2)
  have hW : Continuous fun x : BlockUnits[he] => ((a x * d x : ℝ) : ℂ) ^
      (s + simpleZetaShift (reducedDegree F B)) :=
    (Complex.continuous_ofReal.comp (ha.mul hd)).cpow continuous_const (fun x => Or.inl (hp x))
  have hL (x : BlockUnits[he]) : (upperCornerJacobian F (E x) (E x)⁻¹ : ℝ) = l x / r x := by
    rw [upperCornerJacobian_eq F he, map_inv, MulEquiv.symm_apply_apply, Prod.snd_inv,
      map_inv, inv_pow, div_eq_mul_inv]
  have hR (x : BlockUnits[he]) : (upperCornerJacobian F (E x)⁻¹ (E x) : ℝ) = r x / l x := by
    rw [upperCornerJacobian_eq F he, map_inv, MulEquiv.symm_apply_apply, Prod.fst_inv,
      map_inv, inv_pow, div_eq_mul_inv]
    exact mul_comm _ _
  dsimp only [E] at hL hR
  cases dual
  · apply (Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp (hl.div hr (fun x =>
        (pow_pos (reducedNormAbs_pos (F := F) x.2) _).ne')))).mul hW |>.congr
    intro x
    simp only [zetaRawWeight, Bool.false_eq_true, ite_false, parabolicHalfModulus_zetaParabolicPoint, Real.coe_sqrt, hL]
    rfl
  · apply (Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp (hr.div hl (fun x =>
        (pow_pos (reducedNormAbs_pos (F := F) x.1) _).ne')))).mul hW |>.congr
    intro x
    simp only [zetaRawWeight, ite_true, parabolicHalfModulus_zetaParabolicPoint, inv_inv, Real.coe_sqrt, hR]
    rfl

/-- The upper-corner substitution transfers absolute integrability and the integral
with the raw Iwasawa weight to the same integrand with the split shifted norm weight. -/
theorem integrable_integral_zetaUpperChange [MeasurableSpace B] [BorelSpace B] {X : Type*} [MeasurableSpace X] (μX : Measure X)
    (μD : Measure BlockUnits[he]) [SFinite μD]
    (ν : Measure Upper) [SFinite ν] [ν.IsAddHaarMeasure]
    (dual : Bool) (s : ℂ)
    (hn : reducedDegree F B = reducedDegree F he.Corner + reducedDegree F he.one_sub.Corner)
    (H : X × (BlockUnits[he] × Upper) → ℂ) (hH : Measurable H) :
    let ρ := μX.prod (μD.prod ν)
    let raw := fun x : X × (BlockUnits[he] × Upper) =>
      H (x.1, (x.2.1, zetaUpperChange F he dual x.2.1 x.2.2)) * zetaRawWeight F he dual s x.2.1
    let normalized := fun x : X × (BlockUnits[he] × Upper) => H x * zetaShiftedCornerWeight F he s x.2.1
    (Integrable raw ρ ↔ Integrable normalized ρ) ∧ (∫ x, raw x ∂ρ) = ∫ x, normalized x ∂ρ := by
  let : SecondCountableTopology he.Corner := secondCountableTopology_of_finiteDimensional F he.Corner
  let : SecondCountableTopology he.one_sub.Corner := secondCountableTopology_of_finiteDimensional F he.one_sub.Corner
  let : IsTopologicalRing he.Corner := IsModuleTopology.isTopologicalRing F he.Corner
  let : IsTopologicalRing he.one_sub.Corner := IsModuleTopology.isTopologicalRing F he.one_sub.Corner
  let : SecondCountableTopology (he.Corner)ˣ :=
    (BaseChange.finiteAlgebra_isOpenEmbedding_unitsVal (F := F) (A := he.Corner)).isEmbedding.secondCountableTopology
  let : SecondCountableTopology (he.one_sub.Corner)ˣ :=
    (BaseChange.finiteAlgebra_isOpenEmbedding_unitsVal (F := F) (A := he.one_sub.Corner)).isEmbedding.secondCountableTopology
  let : SecondCountableTopology Upper := secondCountableTopology_of_finiteDimensional F Upper
  let w := upperDensity F he dual
  let T := zetaUpperChange F he dual
  let f (x : X × (BlockUnits[he] × Upper)) := H x * zetaRawWeight F he dual s x.2.1
  have hF : Measurable f := hH.mul ((continuous_zetaRawWeight F he dual s).measurable.comp
    (measurable_fst.comp measurable_snd))
  have hT : Measurable fun p : BlockUnits[he] × Upper => T p.1 p.2 :=
    (continuous_zetaUpperChange F he dual).measurable
  have hmap (x : BlockUnits[he]) : ν.map (T x) = w x • ν := by
    rw [map_linearEquiv_addHaar]
    cases dual <;> rfl
  have h := integrable_integral_prodFiber μX μD ν (fun x => T x) hT w
    (continuous_upperDensity F he dual).measurable hmap f hF
  have he : (fun x : X × (BlockUnits[he] × Upper) => (w x.2.1 : ℝ) • f x) =
      fun x => H x * zetaShiftedCornerWeight F he s x.2.1 := by
    funext x
    let m := diagonalCornerUnitsEquiv F he x.2.1
    have H₀ := idempotentZetaWeights F he m 0 s hn
    have hx : (diagonalCornerUnitsEquiv F he).symm m = x.2.1 := MulEquiv.symm_apply_apply _ _
    dsimp only at H₀
    rw [hx, neg_zero] at H₀
    have hW : (w x.2.1 : ℝ) • zetaRawWeight F he dual s x.2.1 = zetaShiftedCornerWeight F he s x.2.1 := by
      cases dual
      · exact H₀.1
      · exact H₀.2
    rw [← hW]
    simp only [f, Complex.real_smul]
    ring
  rw [he] at h
  exact h

end UpperChange

end Langlands.GodementJacquet.SimpleAlgebra
