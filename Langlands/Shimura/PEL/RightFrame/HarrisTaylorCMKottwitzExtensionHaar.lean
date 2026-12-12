import Langlands.GroupScheme.Lie.AdjointDeterminantReductiveProof
import Langlands.Representation.Aubert.General.RationalReductiveUnimodularityProof
import Langlands.Representation.Unitary.CentralQuotientForm
import Langlands.Shimura.Unitary.HarrisNormOneCompactQuotient
import Langlands.Shimura.Unitary.KottwitzSplitChartTangentHaar
import Langlands.Shimura.Unitary.SimilitudeAffinePointTopology

/-! # Right invariance of Haar measure over the Frobenius extension -/

noncomputable section

open AlgebraicGeometry CategoryTheory MeasureTheory NumberField Topology
open Langlands.Aubert.General Langlands.Aubert.General.RationalPointFamily
open Langlands.Global Langlands.Global.LocalModularCharacter Langlands.GroupScheme
open Langlands.Shimura.AlgebraInvolution Langlands.Shimura.KottwitzUnramified
open scoped CategoryTheory.MonObj Langlands.Shimura.KottwitzLocal NNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.Shimura.KottwitzLocal

attribute [local instance] identityChartTopology identityChartTopologicalRing
  identityChartPointsTopology identityChartPointsTopologicalGroup

variable {E K A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field K] [NumberField K] [IsTotallyComplex K]
  [Algebra E K] [Algebra.IsQuadraticExtension E K] [Ring A] [Algebra K A] [Algebra E A]
  [IsScalarTower E K A] [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
  [Module.Finite ℚ A] {n p : ℕ} [Fact p.Prime] {D : CentralSimpleUnitaryData E K A n}
  {Φ : (E →+* ℝ) → (K →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)
  {c : UnramifiedChart D.toSecondKindInvolution (rationalPrimePlace p) n}
  {θ : ℂ →+* PadicAlgCl p} {nfun : (K →+* ℂ) → ℕ} {j : ℕ}
  (T : TestDatum.{0, 0, 0, 0} c θ nfun j)

private local instance (F : PadicField.{0} p) : CharZero F.Carrier :=
  Algebra.charZero_of_charZero (Padic p) F.Carrier

/-- Every left Haar measure on the similitude group over the Frobenius
extension in the test datum is right invariant. -/
abbrev ExtensionHaarRightInvariantStatement : Prop :=
  have := ‹Module.Finite ℚ A›;
  have := ‹IsScalarTower E K A›;
  letI := T.extension.localData.topology
  letI := T.extension.localData.valuativeRel
  letI := T.extension.localData.localField
  ∀ (mU : Measure T.ExtensionPoints) [mU.IsHaarMeasure], mU.IsMulRightInvariant

include C in
set_option maxHeartbeats 1500000 in
theorem extensionHaarRightInvariant : ExtensionHaarRightInvariantStatement T := by
  let := T.extension.localData.topology
  let := T.extension.localData.valuativeRel
  let := T.extension.localData.localField
  intro mU hmU
  let L := T.extension.field.Carrier
  let : IsTopologicalRing L := inferInstance
  let : IsTopologicalGroup T.ExtensionPoints :=
    inferInstanceAs (IsTopologicalGroup (D.rationalInvolution.Points L))
  let : T2Space L := T.extension.localData.fieldT2
  let : LocallyCompactSpace L := T.extension.localData.localField.toLocallyCompactSpace
  let : SecondCountableTopology L := Langlands.HarmonicAnalysis.GeneralLocalField.secondCountableTopology L
  let : T2Space T.ExtensionPoints := D.rationalInvolution.points_t2Space L
  let : LocallyCompactSpace T.ExtensionPoints := D.rationalInvolution.points_locallyCompactSpace L
  let : SecondCountableTopology T.ExtensionPoints := points_secondCountableTopology D.rationalInvolution L
  let : NontriviallyNormedField L := localFieldNormedField L
  let : CompleteSpace L := localFieldNormedField_completeSpace L
  let : ProperSpace L := localFieldNormedField_properSpace L
  let : IsUltrametricDist L := localFieldNormedField_isUltrametricDist L
  let G := D.rationalGroupScheme
  let S : CommAlgCat (CommRingCat.of ℚ) := CommAlgCat.of (CommRingCat.of ℚ) L
  let e : G.affinePoints S ≃ₜ* T.ExtensionPoints :=
    SchemeModel.affinePointsContinuousEquiv D.rationalBasis D.rationalInvolution L
  let : T2Space (G.affinePoints S) := e.toHomeomorph.isEmbedding.t2Space
  let : LocallyCompactSpace (G.affinePoints S) :=
    e.toHomeomorph.locallyCompactSpace_iff.mpr inferInstance
  let : SecondCountableTopology (G.affinePoints S) :=
    e.toHomeomorph.isEmbedding.secondCountableTopology
  let : MeasurableSpace (G.affinePoints S) := borel _
  let : BorelSpace (G.affinePoints S) := ⟨rfl⟩
  have hred := D.rationalGroupScheme_isConnectedReductive C
  have hdet := Lie.connectedReductiveAdjointDeterminant ℚ G hred
  have hle (g : G.affinePoints S) : Measure.modularCharacter g ≤ 1 := by
    apply modularCharacter_le_of_adjoint_ultrametric G hred.smooth g 1
    intro d _ _ A hA
    apply addEquivAddHaarChar_linearPi_eq_one_of_det A
    rw [hA]
    exact det_adjoint_eq_one_of_adjointDeterminantCharacter_eq_zero G hdet S g
  have hmod (g : G.affinePoints S) : Measure.modularCharacter g = 1 := by
    refine le_antisymm (hle g) ?_
    calc
      (1 : ℝ≥0) = Measure.modularCharacter (g * g⁻¹) := by rw [mul_inv_cancel, _root_.map_one]
      _ = Measure.modularCharacter g * Measure.modularCharacter g⁻¹ := map_mul _ _ _
      _ ≤ Measure.modularCharacter g * 1 := mul_le_mul_right (hle g⁻¹) _
      _ = Measure.modularCharacter g := mul_one _
  exact Langlands.Haar.isMulRightInvariant_of_modularCharacter_eq_one
    (fun g => (modularCharacter_continuousMulEquiv e.symm g).symm.trans (hmod (e.symm g))) mU

end Langlands.Shimura.KottwitzLocal
