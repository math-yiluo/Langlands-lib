import Langlands.Shimura.Unitary.HarrisUnitaryArchimedeanTopology
import Langlands.Shimura.Unitary.HarrisUnitaryLocalProductTest
import Langlands.Global.AdelicHaarUnimodularityProof
import Langlands.TraceFormula.AdelicHaarNormalization
import Langlands.Analysis.Local.CompactFactorizationHaar

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 4096
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 2400000

open MeasureTheory NumberField
open Langlands.QuotientIntegration Langlands.TraceFormula
open scoped CompactlySupported TensorProduct

namespace Langlands.Shimura.HarrisClozel
open Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.GroupScheme
open Langlands.Shimura.AlgebraInvolution Langlands.Shimura.ClozelRealPlace
open scoped CategoryTheory.MonObj
open scoped Classical

section Local
open _root_.AlgebraicGeometry
variable (K : Type) [Field K] [NumberField K]
  (G : GroupScheme (Spec (CommRingCat.of K))) [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]

/-- The standard choice of Haar measure on a local point group. -/
def localPointHaar (v : Place K) : Measure (PlaceGroupPoints K G v) := Measure.haar

theorem localPointHaar_isHaar (v : Place K) : (localPointHaar K G v).IsHaarMeasure := by
  unfold localPointHaar
  infer_instance

/-- Split off one place from the adeles and project right invariance onto it. -/
theorem localPointHaar_rightInvariant (hG : IsConnectedReductive G) (v : Place K) :
    (localPointHaar K G v).IsMulRightInvariant := by
  let _ : (Measure.haar : Measure (AdelicGroupPoints K G)).IsMulRightInvariant :=
    adelicHaarUnimodularity.2 K G hG
  let T : Finset (Place K) := {v}
  let j : T := ⟨v, Finset.mem_singleton_self v⟩
  let _ : ∀ i, (localPointHaar K G i).IsHaarMeasure := localPointHaar_isHaar K G
  have h := (splitProductMeasure_rightInvariant_factors K G T T.equivFin.symm
    (fun k => localPointHaar K G (T.equivFin.symm k)) Measure.haar).1 (T.equivFin j)
  rw [Equiv.symm_apply_apply] at h
  exact h

/-- Transfer unimodularity from a local group to any of its topological group charts. -/
theorem localPointHaar_chart_rightInvariant (hG : IsConnectedReductive G) (v : Place K)
    {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [MeasurableSpace H]
    [BorelSpace H] (e : PlaceGroupPoints K G v ≃ₜ* H) (μ₀ : Measure H) [μ₀.IsHaarMeasure] :
    μ₀.IsMulRightInvariant := by
  let _ := localPointHaar_isHaar K G v
  let _ := localPointHaar_rightInvariant K G hG v
  exact isMulRightInvariant_of_continuousMulEquiv e.symm (localPointHaar K G v) μ₀

end Local

attribute [local instance] complexGroup_borelSpace subgroupBorelSpace' subgroupSecondCountable'
private local instance {n : ℕ} : SecondCountableTopology (ComplexGroup n) := by
  let _ : SecondCountableTopology (MatrixAlgebra n) :=
    inferInstanceAs (SecondCountableTopology (Unit → Fin n → Fin n → ℂ))
  let _ : SecondCountableTopology (MatrixAlgebra n)ᵐᵒᵖ :=
    MulOpposite.opHomeomorph.symm.secondCountableTopology
  exact Units.isEmbedding_embedProduct.secondCountableTopology

/-- The definite factor is compact, so every Haar measure on it is right invariant. -/
theorem definite_rightInvariant {n : ℕ} (ν : Measure (compactInvolution n).unitary)
    [ν.IsHaarMeasure] : ν.IsMulRightInvariant := by
  let _ : CompactSpace (compactInvolution n).unitary := compactSpace_harrisDefiniteFactor
  exact Langlands.CompactFactorization.isMulRightInvariant_of_compactSpace ν

variable {E F A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [Algebra.IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

set_option hygiene false in
local notation "G₀" => D.rationalUnitaryGroupScheme
set_option hygiene false in
local notation "Kc" => harrisFactorComplement n (I := E →+* ℝ) C.distinguished

private local instance : Fintype (E →+* ℝ) := Fintype.ofFinite _

include C in
/-- Transfer the local unitary measure to the product of the distinguished factor
and its compact complement, then project right invariance onto the first factor. -/
theorem distinguished_rightInvariant (hG₀ : IsConnectedReductive G₀)
    (μ₀ : Measure (noncompactInvolution n).unitary) [μ₀.IsHaarMeasure] : μ₀.IsMulRightInvariant := by
  let _ : LocallyCompactSpace (noncompactInvolution n).unitary := locallyCompactSpace_harrisUnitaryGroup
  let _ : CompactSpace Kc := compactSpace_harrisFactorComplement
  let _ : MeasurableSpace Kc := borel _
  let _ : BorelSpace Kc := ⟨rfl⟩
  let _ : SecondCountableTopology Kc :=
    (harrisCompactCoordinates (n := n) (d := C.distinguished)).toHomeomorph.secondCountableTopology
  let ν : Measure Kc := Measure.haar
  let _ : ν.IsHaarMeasure := by unfold ν; infer_instance
  let v : Place ℚ := .inl Rat.infinitePlace
  let e := (harrisUnitaryProductEquiv (n := n) (d := C.distinguished)).trans
    (D.unitaryArchimedeanChartContinuousEquiv C).symm
  let _ : (μ₀.prod ν).IsMulRightInvariant :=
    localPointHaar_chart_rightInvariant ℚ G₀ hG₀ v e.symm _
  exact isMulRightInvariant_fst_of_prod μ₀ ν Set.univ MeasurableSet.univ (NeZero.ne _)
    isCompact_univ.measure_lt_top.ne

end Langlands.Shimura.HarrisClozel
