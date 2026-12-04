import Langlands.AlgebraicGeometry.PointTopology.AffineChartWeilRestrictionTensorTopology
import Langlands.AlgebraicGeometry.PointTopology.SmoothRealPointsLocallyConnected
import Langlands.Shimura.Unitary.GroupSchemeSmoothProof
import Langlands.Shimura.Unitary.RealSplitting
import Langlands.Shimura.Unitary.SimilitudeRingPointTopology
import Langlands.Shimura.Unitary.Adelic
import Langlands.Shimura.Unitary.RationalGroupScheme
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-! # Local connectedness of the Harris archimedean domain -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

open CategoryTheory CategoryTheory.Limits Topology NumberField
open _root_.Algebra (IsQuadraticExtension)
open _root_.AlgebraicGeometry
open scoped TensorProduct
open Langlands.AlgebraicGeometry.PointTopology

namespace Langlands.Shimura.CentralSimpleUnitaryData

variable {E K A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field K] [NumberField K] [IsTotallyComplex K]
  [Algebra E K] [IsQuadraticExtension E K] [Ring A] [Algebra K A] [Algebra E A]
  [IsScalarTower E K A] [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
  {n : ℕ} (D : CentralSimpleUnitaryData E K A n)
  {Φ : (E →+* ℝ) → (K →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

set_option quotPrecheck false
set_option hygiene false in
local notation "σ" => D.toSecondKindInvolution.rationalInvolution
set_option hygiene false in
local notation "G" => D.rationalGroupScheme.X
set_option hygiene false in
local notation "Greal" => ringBaseChange ℚ ℝ G
local instance : TopologicalSpace (ℝ ⊗[ℚ] A) := moduleTopology ℝ (ℝ ⊗[ℚ] A)

omit [IsScalarTower E K A] in
include C in
private theorem locallyConnectedSpace_realPoints : LocallyConnectedSpace ((σ).Points ℝ) := by
  have : Smooth (G).hom := D.rationalGroupSchemeSmooth C
  have : Smooth (Greal).hom :=
    inferInstanceAs (Smooth (pullback.snd (G).hom (Spec.algebraMap ℚ ℝ)))
  let _ : TopologicalSpace (RingPoint ℚ G ℝ) := schemePointTopology ℚ G ℝ
  let _ : TopologicalSpace (RingPoint ℝ Greal ℝ) := schemePointTopology ℝ Greal ℝ
  have : LocallyConnectedSpace (RingPoint ℝ Greal ℝ) := locallyConnectedSpace_smoothRealPoints Greal
  let e := ((σ).similitudeSchemePointHomeomorph (S := ℝ) D.rationalBasis).symm.trans
    (schemePointBaseChangeHomeomorph ℚ ℝ ℝ G)
  exact e.isOpenEmbedding.locallyConnectedSpace

open scoped Classical in
/-- The real-place signature charts identify the actual real group homeomorphically
with the corrected archimedean matrix group. -/
def realArchimedeanHomeomorph [Module.Finite ℚ A] :
    (σ).Points ℝ ≃ₜ (harrisArchimedeanInvolution n (E →+* ℝ) C.distinguished).similitudes := by
  classical
  have : Module.Finite E A := Module.Finite.of_restrictScalars_finite ℚ E A
  have : IsTopologicalAddGroup (ℝ ⊗[ℚ] A) := IsModuleTopology.isTopologicalAddGroup ℝ (ℝ ⊗[ℚ] A)
  let b := Module.finBasis E A
  let e := C.realMatrixEquiv b
  let M := (E →+* ℝ) → Matrix (Fin n) (Fin n) ℂ
  have he : Continuous e := IsModuleTopology.continuous_of_linearMap e.toLinearMap
  have he' : Continuous e.symm := e.symm.toLinearMap.continuous_of_finiteDimensional
  refine ⟨(C.realSimilitudesEquiv b).toEquiv, ?_, ?_⟩
  · apply Continuous.subtype_mk
    exact ((he.units_map e.toMonoidHom).comp (continuous_fst.comp continuous_subtype_val)).prodMk
      (continuous_snd.comp continuous_subtype_val)
  · apply Continuous.subtype_mk
    exact ((he'.units_map e.symm.toMonoidHom).comp (continuous_fst.comp continuous_subtype_val)).prodMk
      (continuous_snd.comp continuous_subtype_val)

omit [IsScalarTower E K A] in
open scoped Classical in
/-- The corrected Harris domain is locally connected in its actual homogeneous
quotient topology. -/
theorem locallyConnectedSpace_harrisDomain [Module.Finite ℚ A] : LocallyConnectedSpace C.Domain := by
  classical
  have := locallyConnectedSpace_realPoints D C
  have : LocallyConnectedSpace (harrisArchimedeanInvolution n (E →+* ℝ) C.distinguished).similitudes :=
    (realArchimedeanHomeomorph D C).symm.isOpenEmbedding.locallyConnectedSpace
  change LocallyConnectedSpace ((harrisDomainHom n (E →+* ℝ) C.distinguished).Domain)
  exact isQuotientMap_quotient_mk'.isCoinducing.locallyConnectedSpace

end Langlands.Shimura.CentralSimpleUnitaryData
