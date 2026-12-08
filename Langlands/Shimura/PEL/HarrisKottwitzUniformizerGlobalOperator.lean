import Langlands.Geometry.EtaleFrobeniusCorrespondenceLefschetz
import Langlands.Shimura.PEL.HarrisKottwitzUniformizerLimitMaps

/-! # The λ-adic trace of the uniformizer-reduced correspondence -/

noncomputable section

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

open _root_.AlgebraicGeometry _root_.CategoryTheory _root_.CategoryTheory.Functor
  _root_.CategoryTheory.Limits Opposite
open Langlands.Geometry EtaleCohomologyAction EtaleDerivedSections EtaleInverseImage EtaleTorsorTrace
  EtaleDerivedGlobalPullback EtaleFrobeniusCorrespondenceLefschetz
open Langlands.Cohomology.PowerReductionRefinement
open Langlands.Global AdelicFunctoriality Langlands.Shimura.Coefficients
open scoped TensorProduct

universe wX wC wA wXB wCB wB

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 3000000
set_option maxRecDepth 4000

variable {K : Type} [Field K] [NumberField K] {p : FinitePlace ℚ}
variable (l : FinitePlacesAbove K p) {X : Scheme.{0}} {Γ : Type} [Group Γ] [Fintype Γ]
variable (P : Action X.Etale Γ) (hP : IsFiniteGeometricTorsor X P)
variable {π : CoefficientIntegers l.1}
variable {L : ℕᵒᵖ ⥤ ModuleSheaf X (HarrisCoefficientIntegers K p)}

local notation "A" => HarrisCoefficientIntegers K p
local notation "O" => CoefficientIntegers l.1
local notation "ev" => Pi.evalRingHom (fun j : FinitePlacesAbove K p => CoefficientIntegers j.1) l
local notation "Ext" => ModuleCat.extendScalars ev
local notation "I[" f "]" => inverseImage f A
local notation "J[" f "]" => inverseImage f O
local notation "U" => cmHarrisUniformizerReduction l π L
local notation "pos[" i "]" => op ((i).unop + 1)

variable {r : X ⟶ X} {c₂ : P.V.left ⟶ X}
variable (φ : L ⋙ inverseImage r (HarrisCoefficientIntegers K p) ⟶ L)
variable (v : L ⋙ inverseImage c₂ (HarrisCoefficientIntegers K p) ⟶
  L ⋙ inverseImage (proj P) (HarrisCoefficientIntegers K p))

private theorem uniformizerMap_id {Y : Scheme.{0}} (M : ℕᵒᵖ ⥤ ModuleSheaf Y A) (n : ℕᵒᵖ) :
    (cmHarrisUniformizerMap l π (𝟙 M)).app n = 𝟙 _ := by
  apply (cancel_epi (cmHarrisUniformizerProjection l π M n)).mp
  rw [projection_cmHarrisUniformizerMap, NatTrans.id_app, (sheafExtendScalars ev Y).map_id,
    Category.id_comp, Category.comp_id]

variable [HasDerivedCategory.{wXB} (ModuleSheaf X (CoefficientIntegers l.1))]
  [HasDerivedCategory.{wCB} (ModuleSheaf P.V.left (CoefficientIntegers l.1))]
  [HasDerivedCategory.{wB} (ModuleCat (CoefficientIntegers l.1))]

private theorem globalOperator_app_reduced (q : ℕ) (n : ℕᵒᵖ) :
    (globalOperator (𝒪 := O) P hP (Fj := r) (c₂' := c₂) (S := U) q
        (cmHarrisUniformizerPullbackCoefficient l r π φ)
        (cmHarrisUniformizerCorrespondenceCoefficient l π (proj P) c₂ v)).app n =
      cohomologyPullbackWithCoefficients r O q ((cmHarrisUniformizerPullbackCoefficient l r π φ).app n) ≫
        cohomologyPullbackWithCoefficients c₂ O q ((cmHarrisUniformizerPullbackCoefficient l c₂ π v).app n) ≫
        stageTrace P O hP q (π := proj P) rfl ((U).obj n)
          ((cmHarrisUniformizerTraceCoefficient l (proj P) π (𝟙 (L ⋙ I[proj P]))).app n) := by
  rw [globalOperator_app]
  simp only [cmHarrisUniformizerCorrespondenceCoefficient, cmHarrisUniformizerPullbackCoefficient,
    cmHarrisUniformizerTraceCoefficient, cohomologyPullbackWithCoefficients, stageTrace,
    inverseImageCongr_refl, Iso.refl_hom, NatTrans.id_app, Category.comp_id, NatTrans.comp_app,
    uniformizerMap_id, Category.id_comp, Category.assoc, Functor.map_comp]
  rw [(cohomology P.V.left O q).map_id, Category.id_comp]

variable [HasDerivedCategory.{wX} (ModuleSheaf X (HarrisCoefficientIntegers K p))]
  [HasDerivedCategory.{wC} (ModuleSheaf P.V.left (HarrisCoefficientIntegers K p))]
  [HasDerivedCategory.{wA} (ModuleCat (HarrisCoefficientIntegers K p))]
  [Etale r] [Etale c₂]

/-- In every degree the global correspondence on the original coefficient
system and on its uniformizer reductions has the same λ-adic trace. -/
theorem cmHarrisUniformizer_globalOperator_trace {m e : ℕ} (he : 0 < e)
    (hπ : Associated (m : O) (π ^ e))
    (hL : IsPowerCokernelSystem (m : A) L id) (q : ℕ) :
    letI := harrisCoefficientComponentAlgebra K p l
    lambdaTrace (FiniteCompletion K l.1) (globalOperator (𝒪 := A) P hP (S := L) q φ v) =
      lambdaTrace (FiniteCompletion K l.1)
        (globalOperator (𝒪 := O) P hP (S := U) q (cmHarrisUniformizerPullbackCoefficient l r π φ)
          (cmHarrisUniformizerCorrespondenceCoefficient l π (proj P) c₂ v)) := by
  let := harrisCoefficientComponentAlgebra K p l
  let T := globalOperator (𝒪 := A) P hP (S := L) q φ v
  let T' := globalOperator (𝒪 := O) P hP (S := U) q
    (cmHarrisUniformizerPullbackCoefficient l r π φ)
    (cmHarrisUniformizerCorrespondenceCoefficient l π (proj P) c₂ v)
  refine cmHarrisUniformizerCohomology_trace l L he hπ hL q T T' ?_
  intro i
  dsimp only [T, T']
  rw [globalOperator_app P hP q φ v, globalOperator_app_reduced, Functor.map_comp, Functor.map_comp]
  simp only [Category.assoc]
  have htr := cmHarrisUniformizerCohomologyStageMap_trace l π P hP (𝟙 (L ⋙ I[proj P])) i q
  simp only [NatTrans.id_app] at htr
  rw [htr,
    reassoc_of% (cmHarrisUniformizerCohomologyStageMap_pullback l c₂ π v i q),
    reassoc_of% (cmHarrisUniformizerCohomologyStageMap_pullback l r π φ i q)]

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
