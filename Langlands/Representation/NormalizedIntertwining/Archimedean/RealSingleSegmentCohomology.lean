import Langlands.Representation.NormalizedIntertwining.Archimedean.RealSingleSegmentInduction
import Langlands.Representation.RealReductive.Vogan.PairModuleDerivedExistence

/-! # Existence and character of the cohomology of a real segment line -/
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean
open Langlands.Archimedean Langlands.Archimedean.HarishChandraPair
open Langlands.RealReductive Langlands.GroupScheme.GeneralLinear Langlands.Automorphic
open Langlands.GeneralLinear Langlands.Geometric Langlands.Archimedean.Kostant
open Langlands.Algebra Langlands.Automorphic.ComplexPlaceParameter UniversalEnvelopingAlgebra
open VoganThetaParabolic JacquetTranslation
attribute [local instance 100] LieRing.ofAssociativeRing
open Langlands.LocalFactor.Archimedean
open Langlands.Classification.SegmentProductCuspidalEmbedding
namespace SingleTranslation
open private same_grade from Langlands.Representation.NormalizedIntertwining.Archimedean.RealSingleSegmentInduction
open private grade from Langlands.Representation.NormalizedIntertwining.Archimedean.RealSingleSegmentTranslation
open private lineCharacter from Langlands.Representation.NormalizedIntertwining.Archimedean.RealDiagonalLineCharacter
open private translationLeviUnit from Langlands.Representation.NormalizedIntertwining.Archimedean.RealSegmentTranslationLayerCharacter

variable (k : ℕ) (d : ComplexCharacterData)
local notation "r" => (k+1)
local notation "hr" => Nat.succ_pos k
local notation "B" => shape hr
local notation "c" => segmentDiagonal k 0 d
local notation "e" => mergedComplexLeviGrade r
local notation "σ" => mergedComplexLeviPairing r
local notation "hσ" => mergedComplexLeviPairing_involutive r
variable (Q : VoganThetaParabolic (glReal ((k+1)+(k+1))))
  (W : ModuleRep.{0,0,0} Q.parabolicPair) (j : ℕ)

/-- The cohomological induction exists and has the parameter given by the two
entries of the twisted differential minus the ambient half sum. -/
def RealSingleSegmentCohomology : Prop :=
  (∀ A, A ∈ Q.lie ↔ (glRealPairedLieMatrix σ hσ A).BlockTriangular (OrderDual.toDual ∘ e)) →
  (∀ A : Q.lie, glRealPairedLieMatrix σ hσ (Q.levi.complexInclusion (Q.projection A)) =
    blockDiagonalPart ℂ e (glRealPairedLieMatrix σ hσ A.val)) →
  Nonempty (W.Space ≃ₗ[ℂ] ℂ) → (∀ A x, W.lieAction A x = realFlagTrace B c σ hσ A.val • x) →
  ∃ X : ModuleRep.{0,0,0} (glReal (r+r)).harishChandraPair,
    IsCohomologicallyInducedFromTwist Q.coinductionMap Q.zuckermanMap j W X ∧
    HasSpecifiedInfinitesimalCharacter (glReal (r+r)) X.lieAction
      (realPairedNormalizedCharacter σ hσ (fun i => c (blockIndex B i) - rho (r+r) i))

theorem realSingleSegmentCohomology : RealSingleSegmentCohomology k d Q W j := by
  intro hQ hP hl hAct
  obtain ⟨C,f,hf⟩ := ModuleRep.rightAdjointExistence Q.coinductionMap W Q.coinductionMap_isGeometric
  obtain ⟨X,hX⟩ := derivedRightAdjointExistence Q.zuckermanMap j C Q.zuckermanMap_isGeometric
  have hInd : IsCohomologicallyInducedFromTwist Q.coinductionMap Q.zuckermanMap j W X := ⟨C,f,hf,hX⟩
  refine ⟨X,hInd,?_⟩
  have hgrade (i : Fin (r+r)) : e i = if blockIndex B i = 0 then 1 else -1 := by
    obtain ⟨⟨a, u⟩, rfl⟩ := (B).indexEquiv.surjective i
    change e ((B).index a u) = if blockIndex B ((B).index a u) = 0 then 1 else -1
    rw [blockIndex_index]
    exact grade hr a u
  have hg (i l : Fin (r+r)) : e i = e l ↔ blockIndex B i = blockIndex B l := by
    exact ⟨same_grade k i l,fun h => by rw [hgrade,hgrade,h]⟩
  have ho (i l : Fin (r+r)) : blockIndex B i < blockIndex B l → e l < e i := by
    rw [hgrade,hgrade]
    generalize blockIndex B i = a
    generalize blockIndex B l = u
    fin_cases a <;> fin_cases u <;> simp
  let α := realFlagLeviCharacter B c σ hσ e Q hP (same_grade k)
  have ha := realFlagLeviCharacter_diagonal B c σ hσ e Q hP (same_grade k) hQ
  have hW (A : Q.lie) (x : W.Space) : W.lieAction A x = α (Q.projection A) • x := by
    unfold α
    rw [realFlagLeviCharacter_projection,hAct]
  let E := blockRealLeviLieEquiv B σ hσ e Q hQ hP hg
  let H := LieEnvelopingEquiv.center (LieEnvelopingEquiv.enveloping E)
  let μ : ∀ i : Unit × Fin (B).length, Fin ((B).size i.2) → ℂ := fun i _ => c i.2
  obtain ⟨χ,hχ,hc⟩ := lineCharacter Q.levi.group (W.lieAction.comp Q.leviToLie) (blockRanks B Unit) E μ hl (by
    intro i l x
    change W.lieAction (Q.leviToLie (E (glBasis ℂ (blockRanks B Unit) ⟨i,l,l⟩))) x = c i.2 • x
    rw [hW,translationLeviUnit e σ hσ Q hQ hP B hg ⟨i,l⟩,ha,blockIndex_index])
  have he : χ = blockRealLeviCharacter σ hσ B e Q hQ hP hg μ := by
    ext z
    exact (congrArg χ (H.apply_symm_apply z)).symm.trans (AlgHom.congr_fun hc (H.symm z))
  rw [he] at hχ
  refine blockRealCohomologicalInfinitesimalCharacter σ hσ B e Q hQ hP hg ho μ j W X ?_ hχ hInd
  intro Y hY
  change Q.projection Y = 0 at hY
  ext x
  rw [hW,hY,map_zero,zero_smul,LinearMap.zero_apply]

#check RealSingleSegmentCohomology
end SingleTranslation
end Langlands.NormalizedIntertwining.Archimedean
