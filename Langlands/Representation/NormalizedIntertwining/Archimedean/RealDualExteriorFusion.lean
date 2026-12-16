import Langlands.Representation.NormalizedIntertwining.Archimedean.RealDualExteriorPartial
import Langlands.Representation.NormalizedIntertwining.Archimedean.RealDualExteriorReverseFusion
import Langlands.Representation.NormalizedIntertwining.Archimedean.RealSingleSegmentHead
import Mathlib.RingTheory.Flat.Basic

/-! # Fusion for the centered exterior translation -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace Langlands.NormalizedIntertwining.Archimedean.SingleTranslation
open Langlands.Archimedean Langlands.Archimedean.HarishChandraPair
open Langlands.RealReductive Langlands.GeneralLinear Langlands.LocalFactor.Archimedean
open HighestStep UniversalEnvelopingAlgebra
open private bottomFusionLengths bottomFusionRank from Langlands.Representation.NormalizedIntertwining.Archimedean.CenteredSegmentBottomFusion
open private topFusionLengths topFusionRank from Langlands.Representation.NormalizedIntertwining.Archimedean.CenteredSegmentTopFusion
open private simpleBlock from Langlands.Representation.NormalizedIntertwining.Archimedean.RealSingleSegmentHead
attribute [local instance 100] LieRing.ofAssociativeRing

section
variable {N k : ℕ} (hn : (k+1+1)*2 = N) (d : ComplexCharacterData)
  (δ δ' : Block ℝ 2) (I I' : Block ℝ ((k+1)*2)) (J X : Block ℝ N)
  (hδ : δ.IsIrreducibleAdmissible ∧ ∃ t, IsDiscreteSeriesBlock realParameterSystem δ t)
  (hδ' : δ'.IsIrreducibleAdmissible ∧ ∃ t, IsDiscreteSeriesBlock realParameterSystem δ' t)
  (hI : IsSegmentQuotient I δ k (by decide) rfl (-(k : ℝ)/2))
  (hI' : IsSegmentQuotient I' δ' k (by decide) rfl (-(k : ℝ)/2))
  (hJ : IsSegmentQuotient J δ (k+1) (by decide) hn (-((k+1 : ℕ) : ℝ)/2))
  (hX : IsSegmentQuotient X δ' (k+1) (by decide) hn (-((k+1 : ℕ) : ℝ)/2))
  (hd : 0 < d.weight) (eδ : ExteriorStepEntry 0 d δ δ') (eI : ExteriorStepEntry k d I I')
include hδ hδ' hI hI' hJ hX hd eδ eI
local notation "B" => repeatedShape (k+1) 2 (by decide) hn
local notation "ρ" => ((fun _ => δ) : Blocks ℝ B)
local notation "s" => descendingShift (k+1)
local notation "χ" => dualExteriorCharacter (centeredPairParameter N (k+1) d)
local notation "H" => dualExteriorTensor X (k+1+1) (1/2)
local notation "D" => realInducedPairModule ρ s
local notation "R" => realInducedPairModule (permutedBlocks Fin.revPerm ρ) (permutedParameter Fin.revPerm s)

private theorem topSide (hc : HasSpecifiedInfinitesimalCharacter (glReal N) (ModuleRep.lieAction D) χ) :
    ∃ (U Y : ModuleRep.{0,0,0} (glReal N).harishChandraPair)
      (p : U.Space →ₗ[ℂ] ModuleRep.Space H) (u : ModuleRep.Space D →ₗ[ℂ] Y.Space),
      U.Intertwines H p ∧ Function.Surjective p ∧ ModuleRep.Intertwines D Y u ∧
      Function.Surjective u ∧ RealSegmentCentralProjection χ Y U := by
  have hr := (topFusionRank 1 k).symm.trans hn
  cases hr
  let π := segmentTopFusionBlocks δ I
  let π' := segmentTopFusionBlocks δ' I'
  let t := segmentTopFusionParameter k
  let F := shiftedWedgePair (∑ i : Fin 2, (topFusionLengths k i + 1)*2) (k+1+1) (1/2)
  obtain ⟨u,su⟩ := (realDualExteriorRefinement k δ I hδ.1 hI).1
  obtain ⟨q,sq⟩ := centeredSegmentTopFusion.1 1 k δ I J hδ hI hJ
  obtain ⟨p,sp⟩ := centeredSegmentTopFusion.1 1 k δ' I' X hδ' hI' hX
  have hu := (realInducedPairModule_intertwines _ _ π t u.val).mpr u.property
  have hp : (realInducedPairModule π' t).Intertwines (realBlockPairModule X) p.val := by
    obtain ⟨hk,hl⟩ := mem_coefficientIntertwiners.mp p.property
    exact ⟨fun _ _ => hk _ _,fun _ _ => hl _ _⟩
  have : Nontrivial J.KFinite := hJ.1.1.1
  refine ⟨realInducedTensorModule π' t F,realInducedPairModule π t,p.val.rTensor F.Space,u.val,
    ModuleRep.tensorProduct_intertwines hp,LinearMap.rTensor_surjective _ sp,hu,su,?_⟩
  refine realDualExteriorPartial π π' t (0 : Fin 2) (1 : Fin 2) d (topFusionRank 1 k)
    rfl (show (0 : Fin 2) ≠ 1 by decide) hd ?_ rfl eδ eI sq.nontrivial ?_
  · change ((((k+1 : ℕ) : ℝ)/2 : ℝ) : ℂ) = _
    push_cast
    rfl
  · exact HasSpecifiedInfinitesimalCharacter.of_surjective _ u.val hu.2 su hc

private theorem bottomSide (hc : HasSpecifiedInfinitesimalCharacter (glReal N) (ModuleRep.lieAction R) χ) :
    ∃ (V Z : ModuleRep.{0,0,0} (glReal N).harishChandraPair)
      (e : ModuleRep.Space H →ₗ[ℂ] V.Space) (v : Z.Space →ₗ[ℂ] ModuleRep.Space R),
      ModuleRep.Intertwines H V e ∧ Function.Injective e ∧ Z.Intertwines R v ∧
      Function.Injective v ∧ RealSegmentCentralProjection χ Z V := by
  have hr := (bottomFusionRank 1 k).symm.trans hn
  cases hr
  let π := segmentBottomFusionBlocks I δ
  let π' := segmentBottomFusionBlocks I' δ'
  let t := reflectedBottom k
  let F := shiftedWedgePair (∑ i : Fin 2, (bottomFusionLengths k i + 1)*2) (k+1+1) (1/2)
  obtain ⟨⟨q,iq⟩,⟨v,iv⟩⟩ := realDualExteriorReverseFusion k δ I J hδ hI hJ
  obtain ⟨e,ie⟩ := (realDualExteriorReverseFusion k δ' I' X hδ' hI' hX).1
  have hv := (realInducedPairModule_intertwines π t _ _ v.val).mpr v.property
  have he : (realBlockPairModule X).Intertwines (realInducedPairModule π' t) e.val := by
    obtain ⟨hk,hl⟩ := mem_coefficientIntertwiners.mp e.property
    exact ⟨fun _ _ => hk _ _,fun _ _ => hl _ _⟩
  have : Nontrivial J.KFinite := hJ.1.1.1
  refine ⟨realInducedTensorModule π' t F,realInducedPairModule π t,e.val.rTensor F.Space,v.val,
    ModuleRep.tensorProduct_intertwines he,Module.Flat.rTensor_preserves_injective_linearMap e.val ie,
    hv,iv,?_⟩
  refine realDualExteriorPartial π π' t (1 : Fin 2) (0 : Fin 2) d (bottomFusionRank 1 k)
    rfl (show (1 : Fin 2) ≠ 0 by decide) hd ?_ ?_ eδ eI iq.nontrivial ?_
  · simp [t,reflectedBottom,segmentBottomFusionParameter]
  · simp [t,reflectedBottom,segmentBottomFusionParameter]
  · exact HasSpecifiedInfinitesimalCharacter.of_injective _ v.val hv.2 iv hc
end

/-- The projection passes from the singleton and the shorter segment to any
centered quotient of the extended segment. -/
def RealDualExteriorFusion : Prop :=
  ∀ {N k : ℕ} (hn : (k+1+1)*2 = N) (d : ComplexCharacterData)
    (δ δ' : Block ℝ 2) (I I' : Block ℝ ((k+1)*2)) (J X : Block ℝ N),
    δ.IsIrreducibleAdmissible → IsRealLanglandsParameter δ [.induced d] →
    IsRealUnitaryDiscreteBlock (.induced d) → δ'.IsIrreducibleAdmissible →
    IsRealLanglandsParameter δ' [.induced (nextData d)] →
    IsSegmentQuotient I δ k (by decide) rfl (-(k : ℝ)/2) →
    IsSegmentQuotient I' δ' k (by decide) rfl (-(k : ℝ)/2) →
    IsSegmentQuotient J δ (k+1) (by decide) hn (-((k+1 : ℕ) : ℝ)/2) →
    IsSegmentQuotient X δ' (k+1) (by decide) hn (-((k+1 : ℕ) : ℝ)/2) →
    ExteriorStepEntry 0 d δ δ' → ExteriorStepEntry k d I I' →
    RealSegmentCentralProjection (dualExteriorCharacter (centeredPairParameter N (k+1) d))
      (realBlockPairModule J) (dualExteriorTensor X (k+1+1) (1/2))

#check RealDualExteriorFusion

theorem realDualExteriorFusion : RealDualExteriorFusion := by
  intro N k hn d δ δ' I I' J X hδ hp hu hδ' hp' hI hI' hJ hX eδ eI
  have hd : 0 < d.weight := hu.2
  have hd' : 0 < (nextData d).weight := by change 0 < d.weight+1; omega
  have h₀ : δ.IsIrreducibleAdmissible ∧ ∃ t, IsDiscreteSeriesBlock realParameterSystem δ t :=
    ⟨hδ,_,RealBlock.induced d,hp,hu,rfl⟩
  have h₁ : δ'.IsIrreducibleAdmissible ∧ ∃ t, IsDiscreteSeriesBlock realParameterSystem δ' t :=
    ⟨hδ',_,RealBlock.induced (nextData d),hp',⟨hu.1,hd'⟩,rfl⟩
  let B := repeatedShape (k+1) 2 (by decide) hn
  let π : Blocks ℝ B := fun _ => δ
  let s := descendingShift (k+1)
  let χ := dualExteriorCharacter (centeredPairParameter N (k+1) d)
  have hs : Antitone (fun i => (s i).re) := by
    intro i j hij
    simp only [s,descendingShift,Complex.ofReal_re]
    exact sub_le_sub_left (Nat.cast_le.mpr hij) _
  obtain ⟨hc,ho⟩ := realDualExteriorParameters hn d δ hδ hp hu
  have hD : HasSpecifiedInfinitesimalCharacter (glReal N) (realInducedPairModule π s).lieAction χ := hc 1
  obtain ⟨U,Y,p,u,hp₀,sp,hu₀,su,hY⟩ :=
    topSide hn d δ δ' I I' J X h₀ h₁ hI hI' hJ hX hd eδ eI hD
  obtain ⟨V,Z,e,v,he,ie,hv,iv,hZ⟩ :=
    bottomSide hn d δ δ' I I' J X h₀ h₁ hI hI' hJ hX hd eδ eI (hc Fin.revPerm)
  obtain ⟨q,hq,sq⟩ := hJ.2
  refine realSegmentFusionProjection N χ B π s (fun _ => h₀) hs hD U V _ Y Z _ p e u v q
    hp₀ sp he ie hu₀ su hv iv ?_ sq (simpleBlock J hJ.1) hY hZ (ho δ' X hδ' hp' hX)
  obtain ⟨hk,hl⟩ := mem_coefficientIntertwiners.mp hq
  exact ⟨fun _ _ => hk _ _,fun _ _ => hl _ _⟩

end Langlands.NormalizedIntertwining.Archimedean.SingleTranslation
