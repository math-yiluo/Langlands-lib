import Langlands.Representation.NormalizedIntertwining.Archimedean.RealSegmentProjectedSubquotient
import Langlands.Representation.NormalizedIntertwining.Archimedean.BlockMatrixCoefficientReductionProof
import Langlands.Representation.NormalizedIntertwining.Archimedean.RealLatticeUpperWeightedReduction

/-! # Central projection and maps of real induced modules -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open scoped TensorProduct
open Langlands.Archimedean Langlands.Archimedean.HarishChandraPair
open Langlands.RealReductive Langlands.GeneralLinear Langlands.Geometric
open Langlands.Global.CuspidalPairEisenstein.LocalJacquet (swapBlocks)
open private upperEndpoint from
  Langlands.Representation.NormalizedIntertwining.Archimedean.CenteredSegmentPairInduction

noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean

attribute [local instance 100] LieRing.ofAssociativeRing

variable {N : ℕ} {B B' : BlockShape N} (π : Blocks ℝ B) (s : Fin B.length → ℂ)
  (π' : Blocks ℝ B') (s' : Fin B'.length → ℂ)

/-- The actual induced functions with actions pulled back along the compact
and Lie identifications for the real general linear group. -/
abbrev realInducedPairModule : ModuleRep.{0,0,0} (glReal N).harishChandraPair where
  Space := inducedKFinite π s
  groupAction := (inducedRep π s).comp (toUnitaryMatrix (glReal N) (glReal_mem_maximalCompact_iff N))
  lieAction := (inducedLie π s).comp (complexInclusion (glReal N))
  isGKModule := by
    let V := inducedSpace π s
    have hV := fun f (hf : f ∈ V) => hf.1
    have hK := fun k (_ : k ∈ unitaryCompact ℝ N) f (hf : f ∈ V) =>
      rightTranslation_mem_inducedSpace hf k
    have hD := fun (X : Matrix (Fin N) (Fin N) ℝ) f (hf : f ∈ V) =>
      rightDerivative_mem_inducedSpace hf X
    exact Archimedean.isGKModule_comp (glReal N) (glReal_mem_maximalCompact_iff N)
      (glReal.toUnits_apply N) (inducedRep π s) (inducedLie π s)
      (kFiniteRep_isFiniteVector V hK) (kFiniteRep_continuous V hV hK)
      (fun _ _ h0 hγ v ℓ => kFiniteRep_hasDerivAt V hV hK hD h0 hγ v ℓ)
      (kFiniteRep_kFiniteLie V hV hK hD)

theorem realInducedPairModule_intertwines (f : inducedKFinite π s →ₗ[ℂ] inducedKFinite π' s') :
    (realInducedPairModule π s).Intertwines (realInducedPairModule π' s') f ↔
    f ∈ coefficientIntertwiners (inducedRep π s) (inducedLie π s) (inducedRep π' s')
      (inducedLie π' s') := by
  rw [mem_coefficientIntertwiners]
  constructor
  · intro h
    constructor
    · intro k v
      let a := unitaryMatrixToMaximalCompact (glReal N) (glReal_mem_maximalCompact_iff N) k
      have ha := toUnitaryMatrix_unitaryMatrixToMaximalCompact (glReal N)
        (glReal_mem_maximalCompact_iff N) k
      rw [← ha]
      exact h.1 a v
    · intro X v
      induction X using TensorProduct.inductionOn with
      | tmul z x =>
        have hx : x ∈ (glReal N).lieAlgebra := by rw [(generalLinearStructure N).1.2.2.2]; trivial
        exact h.2 (z ⊗ₜ[ℝ] (⟨x, hx⟩ : (glReal N).lieAlgebra)) v
      | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
  · rintro ⟨hk, hl⟩
    exact ⟨fun k v => hk (toUnitaryMatrix (glReal N) (glReal_mem_maximalCompact_iff N) k) v,
      fun X v => hl (complexInclusion (glReal N) X) v⟩

/-- Two induced modules occur in a common module at a character whose
central projection is irreducible. -/
def RealInducedCommonProjection : Prop :=
  ∃ (χ : (glReal N).envelopingCenter →ₐ[ℂ] ℂ)
    (A H : ModuleRep.{0,0,0} (glReal N).harishChandraPair),
    RealSegmentCentralProjection χ A H ∧ IsIrreducibleGKModule A.groupAction A.lieAction ∧
    RealSegmentCharacterSubquotient χ H (realInducedPairModule π s) ∧
    RealSegmentCharacterSubquotient χ H (realInducedPairModule π' s')

theorem realInducedCommonProjection_map (h : RealInducedCommonProjection π s π' s') :
    ∃ T : InducedMap π s π' s', Function.Bijective T.1 := by
  obtain ⟨χ, A, H, hc, hi, h₁, h₂⟩ := h
  obtain ⟨T, ht, hb⟩ := realSegmentProjectedSubquotientSwap χ A H _ _ hc hi h₁ h₂
  exact ⟨⟨T, (realInducedPairModule_intertwines π s π' s' T).mp ht⟩, hb⟩

/-- Common central projection criterion in the remaining real upper lattice cases. -/
def RealUpperSingletonCommonProjection : Prop :=
  ∀ (n k : Fin 2 → ℕ) (δ : ∀ i, Block ℝ (n i + 1))
    (J : Blocks ℝ (segmentBlockShape n k)) (x : Fin 2 → ℂ) (t : Fin 2 → ℝ),
    (∀ i, (δ i).IsIrreducibleAdmissible ∧ IsDiscreteSeriesBlock realParameterSystem (δ i) (t i)) →
    (∀ i, IsSegmentQuotient (J i) (δ i) (k i) (n i).succ_pos rfl (-(k i : ℝ) / 2)) →
    (∃ i, n i = 1) → 0 < k 0 → k 1 = 0 → ¬ RealCenteredPairOffLattice k x t →
    let g := upperEndpoint k x 1 - upperEndpoint k x 0
    (g = 0 ∨ g = 1 / 2) → 1 + |t 0 - t 1| ≤ (k 0 : ℝ) + g →
    RealInducedCommonProjection (permutedBlocks (B := segmentBlockShape n k) swapBlocks J)
        (permutedParameter (B := segmentBlockShape n k) swapBlocks x) J x

/-- The real projection criterion suffices for both point conclusions. -/
def RealInducedProjectionStatement : Prop :=
  RealUpperSingletonCommonProjection → DiscreteSeriesSegmentDiagramAtPointStatement

theorem realInducedProjection : RealInducedProjectionStatement := by
  intro h
  apply realLatticeUpperWeightedReduction
  intro n k δ J x t hδ hJ hTwo hk₀ hk₁ hLat g hgap hbound
  exact realInducedCommonProjection_map _ _ _ _
    (h n k δ J x t hδ hJ hTwo hk₀ hk₁ hLat hgap hbound)

#check realInducedPairModule_intertwines
#check RealInducedProjectionStatement

end Langlands.NormalizedIntertwining.Archimedean
