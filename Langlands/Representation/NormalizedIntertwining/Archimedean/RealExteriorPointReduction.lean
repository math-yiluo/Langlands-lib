import Langlands.Representation.NormalizedIntertwining.Archimedean.RealExteriorTranslationOrders

/-! # Exterior translation criterion for the segment diagram at a point -/
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean
open Langlands.Archimedean Langlands.Archimedean.HarishChandraPair
open Langlands.RealReductive Langlands.GeneralLinear Langlands.Geometric
open Langlands.Global.CuspidalPairEisenstein.LocalJacquet (swapBlocks)
open private upperEndpoint swapPair swappedDiscreteBlocks swappedSegmentQuotients from
  Langlands.Representation.NormalizedIntertwining.Archimedean.CenteredSegmentPairInduction
open private realCenteredPair_nontrivial inducedNontrivial_transport from
  Langlands.Representation.NormalizedIntertwining.Archimedean.RealCenteredPairOffLatticeSwap
attribute [local instance 100] LieRing.ofAssociativeRing

section Orders
variable {N : ℕ} {B : BlockShape N} (J : Blocks ℝ B) (s : Fin B.length → ℂ)
  (σ : Equiv.Perm (Fin B.length))

/-- Translation data for a swap, with an irreducible central summand of the
original induction tensored with a finite dimensional coefficient. -/
def RealExteriorSwapData : Prop :=
  ∃ (π : Blocks ℝ B) (u : TranslationFrame N) (v : ∀ i, TranslationFrame (B.size i))
    (p : Fin B.length → ℕ) (m : ℕ) (χ : (glReal N).envelopingCenter →ₐ[ℂ] ℂ)
    (A : ModuleRep.{0,0,0} (glReal N).harishChandraPair),
    (∀ i, RealBlockTensorEmbedding (π i) (J i) ((v i).pair (p i) m)) ∧
    (∃ f : InducedMap (permutedBlocks (B := B) σ π) (permutedParameter (B := B) σ s) π s,
      Function.Injective f.val) ∧
    RealSegmentCentralProjection χ A (realInducedTensorModule π s (u.pair (∑ i, p i) m)) ∧
    IsIrreducibleGKModule A.groupAction A.lieAction ∧
    HasSpecifiedInfinitesimalCharacter (glReal N) (realInducedPairModule
      (permutedBlocks (B := B) σ J) (permutedParameter (B := B) σ s)).lieAction χ ∧
    HasSpecifiedInfinitesimalCharacter (glReal N) (realInducedPairModule J s).lieAction χ

theorem realExteriorSwapData_projection (hB : B.length = 2) (h : RealExteriorSwapData J s σ)
    (hn₁ : Nontrivial (inducedKFinite (permutedBlocks (B := B) σ J) (permutedParameter (B := B) σ s)))
    (hn₂ : Nontrivial (inducedKFinite J s)) :
    RealInducedCommonProjection (permutedBlocks (B := B) σ J) (permutedParameter (B := B) σ s) J s := by
  obtain ⟨π,u,v,p,m,χ,A,hblock,hinj,hproj,hirr,hχ₁,hχ₂⟩ := h
  obtain ⟨h₁,h₂⟩ := realExteriorTranslationOrders π J s u v p m σ hB hblock hinj
  exact ⟨χ,A,_,hproj,hirr,⟨hn₁,hχ₁,h₁⟩,⟨hn₂,hχ₂,h₂⟩⟩
end Orders

/-- Exterior translation criterion in the remaining real upper lattice cases. -/
def RealUpperSingletonExteriorTranslation : Prop :=
  ∀ (n k : Fin 2 → ℕ) (δ : ∀ i, Block ℝ (n i + 1))
    (J : Blocks ℝ (segmentBlockShape n k)) (x : Fin 2 → ℂ) (t : Fin 2 → ℝ),
    (∀ i, (δ i).IsIrreducibleAdmissible ∧ IsDiscreteSeriesBlock realParameterSystem (δ i) (t i)) →
    (∀ i, IsSegmentQuotient (J i) (δ i) (k i) (n i).succ_pos rfl (-(k i : ℝ) / 2)) →
    (∃ i, n i = 1) → 0 < k 0 → k 1 = 0 → ¬ RealCenteredPairOffLattice k x t →
    let g := upperEndpoint k x 1 - upperEndpoint k x 0
    (g = 0 ∨ g = 1 / 2) → 1 + |t 0 - t 1| ≤ (k 0 : ℝ) + g →
    RealExteriorSwapData (B := segmentBlockShape n k) J x swapBlocks

/-- The exterior translation criterion suffices for both point conclusions. -/
def RealExteriorPointReductionStatement : Prop :=
  RealUpperSingletonExteriorTranslation → DiscreteSeriesSegmentDiagramAtPointStatement

theorem realExteriorPointReduction : RealExteriorPointReductionStatement := by
  intro h
  apply realInducedProjection
  intro n k δ J x t hδ hJ hTwo hk₀ hk₁ hLat g hgap hbound
  let C := segmentBlockShape n k
  let J' := swappedSegmentQuotients J
  let x' := swapPair x
  have hδExist (i : Fin 2) : (δ i).IsIrreducibleAdmissible ∧
      ∃ v, IsDiscreteSeriesBlock realParameterSystem (δ i) v := ⟨(hδ i).1, t i, (hδ i).2⟩
  have hJ' (i : Fin 2) := hJ (swapBlocks⁻¹ i)
  have hnz' := realCenteredPair_nontrivial (swapPair n) (swapPair k) (swappedDiscreteBlocks δ) J' x'
    (fun i => hδExist (swapBlocks⁻¹ i)) hJ'
  obtain ⟨hN, hC, hCoeffs, hParams⟩ := inducingData_heq_of_labels (F := ℝ)
    (π := J') (s := x') (π' := permutedBlocks (B := C) swapBlocks J)
    (s' := permutedParameter (B := C) swapBlocks x)
    (Equiv.refl (Fin 2)) (Equiv.refl (Fin 2)) (fun _ => rfl) (fun _ => rfl) (fun _ => HEq.rfl) (fun _ => rfl)
  exact realExteriorSwapData_projection (B := C) J x swapBlocks rfl
    (h n k δ J x t hδ hJ hTwo hk₀ hk₁ hLat hgap hbound)
    (inducedNontrivial_transport hN hC hCoeffs hParams hnz') (realCenteredPair_nontrivial n k δ J x hδExist hJ)

#check RealExteriorPointReductionStatement
end Langlands.NormalizedIntertwining.Archimedean
