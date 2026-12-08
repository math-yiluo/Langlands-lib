import Langlands.Representation.NormalizedIntertwining.Archimedean.RefinedIntegralPullback
import Langlands.Representation.NormalizedIntertwining.Archimedean.RefinedIntertwiningInputs
import Langlands.Representation.NormalizedIntertwining.Archimedean.LeviIwasawa
import Langlands.Representation.NormalizedIntertwining.Archimedean.Presentations

/-! # Pullback of meromorphic families under block refinement -/

noncomputable section

open scoped Manifold ContDiff Matrix.Norms.Operator

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean Langlands.HarmonicAnalysis
open Geometric LeviTensor

set_option backward.isDefEq.respectTransparency false

attribute [local instance 100] LieRing.ofAssociativeRing

variable {F : Type} [RCLike F] [MeasurableSpace F] [BorelSpace F]
  {N : ℕ} {B : BlockShape N}

variable (π : Blocks F B) (C : BlockRefinement B) (δ : ∀ i, Blocks F (C i))
  (v : ∀ i, Fin (C i).length → ℝ) (σ : Equiv.Perm (Fin B.length))
  (κ : CompactFactor F N) (κᵢ : ∀ i, CompactFactor F (B.size i))

local notation "D" => flattenedBlocks (S := C) δ
local notation "t" => refinedParameter B C v
local notation "τ" => refinedPermutation B C σ
local notation "πσ" => permutedBlocks σ π
local notation "Dτ" => permutedBlocks τ D
local notation "σs" s => permutedParameter σ s
local notation "τs" s => permutedParameter τ s

include κ κᵢ in
set_option maxHeartbeats 1000000 in
/-- Induction in stages transports meromorphic families along the affine parameter map
and carries refined standard integral presentations to coarse standard integral presentations. -/
theorem exists_refinedPullback
    (hπ : ∀ i, (π i).IsIrreducibleAdmissible) (hδ : ∀ i j, (δ i j).IsIrreducibleAdmissible)
    (hprod : ∀ i, IsProductPresentation (π i) (C i) (δ i) (v i)) :
    ∃ (T₁ : ∀ s, InducedMap π s D (t s))
      (T₂ : ∀ s, InducedMap πσ (σs s) Dτ (τs (t s))),
      (∀ s, Function.Bijective (T₁ s).val) ∧ (∀ s, Function.Bijective (T₂ s).val) ∧
      ∀ P' : MeromorphicFamily D Dτ id (permutedParameter τ),
        (∃ s, P'.den (t s) ≠ 0) →
        ∃ P : MeromorphicFamily π πσ id (permutedParameter σ),
          (∀ s, P.den s = P'.den (t s)) ∧
          (∀ s f, (T₂ s).val ((P.num s).val f) = (P'.num (t s)).val ((T₁ s).val f)) ∧
          ∀ μ : AdditiveHaarMeasure F, IsUnnormalizedPresentation μ τ D P' →
            IsUnnormalizedPresentation μ σ π P := by
  choose T hT hbij using hprod
  let e (i : Fin B.length) := LinearEquiv.ofBijective (T i) (hbij i)
  let E (i : Fin B.length) := (e i).symm
  have hE (i : Fin B.length) : (E i).toLinearMap ∈ HarishChandraPair.coefficientIntertwiners
      (π i).gkRep (π i).gkLie (inducedRep (δ i) fun j => (v i j : ℂ))
      (inducedLie (δ i) fun j => (v i j : ℂ)) :=
    symm_mem_coefficientIntertwiners (e i) (hT i)
  let L₁ s := refinementEquiv π C δ v E hE s κ κᵢ
  let L₂ s := refinementTargetEquiv π C δ v E hE κ κᵢ σ s
  let T₁ (s : Fin B.length → ℂ) : InducedMap π s D (t s) :=
    ⟨(L₁ s).toLinearMap, refinementEquiv_mem_coefficientIntertwiners π C δ v E hE s κ κᵢ⟩
  let T₂ (s : Fin B.length → ℂ) : InducedMap πσ (σs s) Dτ (τs (t s)) :=
    ⟨(L₂ s).toLinearMap, refinementTargetEquiv_mem_coefficientIntertwiners π C δ v E hE κ κᵢ σ s⟩
  refine ⟨T₁, T₂, fun s => (L₁ s).bijective, fun s => (L₂ s).bijective, ?_⟩
  intro P' hden'
  obtain ⟨P, hden, hnum⟩ := exists_refinementFamily π C δ v E hE κ κᵢ σ
    (fun i j => (hδ i j).2) P' hden'
  refine ⟨P, hden, hnum, fun μ hP' => ?_⟩
  obtain ⟨c', hc'⟩ := hP'
  obtain ⟨c₁, hc₁⟩ := exists_refinedChamber_bound B C σ v c'
  obtain ⟨c₂, hc₂⟩ := exists_refinementIntegralPullback π C δ v κ σ μ E hE κᵢ hπ hδ
  refine ⟨max c₁ c₂, fun s hs => ?_⟩
  have hs₁ (ij : Fin B.length × Fin B.length) (hij : ij ∈ permutationInversions B.length σ) :
      c₁ < (s ij.1 - s ij.2).re :=
    (le_max_left c₁ c₂).trans_lt (hs ij hij)
  have hs₂ (ij : Fin B.length × Fin B.length) (hij : ij ∈ permutationInversions B.length σ) :
      c₂ < (s ij.1).re - (s ij.2).re := by
    rw [← Complex.sub_re]
    exact (le_max_right c₁ c₂).trans_lt (hs ij hij)
  obtain ⟨hreg, hint⟩ := hc' (t s) (hc₁ s hs₁)
  refine ⟨?_, hc₂ s hs₂ (P.value s) (P'.value (t s)) ?_ hint⟩
  · change P.den s ≠ 0
    rw [hden s]
    exact hreg
  · intro f
    change L₂ s ((P.den s)⁻¹ • (P.num s).1 f) =
      (P'.den (t s))⁻¹ • (P'.num (t s)).1 (L₁ s f)
    rw [map_smul, hden s]
    congr 1
    exact hnum s f

/-- The meromorphic pullback and the standard integral comparison over both fields. -/
theorem refinedPullbackStatement_proof : RefinedPullbackStatement := by
  constructor
  · intro N B π C δ v hπ hδ hprod σ
    exact exists_refinedPullback π C δ v σ (realCompactFactor N)
      (fun i => realCompactFactor (B.size i)) hπ hδ hprod
  · intro N B π C δ v hπ hδ hprod σ
    exact exists_refinedPullback π C δ v σ (complexCompactFactor N)
      (fun i => complexCompactFactor (B.size i)) hπ hδ hprod

end Langlands.NormalizedIntertwining.Archimedean
