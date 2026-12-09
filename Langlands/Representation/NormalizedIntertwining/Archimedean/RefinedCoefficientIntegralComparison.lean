import Langlands.Representation.NormalizedIntertwining.Archimedean.RefinementCoefficientMaps
import Langlands.Representation.NormalizedIntertwining.Archimedean.RefinedIntegralCoordinates
import Langlands.Representation.NormalizedIntertwining.Archimedean.SegmentQuotientIntegralTransport

/-! # The unnormalized integral square for coefficient embeddings -/

noncomputable section

open MeasureTheory
open scoped Matrix.Norms.Operator TensorProduct

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean Langlands.HarmonicAnalysis Geometric LeviTensor

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

attribute [local instance 100] LieRing.ofAssociativeRing

variable {F : Type} [RCLike F] [MeasurableSpace F] [BorelSpace F]
  {N : ℕ} {B : BlockShape N}

variable (π : Blocks F B) (C : BlockRefinement B) (δ : ∀ i, Blocks F (C i))
  (v : ∀ i, Fin (C i).length → ℝ)
  (E : ∀ i, (π i).KFinite →ₗ[ℂ] inducedKFinite (δ i) (fun j => (v i j : ℂ)))
  (hE : ∀ i, E i ∈ HarishChandraPair.coefficientIntertwiners
    (π i).gkRep (π i).gkLie (inducedRep (δ i) fun j => (v i j : ℂ))
    (inducedLie (δ i) fun j => (v i j : ℂ)))
  (κ : CompactFactor F N) (σ : Equiv.Perm (Fin B.length)) (μ : AdditiveHaarMeasure F)

local notation "GL" => Langlands.GeneralLinear
local notation "K[" n "," R "]" => Matrix.unitaryGroup (Fin n) R
local notation "Bσ" => permutedShape B σ
local notation "πσ" => permutedBlocks σ π
local notation "σs" s:max => permutedParameter σ s
local notation "Cσ" => permutedRefinement B C σ
local notation "D" => B.flatten C
local notation "δD" => flattenedBlocks (S := C) δ
local notation "τ" => refinedPermutation B C σ
local notation "t" => refinedParameter B C v
local notation "T₁" s:max => refinementForwardTransferData π C δ v s E hE
local notation "T₂" s:max =>
  refinementForwardTransferData πσ Cσ (fun i => δ (σ⁻¹ i)) (fun i => v (σ⁻¹ i))
    (σs s) (fun i => E (σ⁻¹ i)) (fun i => hE (σ⁻¹ i))
local notation "coarseBase" x:max =>
  (weylRepresentative F B σ)⁻¹ * inversionRadical F B σ x
local notation "fineBase" y:max =>
  (weylRepresentative F D τ)⁻¹ * inversionRadical F D τ y

/-- Pullback of the standard integral for a coarse section whose transfer is
the standard integral of the transferred input. -/
def HasRefinementCoefficientIntegralPullback : Prop :=
    ∃ c : ℝ, ∀ s : Fin B.length → ℂ,
      (∀ ij ∈ permutationInversions B.length σ, c < (s ij.1).re - (s ij.2).re) →
      ∀ (f : inducedKFinite π s) (h : inducedKFinite πσ (σs s)),
        (∀ g, (T₂ s).transfer κ h g =
          ∫ y : InversionCoordinates D τ → F, (T₁ s).transfer κ f (fineBase y * g)
            ∂(Measure.pi fun _ => μ.measure)) →
        ∀ g, Integrable (fun x : InversionCoordinates B σ → F => f.val (coarseBase x * g))
            (Measure.pi fun _ => μ.measure) ∧
          (∫ x : InversionCoordinates B σ → F, f.val (coarseBase x * g)
            ∂(Measure.pi fun _ => μ.measure)) = h.val g

variable (hpull : HasRefinementCoefficientIntegralPullback π C δ v E hE κ σ μ)

include hpull

set_option maxHeartbeats 850000 in
/-- The preimage of the fine integral in the permuted coefficient transfer
gives the coarse integral square once the standard integral pulls back on
preimages. -/
theorem isIntegralComparison_of_refinementCoefficientMaps
    (hπ : ∀ i, (π i).IsIrreducibleAdmissible) (hδ : ∀ i j, (δ i j).IsIrreducibleAdmissible)
    (hinj : ∀ i, Function.Injective (E i))
    (D₁ : ∀ s, InducedMap π s δD (t s))
    (D₂ : ∀ s, InducedMap πσ (σs s) (permutedBlocks τ δD) (permutedParameter τ (t s)))
    (h₁ : ∀ s f, ((D₁ s).1 f).val = (T₁ s).transfer κ f)
    (h₂ : ∀ s f, ((D₂ s).1 f).val = (T₂ s).transfer κ f) :
    IsIntegralComparison μ π δD σ τ t D₁ D₂ := by
  let : ∀ n : ℕ, MeasurableSpace (K[n, F]) := fun _ => borel _
  let : ∀ n : ℕ, BorelSpace (K[n, F]) := fun _ => ⟨rfl⟩
  let : ∀ n : ℕ, CompactSpace (K[n, F]) := fun _ => compactSpace_unitaryMatrices
  let : ∀ n : ℕ, SecondCountableTopology (K[n, F]) := secondCountableTopology_unitaryMatrices
  let : BorelSpace (LeviUnitary F B) :=
    @Pi.borelSpace (Fin B.length) (fun i => K[B.size i, F]) inferInstance
      (fun i => inferInstanceAs (TopologicalSpace (K[B.size i, F])))
      (fun i => inferInstanceAs (MeasurableSpace (K[B.size i, F])))
      (fun i => inferInstanceAs (SecondCountableTopology (K[B.size i, F])))
      (fun i => inferInstanceAs (BorelSpace (K[B.size i, F])))
  let ν (i : Fin B.length) : Measure (K[B.size i, F]) := Measure.haarMeasure ⊤
  let : ∀ i, (ν i).IsMulLeftInvariant := fun _ => Measure.isMulLeftInvariant_haarMeasure _
  let : ∀ i, (ν i).IsOpenPosMeasure := fun i =>
    inferInstanceAs (Measure.haarMeasure
      (⊤ : TopologicalSpace.PositiveCompacts (K[B.size i, F]))).IsOpenPosMeasure
  let : ∀ i, IsProbabilityMeasure (ν i) := fun i => ⟨by
    simpa only [TopologicalSpace.PositiveCompacts.coe_top] using
      (Measure.haarMeasure_self
        (K₀ := (⊤ : TopologicalSpace.PositiveCompacts (K[B.size i, F]))))⟩
  obtain ⟨b, hb⟩ := exists_refinementCoefficientIntegralFactor π C δ v E hE κ σ μ hπ hδ hinj ν
  obtain ⟨c, hc⟩ := hpull
  refine ⟨max b c, fun s hs A' hI => ?_⟩
  let P : InducedMap π s (permutedBlocks τ δD) (permutedParameter τ (t s)) :=
    HarishChandraPair.coefficientIntertwinersComp (D₁ s) A'
  have hUA : (Bσ).unipotentSubgroup F ≤ (permutedShape D τ).unipotentSubgroup F := by
    rw [← permutedShape_flatten B C σ]
    exact unipotentSubgroup_le_flatten (Bσ) Cσ
  have hV (f : GL N F → ℂ) (hf : f ∈ (T₂ s).S) : (T₂ s).transfer κ f ∈
      inducedSpace (permutedBlocks τ δD) (permutedParameter τ (t s)) := by
    let f₀ : inducedKFinite πσ (σs s) := ⟨f, hf⟩
    change (T₂ s).transfer κ f₀.val ∈ _
    rw [← h₂ s f₀]
    exact ((D₂ s).1 f₀).2.1
  have hFine (f : inducedKFinite π s) (g : GL N F) :
      (P.1 f).val g = ∫ y : InversionCoordinates D τ → F, (T₁ s).transfer κ f (fineBase y * g)
        ∂(Measure.pi fun _ => μ.measure) := by
    change (A'.1 ((D₁ s).1 f)).val g = _
    rw [← (hI ((D₁ s).1 f) g).2, h₁ s f]
  have hCoarse (f : inducedKFinite π s) (g : GL N F) :
      (P.1 f).val g = ∫ x : InversionCoordinates B σ → F,
        (T₁ s).transfer κ f (coarseBase x * g) ∂(Measure.pi fun _ => μ.measure) := by
    rw [hFine f g, refined_weylRepresentative F B C σ]
    exact integral_refined_inversionRadical F B C σ μ.measure
      (fun u => (T₁ s).transfer κ f ((weylRepresentative F B σ)⁻¹ * u * g))
  obtain ⟨Q, hQ⟩ := hb s (fun ij hij => (le_max_left b c).trans_lt (hs ij hij)) hUA hV P hCoarse
  refine ⟨Q, ?_, ?_⟩
  · intro f
    exact hc s (fun ij hij => (le_max_right b c).trans_lt (by simpa only [Complex.sub_re] using hs ij hij))
      f (Q.1 f) (fun g => (congrFun (hQ f) g).trans (hFine f g))
  · intro f
    exact Subtype.ext ((h₂ s (Q.1 f)).trans (hQ f))

set_option maxHeartbeats 600000 in
/-- The refined integral comparison uses the common target chart after
the permuted flattened target is reindexed. -/
theorem exists_refinementCoefficientIntegralComparison
    (hπ : ∀ i, (π i).IsIrreducibleAdmissible) (hδ : ∀ i j, (δ i j).IsIrreducibleAdmissible)
    (hinj : ∀ i, Function.Injective (E i))
    (hB : HEq (flattenedBlocks (S := Cσ) (fun i => δ (σ⁻¹ i))) (permutedBlocks τ δD))
    (ht : ∀ s, HEq (refinedParameter Bσ Cσ (fun i => v (σ⁻¹ i)) (σs s))
      (permutedParameter τ (t s))) :
    ∃ (D₂ : ∀ s, InducedMap πσ (σs s) (permutedBlocks τ δD) (permutedParameter τ (t s)))
      (d₂ : CompactChart F Bσ →ₗ[ℂ] CompactChart F (permutedShape D τ)),
      (∀ s f, compactRestriction ((D₂ s).1 f) = d₂ (compactRestriction f)) ∧
      (∀ s, Function.Injective (D₂ s).1) ∧
      IsIntegralComparison μ π δD σ τ t (refinementCoefficientMap π C δ v E hE κ) D₂ := by
  obtain ⟨D₂, d₂, hd₂inj, hd₂, he₂⟩ :=
    exists_refinementCoefficientMaps_of_eq πσ Cσ (fun i => δ (σ⁻¹ i)) (fun i => v (σ⁻¹ i))
      (fun i => E (σ⁻¹ i)) (fun i => hE (σ⁻¹ i)) κ (fun s => σs s)
      (permutedShape_flatten B C σ) hB ht (fun i => hinj (σ⁻¹ i))
  exact ⟨D₂, d₂, hd₂, hd₂inj,
    isIntegralComparison_of_refinementCoefficientMaps π C δ v E hE κ σ μ hpull hπ hδ hinj
      (refinementCoefficientMap π C δ v E hE κ) D₂
      (refinementCoefficientMap_apply_coe π C δ v E hE κ) he₂⟩

end Langlands.NormalizedIntertwining.Archimedean
