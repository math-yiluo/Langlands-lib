import Langlands.Representation.NormalizedIntertwining.Archimedean.DiscreteSeriesPointFlattenSlices
import Langlands.Representation.NormalizedIntertwining.Archimedean.InducedCoefficientIntegralRange
import Langlands.Representation.NormalizedIntertwining.Archimedean.InducedCoefficientRange
import Langlands.Representation.NormalizedIntertwining.Archimedean.InversionIntegralSlice
import Langlands.Representation.NormalizedIntertwining.Archimedean.RefinedEquivalence
import Langlands.Representation.NormalizedIntertwining.RefinementWeyl

/-! # Landing of the refined integral in the induced coefficient image -/

noncomputable section

open MeasureTheory
open scoped ContDiff Manifold Matrix.Norms.Operator TensorProduct

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean Langlands.HarmonicAnalysis
open BlockUniformGrowth Geometric LeviTensor

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

attribute [local instance 100] LieRing.ofAssociativeRing

variable {F : Type} [RCLike F] {N : ℕ} {B : BlockShape N}

variable (π : Blocks F B) (C : BlockRefinement B) (δ : ∀ i, Blocks F (C i))
  (v : ∀ i, Fin (C i).length → ℝ)
  (E : ∀ i, (π i).KFinite →ₗ[ℂ] inducedKFinite (δ i) (fun j => (v i j : ℂ)))
  (hE : ∀ i, E i ∈ HarishChandraPair.coefficientIntertwiners
    (π i).gkRep (π i).gkLie (inducedRep (B := C i) (δ i) fun j => (v i j : ℂ))
    (inducedLie (B := C i) (δ i) fun j => (v i j : ℂ)))

local notation "GL" => Langlands.GeneralLinear
local notation "K[" n "," R "]" => Matrix.unitaryGroup (Fin n) R
local notation "T₁" s:max => refinementForwardTransferData π C δ v s E hE

/-- Injective block embeddings give coefficient transfers injective on the block spaces. -/
theorem refinementForwardTransferData_L_injOn (s : Fin B.length → ℂ)
    (hinj : ∀ i, Function.Injective (E i)) (i : Fin B.length) :
    Set.InjOn ((T₁ s).L i) (((T₁ s).U i) : Set (GL (B.size i) F → ℂ)) := by
  intro u hu w hw h
  let u' : (π i).KFinite := ⟨u, hu⟩
  let w' : (π i).KFinite := ⟨w, hw⟩
  have he : (E i u').val = (E i w').val := by
    rw [← refinementForwardTransferData_L_apply π C δ v s E hE i u',
      ← refinementForwardTransferData_L_apply π C δ v s E hE i w']
    exact h
  exact congrArg Subtype.val (hinj i (Subtype.ext he))

variable (κ : CompactFactor F N) (σ : Equiv.Perm (Fin B.length))
  [MeasurableSpace F] [BorelSpace F] (μ : AdditiveHaarMeasure F)

local notation "Bσ" => permutedShape B σ
local notation "πσ" => permutedBlocks σ π
local notation "Cσ" => permutedRefinement B C σ
local notation "σs" s:max => permutedParameter σ s
local notation "T₂" s:max =>
  refinementForwardTransferData πσ Cσ (fun i => δ (σ⁻¹ i)) (fun i => v (σ⁻¹ i))
    (σs s) (fun i => E (σ⁻¹ i)) (fun i => hE (σ⁻¹ i))
local notation "X" => (InversionCoordinates B σ → F)
local notation "μX" => (Measure.pi (fun _ : InversionCoordinates B σ => μ.measure))
local notation "invBase" x:max =>
  (weylRepresentative F B σ)⁻¹ * inversionRadical F B σ x

set_option maxHeartbeats 650000 in
/-- In a coarse convergence chamber, an ambient map given by the inversion integral
of a coefficient transfer factors through the corresponding coefficient transfer in
the permuted order. -/
theorem exists_refinementCoefficientIntegralFactor
    (hπ : ∀ i, (π i).IsIrreducibleAdmissible) (hδ : ∀ i j, (δ i j).IsIrreducibleAdmissible)
    (hinj : ∀ i, Function.Injective (E i))
    [∀ n, MeasurableSpace (K[n, F])] [∀ n, BorelSpace (K[n, F])] [BorelSpace (LeviUnitary F B)]
    (ν : ∀ i, Measure (K[B.size i, F])) [∀ i, IsProbabilityMeasure (ν i)]
    [∀ i, (ν i).IsMulLeftInvariant] [∀ i, (ν i).IsOpenPosMeasure] :
    ∃ c : ℝ, ∀ s : Fin B.length → ℂ,
      (∀ ij ∈ permutationInversions B.length σ, c < (s ij.1 - s ij.2).re) →
      ∀ {A : BlockShape N} {ρ : Blocks F A} {a : Fin A.length → ℂ},
        ((Bσ).unipotentSubgroup F ≤ A.unipotentSubgroup F) →
        (∀ f ∈ (T₂ s).S, (T₂ s).transfer κ f ∈ inducedSpace ρ a) →
        ∀ (P : InducedMap π s ρ a),
          (∀ f g, (P.1 f).val g = ∫ x : X, (T₁ s).transfer κ f (invBase x * g) ∂μX) →
          ∃ Q : InducedMap π s πσ (σs s),
            ∀ f, (T₂ s).transfer κ (Q.1 f).val = (P.1 f).val := by
  choose d hd hb using fun i => exists_uniform_induced_heightBound
    (δ i) (fun j => (v i j : ℂ)) (hδ i)
  obtain ⟨c, hmaj⟩ := exists_integrable_slice_majorant μ B σ (∑ i, d i)
    (Finset.sum_nonneg fun i _ => hd i)
  refine ⟨c, fun s hs A ρ a hUA hV P hI => ?_⟩
  have hS : inducedKFinite πσ (σs s) ≤ (T₂ s).S := le_rfl
  have hi₁ := refinementForwardTransferData_L_injOn π C δ v E hE s hinj
  have hi₂ := refinementForwardTransferData_L_injOn πσ Cσ (fun i => δ (σ⁻¹ i)) (fun i => v (σ⁻¹ i))
    (fun i => E (σ⁻¹ i)) (fun i => hE (σ⁻¹ i)) (σs s) (fun i => hinj (σ⁻¹ i))
  have hP (f : inducedKFinite π s) (u : GL N F) (hu : u ∈ (Bσ).unipotentSubgroup F)
      (g : GL N F) : (P.1 f).val (u * g) = (P.1 f).val g :=
    ((P.1 f).2.1.2 []).1 u (hUA hu) g
  have hslices (f : inducedKFinite π s) :
      slice Bσ (σs s) (P.1 f).val 1 ∈ (T₂ s).leviImage := by
    let f' := (T₁ s).transfer κ f
    have hf'mem : f' ∈ inducedKFinite (flattenedBlocks (S := C) δ) (refinedParameter B C v s) :=
      (T₁ s).transfer_mem_flattenedInduced C δ v κ f.2
    have hf' : Continuous f' := hf'mem.1.1.continuous
    have hU (u : GL N F) (hu : u ∈ B.unipotentSubgroup F) (g : GL N F) :
        f' (u * g) = f' g := (T₁ s).transfer_unipotent κ f.2 hu g
    obtain ⟨H, hH, hbound⟩ := exists_uniform_slice_heightBound s
      (fun i => inducedKFinite (δ i) (fun j => (v i j : ℂ))) d hd hb hf' hf'mem.2
      (fun k hk => by
        change slice B s ((T₁ s).transfer κ f) k ∈ _
        rw [(T₁ s).slice_transfer_of_mem κ f.2 hk]
        exact tensorOp_mem (T₁ s).mem_L ((T₁ s).slice_mem_of_mem_compact f.2 hk))
    have hslice (m : B.Levi F) : slice Bσ (σs s) (P.1 f).val 1 (fun i => m (σ⁻¹ i)) =
        ∫ x : X, slice B s f' (invBase x) m ∂μX := by
      have hfun : (P.1 f).val = (fun g => ∫ x : X, f' (invBase x * g) ∂μX) := funext (hI f)
      rw [hfun]
      simpa only [mul_one] using slice_inversionIntegral (B := B) (σ := σ) μ.measure s hf' 1 m
    have hg : Continuous (fun x : X => invBase x) :=
      continuous_const.mul (continuous_inversionRadical B σ)
    let : ∀ i : Fin B.length, CompactSpace (K[B.size i, F]) := fun _ => compactSpace_unitaryMatrices
    have hMb (m : B.Levi F) : ∃ M : X → ℝ, Integrable M μX ∧ ∀ (q : LeviUnitary F B) x,
        ‖slice B s f' (invBase x) (m * unitaryLevi q)‖ ≤ M x := by
      have ht : Continuous fun q : LeviUnitary F B => m * unitaryLevi q :=
        continuous_const.mul continuous_unitaryLevi
      simpa only [mul_one] using
        hmaj s (fun ij hij => by simpa only [Complex.sub_re] using hs ij hij)
          hf' hU H hH hbound ht 1
    exact TransferData.slice_mem_coefficientImage_of_integral (ν := ν) (μ := μX)
      (T := T₁ s) κ π (fun _ => rfl) hπ hi₁ σ _ hg f.2 hf' (P.1 f).2.1.1.continuous
      (P.1 f).2.2 hslice hMb
  obtain ⟨Q, hQ⟩ := TransferData.exists_factor_of_slice_mem (T₂ s) κ
    (fun _ => rfl) hS hV hi₂ P hP hslices
  exact ⟨Q, fun f => congrArg Subtype.val (hQ f)⟩

end Langlands.NormalizedIntertwining.Archimedean
