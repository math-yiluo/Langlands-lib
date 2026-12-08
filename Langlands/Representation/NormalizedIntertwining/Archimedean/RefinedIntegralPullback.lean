import Langlands.Representation.NormalizedIntertwining.Archimedean.RefinedSliceTests
import Langlands.Representation.NormalizedIntertwining.Archimedean.LeviCompactSeparation
import Langlands.Representation.NormalizedIntertwining.Archimedean.SliceIntegralMajorant
import Langlands.Representation.NormalizedIntertwining.Archimedean.InversionIntegralSlice
import Langlands.Representation.NormalizedIntertwining.Archimedean.RefinedInversionIntegrals
import Mathlib.MeasureTheory.Measure.Haar.Basic

/-! # Pullback of the standard intertwining integral -/

noncomputable section

open MeasureTheory
open scoped Manifold ContDiff Matrix.Norms.Operator TensorProduct

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean Langlands.HarmonicAnalysis
open Langlands.CompactRepresentativeWeights Geometric FiniteVectors LeviTensor

set_option backward.isDefEq.respectTransparency false

attribute [local instance 100] LieRing.ofAssociativeRing

variable {F : Type} [RCLike F] [MeasurableSpace F] [BorelSpace F]
  {N : ℕ} {B : BlockShape N}

variable (π : Blocks F B) (C : BlockRefinement B) (δ : ∀ i, Blocks F (C i))
  (v : ∀ i, Fin (C i).length → ℝ) (κ : CompactFactor F N)
  (σ : Equiv.Perm (Fin B.length)) (μ : AdditiveHaarMeasure F)

local notation "GL" => Langlands.GeneralLinear
local notation "K[" n "," R "]" => Matrix.unitaryGroup (Fin n) R
local notation "D" => flattenedBlocks (S := C) δ
local notation "t" => refinedParameter B C v
local notation "τ" => refinedPermutation B C σ
local notation "Bσ" => permutedShape B σ
local notation "πσ" => permutedBlocks σ π
local notation "σs" s => permutedParameter σ s
local notation "Y" => (InversionCoordinates B σ → F)
local notation "μx" => (Measure.pi (fun _ : InversionCoordinates B σ => μ.measure))
local notation "xg" x:max g:max => (weylRepresentative F B σ)⁻¹ * inversionRadical F B σ x * g

omit [MeasurableSpace F] [BorelSpace F] in
private theorem borelSpace_leviUnitary
    [∀ n, MeasurableSpace (K[n, F])] [∀ n, BorelSpace (K[n, F])] :
    BorelSpace (LeviUnitary F B) :=
  @Pi.borelSpace (Fin B.length) (fun i => K[B.size i, F]) inferInstance
    (fun i => inferInstanceAs (TopologicalSpace (K[B.size i, F])))
    (fun i => inferInstanceAs (MeasurableSpace (K[B.size i, F])))
    (fun i => inferInstanceAs (SecondCountableTopology (K[B.size i, F])))
    (fun i => inferInstanceAs (BorelSpace (K[B.size i, F])))

section ProductTest

variable [∀ n, MeasurableSpace (K[n, F])] [∀ n, BorelSpace (K[n, F])]
  (ν : ∀ i : Fin B.length, Measure (K[B.size i, F]))
  [∀ i, IsProbabilityMeasure (ν i)] [∀ i, (ν i).IsOpenPosMeasure]

omit [MeasurableSpace F] [BorelSpace F] in
private theorem eq_integral_of_product_tests
    {Z : Type} [TopologicalSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    {η : Measure Z} [SFinite η] {Φ : Z × LeviUnitary F B → ℂ} (hΦ : Continuous Φ)
    {M : Z → ℝ} (hM : Integrable M η) (hb : ∀ q x, ‖Φ (x, q)‖ ≤ M x)
    (φ : C(LeviUnitary F B, ℂ))
    (htest : ∀ w : ∀ i, C(K[B.size i, F], ℂ), (∀ i, IsFiniteVector leftRegular (w i)) →
      (∫ q, compactProductWeight w q * φ q ∂(Measure.pi ν)) =
        ∫ x, ∫ q, compactProductWeight w q * Φ (x, q) ∂(Measure.pi ν) ∂η)
    (q : LeviUnitary F B) : φ q = ∫ x, Φ (x, q) ∂η := by
  let : ∀ i : Fin B.length, CompactSpace (K[B.size i, F]) := fun _ => compactSpace_unitaryMatrices
  let : BorelSpace (LeviUnitary F B) := borelSpace_leviUnitary
  let J (q : LeviUnitary F B) := ∫ x, Φ (x, q) ∂η
  have hJ : Continuous J := continuous_integral_of_slice_bound hΦ hM hb
  let ψ : C(LeviUnitary F B, ℂ) := ⟨fun q => φ q - J q, φ.continuous.sub hJ⟩
  have hψ (w : ∀ i, C(K[B.size i, F], ℂ)) (hw : ∀ i, IsFiniteVector leftRegular (w i)) :
      (∫ q, compactProductWeight w q * ψ q ∂(Measure.pi ν)) = 0 := by
    have hvalue := (htest w hw).trans
      (integral_compactTest_exchange (X := LeviUnitary F B) (ν := Measure.pi ν) hΦ hM hb
        (compactProductWeight w).continuous).2.symm
    have hI : Integrable (fun q => compactProductWeight w q * φ q) (Measure.pi ν) :=
      ((compactProductWeight w).continuous.mul φ.continuous).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hI' : Integrable (fun q => compactProductWeight w q * J q) (Measure.pi ν) :=
      ((compactProductWeight w).continuous.mul hJ).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    change (∫ q, compactProductWeight w q * (φ q - J q) ∂(Measure.pi ν)) = 0
    simp only [mul_sub, integral_sub hI hI', hvalue, J, sub_self]
  exact sub_eq_zero.mp (eq_zero_of_integral_compactProductWeight ν ψ hψ q)

end ProductTest

omit [MeasurableSpace F] [BorelSpace F] in
private theorem slice_at_one (A : BlockShape N) (s : Fin A.length → ℂ)
    (f : GL N F → ℂ) (g : GL N F) : slice A s f g 1 = f g := by
  rw [slice, PrincipalSeries.inducingCharacter_one, inv_one, one_mul, map_one, one_mul]

omit [MeasurableSpace F] [BorelSpace F] in
private theorem unitaryLevi_one : unitaryLevi (1 : LeviUnitary F B) = 1 :=
  funext fun _ => map_one Unitary.toUnits

private def permutedLevi (m : B.Levi F) : (Bσ).Levi F := fun i => m (σ⁻¹ i)

omit [MeasurableSpace F] [BorelSpace F] in
private theorem permutedLevi_one : permutedLevi σ (1 : B.Levi F) = 1 := by
  funext i
  change (1 : B.Levi F) (σ⁻¹ i) = (1 : (Bσ).Levi F) i
  rw [Pi.one_apply, Pi.one_apply]

omit [MeasurableSpace F] [BorelSpace F] in
private theorem continuous_permutedLevi : Continuous (permutedLevi (F := F) σ) := by
  apply continuous_pi
  intro i
  change Continuous (fun m : B.Levi F => m (σ⁻¹ i))
  exact continuous_apply _

omit [MeasurableSpace F] [BorelSpace F] in
private theorem continuous_slice_at (A : BlockShape N) (s : Fin A.length → ℂ)
    {h : GL N F → ℂ} (hh : Continuous h) (g : GL N F) : Continuous (slice A s h g) := by
  let e (m : A.Levi F) : GL N F × A.Levi F := (g, m)
  change Continuous ((fun p : GL N F × A.Levi F => slice A s h p.1 p.2) ∘ e)
  have he : Continuous e := continuous_const.prodMk continuous_id
  exact (continuous_slice_eval (F := F) (B := A) s hh).comp he

private def compactPermutedSlice (s : Fin B.length → ℂ) {h : GL N F → ℂ}
    (hh : Continuous h) (g : GL N F) : C(LeviUnitary F B, ℂ) :=
  ⟨fun q => slice Bσ (σs s) h g (permutedLevi σ (unitaryLevi q)), by
    change Continuous ((slice Bσ (σs s) h g ∘ permutedLevi σ) ∘ unitaryLevi)
    exact ((continuous_slice_at Bσ (σs s) hh g).comp (continuous_permutedLevi σ)).comp
      continuous_unitaryLevi⟩

omit [MeasurableSpace F] [BorelSpace F] in
private theorem compactPermutedSlice_apply (s : Fin B.length → ℂ) {h : GL N F → ℂ}
    (hh : Continuous h) (g : GL N F) (q : LeviUnitary F B) :
    compactPermutedSlice σ s hh g q =
      slice Bσ (σs s) h g (fun i => unitaryLevi q (σ⁻¹ i)) := rfl

omit [MeasurableSpace F] [BorelSpace F] in
private theorem compactPermutedSlice_one (s : Fin B.length → ℂ) {h : GL N F → ℂ}
    (hh : Continuous h) (g : GL N F) : compactPermutedSlice σ s hh g 1 = h g := by
  change slice Bσ (σs s) h g (permutedLevi σ (unitaryLevi 1)) = h g
  rw [unitaryLevi_one, permutedLevi_one, slice_at_one]

section ProductTest

variable [∀ n, MeasurableSpace (K[n, F])] [∀ n, BorelSpace (K[n, F])]
  (ν : ∀ i : Fin B.length, Measure (K[B.size i, F]))
  [∀ i, IsProbabilityMeasure (ν i)] [∀ i, (ν i).IsOpenPosMeasure]

private theorem inversionIntegral_eq_of_product_tests
    (s : Fin B.length → ℂ) {f h : GL N F → ℂ} (hf : Continuous f) (hh : Continuous h)
    (g : GL N F) {M : Y → ℝ} (hM : Integrable M μx)
    (hMb : ∀ q : LeviUnitary F B, ∀ x : Y, ‖slice B s f (xg x g) (unitaryLevi q)‖ ≤ M x)
    (htest : ∀ w : ∀ i, C(K[B.size i, F], ℂ), (∀ i, IsFiniteVector leftRegular (w i)) →
      (∫ q, compactProductWeight w q * slice Bσ (σs s) h g (fun i => unitaryLevi q (σ⁻¹ i))
        ∂(Measure.pi ν)) =
      ∫ x : Y, ∫ q, compactProductWeight w q * slice B s f (xg x g) (unitaryLevi q)
        ∂(Measure.pi ν) ∂μx) :
    Integrable (fun x : Y => f (xg x g)) μx ∧ (∫ x : Y, f (xg x g) ∂μx) = h g := by
  have hcont := continuous_inversionSlice (B := B) s σ hf continuous_unitaryLevi g
  have hz := eq_integral_of_product_tests ν hcont hM hMb (compactPermutedSlice σ s hh g)
    (by simpa only [compactPermutedSlice_apply] using htest) 1
  have hsource (x : Y) : slice B s f (xg x g) (unitaryLevi 1) = f (xg x g) := by
    rw [unitaryLevi_one, slice_at_one]
  have hc : Continuous fun x : Y => f (xg x g) :=
    hf.comp ((continuous_const.mul (continuous_inversionRadical B σ)).mul continuous_const)
  refine ⟨hM.mono' hc.aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_), ?_⟩
  · rw [← hsource x]
    exact hMb 1 x
  · calc
      _ = ∫ x : Y, slice B s f (xg x g) (unitaryLevi 1) ∂μx :=
        integral_congr_ae (Filter.Eventually.of_forall fun x => (hsource x).symm)
      _ = compactPermutedSlice σ s hh g 1 := hz.symm
      _ = h g := compactPermutedSlice_one σ s hh g

end ProductTest

private theorem slice_refinedInversionIntegral
    (s : Fin B.length → ℂ) {f h : GL N F → ℂ} (hf : Continuous f)
    (hI : ∀ g, h g = ∫ y : InversionCoordinates (B.flatten C) τ → F,
      f ((weylRepresentative F (B.flatten C) τ)⁻¹ * inversionRadical F (B.flatten C) τ y * g)
        ∂(Measure.pi fun _ => μ.measure))
    (g : GL N F) (m : B.Levi F) :
    slice Bσ (σs s) h g (fun i => m (σ⁻¹ i)) = ∫ x : Y, slice B s f (xg x g) m ∂μx := by
  have hfun : h = fun a : GL N F => ∫ x : Y, f (xg x a) ∂μx := by
    funext a
    refine (hI a).trans ?_
    rw [weylRepresentative_refinedPermutation B C σ F]
    exact integral_inversionRadical_refinedPermutation B C σ μ.measure
      (fun n => f ((weylRepresentative F B σ)⁻¹ * n * a))
  rw [hfun]
  exact slice_inversionIntegral (B := B) (σ := σ) μ.measure s hf g m

section ForwardTransfer

variable (E : ∀ i, (π i).KFinite →ₗ[ℂ] inducedKFinite (δ i) (fun j => (v i j : ℂ)))
  (hE : ∀ i, E i ∈ HarishChandraPair.coefficientIntertwiners
    (π i).gkRep (π i).gkLie (inducedRep (δ i) fun j => (v i j : ℂ))
    (inducedLie (δ i) fun j => (v i j : ℂ)))

local notation "D₁" s => refinementForwardTransferData π C δ v s E hE
local notation "D₂" s => refinementForwardTransferData πσ (permutedRefinement B C σ)
  (fun i => δ (σ⁻¹ i)) (fun i => v (σ⁻¹ i)) (σs s) (fun i => E (σ⁻¹ i)) (fun i => hE (σ⁻¹ i))

section WeightedIntegral

variable [∀ n, MeasurableSpace (K[n, F])] [∀ n, BorelSpace (K[n, F])]
  (ν : ∀ i : Fin B.length, Measure (K[B.size i, F])) [∀ i, IsFiniteMeasure (ν i)]
  [∀ i, (ν i).IsMulLeftInvariant]

private theorem refinement_forward_integral_test
    (hπ : ∀ i, (π i).IsIrreducibleAdmissible) (hinj : ∀ i, Function.Injective (E i))
    (s : Fin B.length → ℂ) (f : inducedKFinite π s) (h : inducedKFinite πσ (σs s))
    (g : GL N F) (hf' : Continuous ((D₁ s).transfer κ f))
    (hmaj : ∀ t₀ : LeviUnitary F B → B.Levi F, Continuous t₀ →
      ∃ M : Y → ℝ, Integrable M μx ∧ ∀ q x,
        ‖slice B s ((D₁ s).transfer κ f) (xg x g) (t₀ q)‖ ≤ M x)
    (hφ' : ∀ m : B.Levi F,
      slice Bσ (σs s) ((D₂ s).transfer κ h) g (fun i => m (σ⁻¹ i)) =
        ∫ x : Y, slice B s ((D₁ s).transfer κ f) (xg x g) m ∂μx)
    (w : ∀ i, C(K[B.size i, F], ℂ)) (hw : ∀ i, IsFiniteVector leftRegular (w i)) :
    (∫ q, compactProductWeight w q * slice Bσ (σs s) h.val g (fun i => unitaryLevi q (σ⁻¹ i))
      ∂(Measure.pi ν)) =
      ∫ x : Y, ∫ q, compactProductWeight w q * slice B s f.val (xg x g) (unitaryLevi q)
        ∂(Measure.pi ν) ∂μx := by
  classical
  let : ∀ i : Fin B.length, CompactSpace (K[B.size i, F]) := fun _ => compactSpace_unitaryMatrices
  let : BorelSpace (LeviUnitary F B) := borelSpace_leviUnitary
  let f' : GL N F → ℂ := (D₁ s).transfer κ f
  let φ' (m : B.Levi F) := slice Bσ (σs s) ((D₂ s).transfer κ h) g (fun i => m (σ⁻¹ i))
  obtain ⟨r, p, a, ha⟩ := exists_refinementCompactTestExpansion ν w π C δ v E hE s hπ hinj hw
  let b (j : ∀ i, Fin (r i)) : B.Levi F := fun i => p i (j i)
  let z (j : ∀ i, Fin (r i)) : ℂ := ∏ i, a i (j i)
  let S (j : ∀ i, Fin (r i)) (x : Y) := leviCompactTest ν w (slice B s f' (xg x g)) (b j) 1
  have hswap (j : ∀ i, Fin (r i)) :
      Integrable (S j) μx ∧ leviCompactTest ν w φ' (b j) 1 = ∫ x, S j x ∂μx := by
    have ht : Continuous fun q : LeviUnitary F B => b j * unitaryLevi q :=
      continuous_const.mul continuous_unitaryLevi
    obtain ⟨M, hM, hb⟩ := hmaj _ ht
    have he := integral_compactTest_exchange (X := LeviUnitary F B) (ν := Measure.pi ν)
      (continuous_inversionSlice (B := B) s σ hf' ht g) hM hb (compactProductWeight w).continuous
    refine ⟨by simpa only [S, leviCompactTest, mul_one] using he.1, ?_⟩
    change (∫ q, compactProductWeight w q * φ' (b j * unitaryLevi q * 1)
      ∂(Measure.pi ν)) = ∫ x, S j x ∂μx
    simp_rw [mul_one, show ∀ m, φ' m = _ from hφ']
    simpa only [S, leviCompactTest, mul_one] using he.2
  have hsource (x : Y) :
      ∑ j, z j * S j x = leviCompactTest ν w (slice B s f.val (xg x g)) 1 1 :=
    (refinementForwardTransfer_compactTest ν w π C δ v E hE s κ p a ha f (xg x g)).symm
  calc
    _ = ∑ j, z j * leviCompactTest ν w φ' (b j) 1 := by
      simpa only [leviCompactTest, one_mul, mul_one] using
        refinementForwardPermutedTransfer_compactTest ν w π C δ v E hE s κ σ p a ha h g
    _ = ∫ x, ∑ j, z j * S j x ∂μx := by
      simp_rw [fun j => (hswap j).2, ← integral_const_mul]
      exact (integral_finsetSum _ (fun j _ => (hswap j).1.const_mul (z j))).symm
    _ = _ := by simp_rw [hsource, leviCompactTest, one_mul, mul_one]

end WeightedIntegral

private theorem refinement_forward_integral_at
    (hπ : ∀ i, (π i).IsIrreducibleAdmissible) (hinj : ∀ i, Function.Injective (E i))
    (s : Fin B.length → ℂ) (f : inducedKFinite π s) (h : inducedKFinite πσ (σs s))
    (g : GL N F) (hf' : Continuous ((D₁ s).transfer κ f))
    (hmaj : ∀ t₀ : LeviUnitary F B → B.Levi F, Continuous t₀ →
      ∃ M : Y → ℝ, Integrable M μx ∧ ∀ q x, ‖slice B s f.val (xg x g) (t₀ q)‖ ≤ M x)
    (hmaj' : ∀ t₀ : LeviUnitary F B → B.Levi F, Continuous t₀ →
      ∃ M : Y → ℝ, Integrable M μx ∧ ∀ q x,
        ‖slice B s ((D₁ s).transfer κ f) (xg x g) (t₀ q)‖ ≤ M x)
    (hφ' : ∀ m : B.Levi F,
      slice Bσ (σs s) ((D₂ s).transfer κ h) g (fun i => m (σ⁻¹ i)) =
        ∫ x : Y, slice B s ((D₁ s).transfer κ f) (xg x g) m ∂μx) :
    Integrable (fun x : Y => f.val (xg x g)) μx ∧ (∫ x : Y, f.val (xg x g) ∂μx) = h.val g := by
  let : ∀ n : ℕ, MeasurableSpace (K[n, F]) := fun _ => borel _
  let : ∀ n : ℕ, BorelSpace (K[n, F]) := fun _ => ⟨rfl⟩
  let : ∀ n : ℕ, CompactSpace (K[n, F]) := fun _ => compactSpace_unitaryMatrices
  let ν (i : Fin B.length) : Measure (K[B.size i, F]) := Measure.haarMeasure ⊤
  let : ∀ i, (ν i).IsMulLeftInvariant := fun _ => Measure.isMulLeftInvariant_haarMeasure _
  let : ∀ i, (ν i).IsOpenPosMeasure := fun i =>
    inferInstanceAs (Measure.haarMeasure
      (⊤ : TopologicalSpace.PositiveCompacts (K[B.size i, F]))).IsOpenPosMeasure
  let : ∀ i, IsProbabilityMeasure (ν i) := fun i => ⟨by
    simpa only [TopologicalSpace.PositiveCompacts.coe_top] using
      (Measure.haarMeasure_self
        (K₀ := (⊤ : TopologicalSpace.PositiveCompacts (K[B.size i, F]))))⟩
  obtain ⟨M, hM, hMb⟩ := hmaj unitaryLevi continuous_unitaryLevi
  exact inversionIntegral_eq_of_product_tests σ μ ν s f.2.1.1.continuous h.2.1.1.continuous
    g hM hMb (refinement_forward_integral_test π C δ v κ σ μ E hE ν hπ hinj s f h g hf' hmaj' hφ')

set_option maxHeartbeats 2000000 in
/-- In a common chamber, the refined standard integral identity between the transfers of
two coarse sections implies the coarse standard integral identity between those sections. -/
theorem exists_refinementForwardIntegralPullback
    (hπ : ∀ i, (π i).IsIrreducibleAdmissible) (hδ : ∀ i j, (δ i j).IsIrreducibleAdmissible)
    (hinj : ∀ i, Function.Injective (E i)) :
    ∃ c : ℝ, ∀ s : Fin B.length → ℂ,
      (∀ ij ∈ permutationInversions B.length σ, c < (s ij.1).re - (s ij.2).re) →
      ∀ (f : inducedKFinite π s) (h : inducedKFinite πσ (σs s)),
        (∀ g, (D₂ s).transfer κ h g =
          ∫ y : InversionCoordinates (B.flatten C) τ → F,
            (D₁ s).transfer κ f ((weylRepresentative F (B.flatten C) τ)⁻¹ *
              inversionRadical F (B.flatten C) τ y * g) ∂(Measure.pi fun _ => μ.measure)) →
        ∀ g, Integrable (fun x : InversionCoordinates B σ → F =>
            f.val ((weylRepresentative F B σ)⁻¹ * inversionRadical F B σ x * g))
            (Measure.pi fun _ => μ.measure) ∧
          (∫ x : InversionCoordinates B σ → F,
            f.val ((weylRepresentative F B σ)⁻¹ * inversionRadical F B σ x * g)
              ∂(Measure.pi fun _ => μ.measure)) = h.val g := by
  classical
  choose d hd hbound using fun i => (π i).exists_uniform_heightBound (hπ i)
  choose d' hd' hbound' using fun i => exists_uniform_induced_heightBound
    (δ i) (fun j => (v i j : ℂ)) (hδ i)
  obtain ⟨c, hmaj⟩ := exists_integrable_slice_majorant μ B σ (∑ i, d i)
    (Finset.sum_nonneg fun i _ => hd i)
  obtain ⟨c', hmaj'⟩ := exists_integrable_slice_majorant μ B σ (∑ i, d' i)
    (Finset.sum_nonneg fun i _ => hd' i)
  refine ⟨max c c', fun s hs f h hI' g => ?_⟩
  let forward := D₁ s
  let f' : GL N F → ℂ := forward.transfer κ f
  have hf'mem : f' ∈ inducedKFinite D (t s) :=
    forward.transfer_mem_flattenedInduced C δ v κ f.2
  have hf : Continuous (f.val : GL N F → ℂ) := f.2.1.1.continuous
  have hf' : Continuous f' := hf'mem.1.1.continuous
  obtain ⟨H, hH, hb⟩ := exists_uniform_slice_heightBound s
    (fun i => (π i).KFinite) d hd hbound hf f.2.2
    (fun _ hk => forward.slice_mem_of_mem_compact f.2 hk)
  obtain ⟨H', hH', hb'⟩ := exists_uniform_slice_heightBound s
    (fun i => inducedKFinite (δ i) (fun j => (v i j : ℂ))) d' hd' hbound' hf' hf'mem.2
    (fun k hk => by
      change slice B s (forward.transfer κ f) k ∈ _
      rw [forward.slice_transfer_of_mem κ f.2 hk]
      exact tensorOp_mem forward.mem_L (forward.slice_mem_of_mem_compact f.2 hk))
  have hU (u : GL N F) (hu : u ∈ B.unipotentSubgroup F) (a : GL N F) : f' (u * a) = f' a :=
    forward.transfer_unipotent κ f.2 hu a
  let : ∀ n : ℕ, CompactSpace (K[n, F]) := fun _ => compactSpace_unitaryMatrices
  exact refinement_forward_integral_at π C δ v κ σ μ E hE hπ hinj s f h g hf'
    (fun _ ht => hmaj s (fun ij hij => (le_max_left c c').trans_lt (hs ij hij))
      hf (forward.invariant _ f.2) H hH hb ht g)
    (fun _ ht => hmaj' s (fun ij hij => (le_max_right c c').trans_lt (hs ij hij))
      hf' hU H' hH' hb' ht g)
    (slice_refinedInversionIntegral C σ μ s hf' hI' g)

end ForwardTransfer

section Equivalence

variable (E : ∀ i, (π i).KFinite ≃ₗ[ℂ] inducedKFinite (δ i) (fun j => (v i j : ℂ)))
  (hE : ∀ i, (E i).toLinearMap ∈ HarishChandraPair.coefficientIntertwiners
    (π i).gkRep (π i).gkLie (inducedRep (δ i) fun j => (v i j : ℂ))
    (inducedLie (δ i) fun j => (v i j : ℂ)))
  (κᵢ : ∀ i, CompactFactor F (B.size i))

local notation "T₁" => (fun s => refinementEquiv π C δ v E hE s κ κᵢ)
local notation "T₂" => refinementTargetEquiv π C δ v E hE κ κᵢ σ

/-- If the refined map represents the refined standard integral, the map transported through
the induction-in-stages equivalences represents the coarse standard integral in a common chamber. -/
theorem exists_refinementIntegralPullback
    (hπ : ∀ i, (π i).IsIrreducibleAdmissible) (hδ : ∀ i j, (δ i j).IsIrreducibleAdmissible) :
    ∃ c : ℝ, ∀ s : Fin B.length → ℂ,
      (∀ ij ∈ permutationInversions B.length σ, c < (s ij.1).re - (s ij.2).re) →
      ∀ (A : InducedMap π s πσ (σs s))
        (A' : InducedMap D (t s) (permutedBlocks τ D) (permutedParameter τ (t s))),
        (∀ f, T₂ s (A.val f) = A'.val (T₁ s f)) →
        IsIntertwiningIntegral μ τ D (t s) A' → IsIntertwiningIntegral μ σ π s A := by
  obtain ⟨c, hc⟩ := exists_refinementForwardIntegralPullback π C δ v κ σ μ
    (fun i => (E i).toLinearMap) hE hπ hδ (fun i => (E i).injective)
  refine ⟨c, fun s hs A A' hA hA' f => hc s hs f (A.val f) ?_⟩
  intro g
  have ht := congrFun (refinementTargetEquiv_apply_coe π C δ v E hE κ κᵢ σ s (A.val f)) g
  rw [hA f] at ht
  exact ht.symm.trans (hA' (T₁ s f) g).2.symm

end Equivalence

end Langlands.NormalizedIntertwining.Archimedean
