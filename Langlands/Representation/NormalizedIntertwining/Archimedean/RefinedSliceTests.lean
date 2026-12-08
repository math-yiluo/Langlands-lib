import Langlands.Representation.NormalizedIntertwining.Archimedean.LeviCompactInterpolation
import Langlands.Representation.NormalizedIntertwining.Archimedean.RefinedFamily

/-! # Compact tests of slices under parabolic refinement -/

noncomputable section

open MeasureTheory
open scoped Manifold ContDiff Matrix.Norms.Operator

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean Langlands.CompactRepresentativeWeights Geometric
open BlockUniformGrowth FiniteVectors LeviTensor

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

attribute [local instance 100] LieRing.ofAssociativeRing

variable {F : Type} [RCLike F] {N : ℕ} {B : BlockShape N}

local notation "GL" => Langlands.GeneralLinear
local notation "K[" n "," R "]" => Matrix.unitaryGroup (Fin n) R

private theorem slice_eq_compactPart (s : Fin B.length → ℂ) (κ : CompactFactor F N)
    {f : GL N F → ℂ} (hU : ∀ u ∈ B.unipotentSubgroup F, ∀ h, f (u * h) = f h)
    (g : GL N F) :
    slice B s f g = inducingCharacter B s (κ.leviPart B g) •
      fun m => slice B s f (κ.part g) (m * κ.leviPart B g) := by
  funext m
  let p := B.leviInParabolic F m * κ.parabolicPart B g
  have hx : B.leviEmbedding F m * g = (p : GL N F) * κ.part g := by
    rw [show (p : GL N F) = B.leviEmbedding F m * κ.parabolicPart B g from rfl,
      mul_assoc, κ.parabolicPart_mul_part]
  obtain ⟨u, hu, hp⟩ := eq_unipotent_mul_leviEmbedding p
  have hproj : B.leviProjection F p = m * κ.leviPart B g := by
    simp only [p, map_mul, BlockShape.leviProjection_section, CompactFactor.leviPart]
  simp only [slice, Pi.smul_apply, smul_eq_mul, hx, hp, hproj, mul_assoc, hU u hu,
    inducingCharacter_mul]
  field_simp [inducingCharacter_ne_zero s m, inducingCharacter_ne_zero s (κ.leviPart B g)]

variable [∀ n, MeasurableSpace (K[n, F])] [∀ n, BorelSpace (K[n, F])]
  (ν : ∀ i : Fin B.length, Measure (K[B.size i, F])) [∀ i, IsFiniteMeasure (ν i)]
  (c : ∀ i : Fin B.length, C(K[B.size i, F], ℂ))

variable (π : Blocks F B) (C : BlockRefinement B) (δ : ∀ i, Blocks F (C i))
  (v : ∀ i, Fin (C i).length → ℝ)
  (E : ∀ i, (π i).KFinite →ₗ[ℂ] inducedKFinite (δ i) (fun j => (v i j : ℂ)))
  (hE : ∀ i, E i ∈ HarishChandraPair.coefficientIntertwiners
    (π i).gkRep (π i).gkLie (inducedRep (δ i) fun j => (v i j : ℂ))
    (inducedLie (δ i) fun j => (v i j : ℂ)))
  (s : Fin B.length → ℂ)

local notation "D₁" => refinementForwardTransferData π C δ v s E hE

/-- Choose compact interpolation points and coefficients from the fixed block data and
the test weights. They are independent of the induced section and its base point. -/
theorem exists_refinementCompactTestExpansion [∀ i, (ν i).IsMulLeftInvariant]
    (hπ : ∀ i, (π i).IsIrreducibleAdmissible) (hinj : ∀ i, Function.Injective (E i))
    (hc : ∀ i, IsFiniteVector leftRegular (c i)) :
    ∃ (r : Fin B.length → ℕ) (p : ∀ i, Fin (r i) → GL (B.size i) F)
      (b : ∀ i, Fin (r i) → ℂ),
        ∀ i, (π i).CompactTestExpansion (ν i) (c i) ((D₁).L i) (p i) (b i) := by
  classical
  have hex (i : Fin B.length) :
      ∃ (r : ℕ) (p : Fin r → GL (B.size i) F) (b : Fin r → ℂ),
        (π i).CompactTestExpansion (ν i) (c i) ((D₁).L i) p b := by
    let E₀ := (inducedKFinite (δ i) (fun j => (v i j : ℂ))).subtype.comp (E i)
    have hL (u : (π i).KFinite) : (D₁).L i u.val = E₀ u :=
      refinementForwardTransferData_L_apply π C δ v s E hE i u
    refine (π i).exists_compactTestExpansion (hπ i) (ν i) (c i) (hc i) E₀
      (Subtype.val_injective.comp (hinj i)) (fun u => (E i u).2.1.1) ?_ ?_ _ hL
    · intro X u
      rw [← hL, ← hL, blockDerivative_apply_coe]
      exact (D₁).derivative_L i _ u.2 X
    · intro k u m
      rw [← hL, ← hL]
      exact congrFun ((D₁).translate_L i _ u.2 _ k.2) m
  choose r p b hb using hex
  exact ⟨r, p, b, hb⟩

variable (κ : CompactFactor F N)

/-- Test a coarse slice at any base point by a fixed finite sum of tests of its
refinement at translated Levi points. -/
theorem refinementForwardTransfer_compactTest
    {r : Fin B.length → ℕ} (p : ∀ i, Fin (r i) → GL (B.size i) F) (b : ∀ i, Fin (r i) → ℂ)
    (hb : ∀ i, (π i).CompactTestExpansion (ν i) (c i) ((D₁).L i) (p i) (b i))
    (f : inducedKFinite π s) (g : GL N F) :
    leviCompactTest ν c (slice B s f g) 1 1 =
      ∑ j : (∀ i, Fin (r i)), (∏ i, b i (j i)) *
        leviCompactTest ν c (slice B s ((D₁).transfer κ f) g)
          (fun i => p i (j i)) 1 := by
  let a := κ.leviPart B g
  let φ := slice B s f (κ.part g)
  let z := inducingCharacter B s a
  have hφ : φ ∈ leviSpan (fun i => (π i).KFinite) :=
    (D₁).slice_mem_of_mem_compact f.2 (κ.part_mem g)
  have hex := leviCompactTest_eq_sum ν c π (D₁).L
    (fun i u hu => ((D₁).smooth_V i _ ((D₁).mem_L i u hu)).continuous) p b hb hφ a
  have htest (ψ : B.Levi F → ℂ) (m : B.Levi F) :
      leviCompactTest ν c (z • fun q => ψ (q * a)) m 1 = z * leviCompactTest ν c ψ m a := by
    simp only [leviCompactTest, Pi.smul_apply, smul_eq_mul, mul_one,
      mul_left_comm (compactProductWeight c _), integral_const_mul]
  rw [slice_eq_compactPart s κ ((D₁).invariant _ f.2) g,
    (D₁).transfer_slice_eq κ f.2 g, htest, hex, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  change z * ((∏ i, b i (j i)) * _) = (∏ i, b i (j i)) *
    leviCompactTest ν c (z • fun m => tensorOp (D₁).L φ (m * a)) (fun i => p i (j i)) 1
  rw [htest, mul_left_comm z]

omit [∀ n, BorelSpace (K[n, F])] in
/-- Reindex the product compact measure, weights and Levi arguments together. -/
theorem leviCompactTest_permuted (σ : Equiv.Perm (Fin B.length))
    (φ : (permutedShape B σ).Levi F → ℂ) (a b : B.Levi F) :
    leviCompactTest (B := permutedShape B σ) (fun i => ν (σ⁻¹ i)) (fun i => c (σ⁻¹ i))
      φ (fun i => a (σ⁻¹ i)) (fun i => b (σ⁻¹ i)) =
    leviCompactTest ν c (fun m => φ (fun i => m (σ⁻¹ i))) a b := by
  rw [leviCompactTest, leviCompactTest, ← (measurePreserving_piCongrLeft ν σ.symm).integral_comp']
  congr 1
  funext q
  let e := MeasurableEquiv.piCongrLeft (fun i => K[B.size i, F]) σ.symm
  let q' : (i : Fin B.length) → K[B.size (σ⁻¹ i), F] := q
  have he (i : Fin B.length) : e q' (σ⁻¹ i) = q' i :=
    MeasurableEquiv.piCongrLeft_apply_apply (β := fun j => K[B.size j, F]) σ.symm q' i
  have hw : compactProductWeight (B := permutedShape B σ) (fun i => c (σ⁻¹ i)) q =
      compactProductWeight c (e q') := by
    change (∏ i, c (σ⁻¹ i) (q' i)) = ∏ i, c i (e q' i)
    exact Fintype.prod_equiv σ.symm _ _ fun i => congrArg (c (σ⁻¹ i)) (he i).symm
  rw [hw]
  congr 2
  funext i
  exact congrArg (fun k : K[B.size (σ⁻¹ i), F] =>
    a (σ⁻¹ i) * Unitary.toUnits k * b (σ⁻¹ i)) (he i).symm

/-- The target test has the same expansion as the source test in source-indexed
Levi coordinates. -/
theorem refinementForwardPermutedTransfer_compactTest (σ : Equiv.Perm (Fin B.length))
    {r : Fin B.length → ℕ} (p : ∀ i, Fin (r i) → GL (B.size i) F) (b : ∀ i, Fin (r i) → ℂ)
    (hb : ∀ i, (π i).CompactTestExpansion (ν i) (c i) ((D₁).L i) (p i) (b i))
    (f : inducedKFinite (permutedBlocks σ π) (permutedParameter σ s)) (g : GL N F) :
    leviCompactTest ν c (fun m => slice (permutedShape B σ) (permutedParameter σ s) f g
      (fun i => m (σ⁻¹ i))) 1 1 =
      ∑ j : (∀ i, Fin (r i)), (∏ i, b i (j i)) *
        leviCompactTest ν c
          (fun m => slice (permutedShape B σ) (permutedParameter σ s)
            ((refinementForwardTransferData (permutedBlocks σ π) (permutedRefinement B C σ)
              (fun i => δ (σ⁻¹ i)) (fun i => v (σ⁻¹ i)) (permutedParameter σ s)
              (fun i => E (σ⁻¹ i)) (fun i => hE (σ⁻¹ i))).transfer κ f) g (fun i => m (σ⁻¹ i)))
          (fun i => p i (j i)) 1 := by
  let ν' (i : Fin B.length) := ν (σ⁻¹ i)
  let c' (i : Fin B.length) := c (σ⁻¹ i)
  let : ∀ i, IsFiniteMeasure (ν' i) := fun i => inferInstanceAs (IsFiniteMeasure (ν (σ⁻¹ i)))
  have hex := refinementForwardTransfer_compactTest (B := permutedShape B σ) ν' c'
    (permutedBlocks σ π) (permutedRefinement B C σ) (fun i => δ (σ⁻¹ i))
    (fun i => v (σ⁻¹ i)) (fun i => E (σ⁻¹ i)) (fun i => hE (σ⁻¹ i))
    (permutedParameter σ s) κ
    (r := fun i => r (σ⁻¹ i)) (fun i => p (σ⁻¹ i)) (fun i => b (σ⁻¹ i))
    (fun i => hb (σ⁻¹ i)) f g
  refine (leviCompactTest_permuted ν c σ _ 1 1).symm.trans (hex.trans ?_)
  symm
  refine Fintype.sum_equiv (Equiv.piCongrLeft' (fun i => Fin (r i)) σ) _ _ fun j => ?_
  exact congrArg₂ (· * ·) (σ.symm.prod_comp (fun i => b i (j i))).symm
    (leviCompactTest_permuted ν c σ _ (fun i => p i (j i)) 1).symm

end Langlands.NormalizedIntertwining.Archimedean
