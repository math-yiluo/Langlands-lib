import Langlands.Representation.NormalizedIntertwining.Adjoint
import Langlands.Representation.NormalizedIntertwining.CocycleInputs
import Langlands.Representation.NormalizedIntertwining.IdentityPresentation
import Langlands.Representation.NormalizedIntertwining.NormalizedComposition
import Langlands.Representation.Tensor.UnitaryProof

/-! # The compact norm of a regular adjacent value -/

noncomputable section

namespace Langlands.NormalizedIntertwining

open GeneralLinear HarmonicAnalysis MeasureTheory FiniteTensor.InvariantPositiveFormProof
open scoped ComplexConjugate

universe uF uV

variable {p N : ℕ} [hp : Fact p.Prime] {F : PadicField.{uF} p} {B : BlockShape N}
  {T : F.TopologicalData}

/-- Pull back a tensor inner product along the permutation of the block factors. -/
@[instance_reducible]
def permutedTensorCoreComap {π : Blocks.{uF, uV} T B} (σ : Equiv.Perm (Fin B.length))
    (b : InnerProductSpace.Core ℂ (BlockTensor T (permutedShape B σ) (permutedBlocks σ π))) :
    InnerProductSpace.Core ℂ (BlockTensor T B π) :=
  coreComap b (PiTensorProduct.reindex ℂ (fun i => (π i : Type uV)) σ).toLinearMap
    (LinearEquiv.injective _)

theorem permutedTensorCoreComap_inner {π : Blocks.{uF, uV} T B} (σ : Equiv.Perm (Fin B.length))
    (b : InnerProductSpace.Core ℂ (BlockTensor T (permutedShape B σ) (permutedBlocks σ π)))
    (v w : BlockTensor T B π) :
    (permutedTensorCoreComap σ b).inner v w =
      b.inner (PiTensorProduct.reindex ℂ (fun i => (π i : Type uV)) σ v)
        (PiTensorProduct.reindex ℂ (fun i => (π i : Type uV)) σ w) := rfl

local notation "T₀" => @PadicField.canonicalTopologicalData p hp F

variable {π : Blocks.{uF, max uF uV} F.canonicalTopologicalData B}
variable {ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier}
  {ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ}

private theorem exists_identity_presentation_eval (hunn : UnnormalizedPresentationExistence.{uF, uV})
    (hπ : ∀ i : Fin B.length, letI := F.canonicalTopologicalData.topology
      Representation.IsIrreducible (π i).representation ∧ (π i).IsAdmissible)
    (τ : Equiv.Perm (Fin B.length)) (hτ : τ = 1) :
    ∃ R : RationalFamily π (permutedBlocks τ π) id (permutedParameter τ),
      IsNormalizedPresentation.{uF, uV} F ψ ν τ π R ∧
        ∀ (s : Fin B.length → ℂ), R.IsRegularAt s ∧
          ∀ (f : induced F.canonicalTopologicalData B π s) (g : GeneralLinear N F.Carrier),
            @inducedEval.{uF, max uF uV} p hp F F.canonicalTopologicalData N (permutedShape B τ)
              (permutedBlocks τ π) (permutedParameter (B := B) τ s) (R.value s f) g =
              PiTensorProduct.reindex ℂ (fun i => (π i : Type (max uF uV))) τ
                (@inducedEval.{uF, max uF uV} p hp F F.canonicalTopologicalData N B π s f g) := by
  subst τ
  obtain ⟨R, hR⟩ := hunn p F ψ ν N B π hπ 1
  refine ⟨R, ⟨0, fun _ _ => (1, 0), R, ?_, hR, ?_⟩, ?_⟩
  · intro ij hij
    simp [permutationInversions_one] at hij
  · intro s
    simp [normalizingNumerator, normalizingDenominator, permutationInversions_one]
  · obtain ⟨c, hc⟩ := hR
    intro s
    obtain ⟨hs, hA⟩ := hc s (by simp [permutationInversions_one])
    refine ⟨hs, fun f g => ?_⟩
    let := (T₀).topology
    let : MeasurableSpace F.Carrier := borel _
    have hf := intertwiningIntegral_one_apply hA f
    change @inducedEval.{uF, max uF uV} p hp F T₀ N B π s (R.value s f) g =
      PiTensorProduct.reindex ℂ (fun i => (π i : Type (max uF uV))) (Equiv.refl _)
        (@inducedEval.{uF, max uF uV} p hp F T₀ N B π s f g)
    rw [PiTensorProduct.reindex_refl]
    exact congrArg (fun x => @inducedEval.{uF, max uF uV} p hp F T₀ N B π s x g) hf

variable {i j : Fin B.length}

local notation "σ" => Equiv.swap i j
local notation "Bσ" => permutedShape B σ
local notation "πσ" => permutedBlocks σ π

variable {P : RationalFamily π (permutedBlocks (Equiv.swap i j) π) id
    (permutedParameter (Equiv.swap i j))}
  {Q : RationalFamily (permutedBlocks (Equiv.swap i j) π)
    (permutedBlocks (B := permutedShape B (Equiv.swap i j)) (Equiv.swap i j)
      (permutedBlocks (Equiv.swap i j) π)) id
    (permutedParameter (B := permutedShape B (Equiv.swap i j)) (Equiv.swap i j))}

/-- The cleared adjacent inverse relation gives the identity on sections at common regular
points. The evaluation is written in the tensor indexed by the twice-permuted shape. -/
theorem adjacentValue_comp_eval
    (hinv : NormalizedAdjacentInverseStatement.{uF, uV})
    (hunn : UnnormalizedPresentationExistence.{uF, uV})
    (hπ : ∀ k : Fin B.length, letI := F.canonicalTopologicalData.topology
      Representation.IsIrreducible (π k).representation ∧ (π k).IsAdmissible)
    (hij : j.val = i.val + 1)
    (hP : IsNormalizedPresentation.{uF, uV} F ψ ν σ π P)
    (hQ : IsNormalizedPresentation.{uF, uV} F ψ ν (B := Bσ) σ πσ Q)
    {s : Fin B.length → ℂ} (hPs : P.IsRegularAt s)
    (hQs : Q.IsRegularAt (permutedParameter (B := B) σ s))
    (f : induced F.canonicalTopologicalData B π s) (g : GeneralLinear N F.Carrier) :
    @inducedEval.{uF, max uF uV} p hp F F.canonicalTopologicalData N (permutedShape B (σ * σ))
      (permutedBlocks (σ * σ) π) (permutedParameter (B := B) (σ * σ) s)
      (Q.value (permutedParameter (B := B) σ s) (P.value s f)) g =
      PiTensorProduct.reindex ℂ (fun k => (π k : Type (max uF uV))) (σ * σ)
        (@inducedEval.{uF, max uF uV} p hp F F.canonicalTopologicalData N B π s f g) := by
  obtain ⟨R, hR, hReval⟩ := exists_identity_presentation_eval (ψ := ψ) (ν := ν) hunn hπ
    (σ * σ) (Equiv.swap_mul_self i j)
  have hD : P.denAt s * Q.denAt (permutedParameter σ s) ≠ 0 := mul_ne_zero hPs hQs
  have h := hinv p F ψ ν N B π hπ i j hij P Q R hP hQ hR s
  have heq : R.value s = (Q.value (permutedParameter σ s)).comp (P.value s) :=
    (inv_smul_eq_of_cocycle h (hReval s).1 hD).trans
      (by rw [RationalFamily.value, RationalFamily.value, intertwiningMap_smul_comp_smul,
        mul_inv_rev])
  have hf := DFunLike.congr_fun heq f
  exact (congrArg (fun x => @inducedEval.{uF, max uF uV} p hp F T₀ N (permutedShape B (σ * σ))
    (permutedBlocks (σ * σ) π) (permutedParameter (B := B) (σ * σ) s) x g) hf.symm).trans
      ((hReval s).2 f g)

/-- At an imaginary parameter where both values are regular, the compact integral of the
target self-pairing equals that of the source self-pairing under tensor reindexing. -/
theorem adjacentValue_compact_self_inner
    (hadj : AdjointStatement.{uF, uV}) (hinv : NormalizedAdjacentInverseStatement.{uF, uV})
    (hunn : UnnormalizedPresentationExistence.{uF, uV})
    (hπ : ∀ k : Fin B.length, letI := F.canonicalTopologicalData.topology
      Representation.IsIrreducible (π k).representation ∧ (π k).IsAdmissible)
    (h : ∀ k : Fin B.length, letI := F.canonicalTopologicalData.topology
      InvariantPositiveForm (π k).representation)
    (hij : j.val = i.val + 1) (hP : IsNormalizedPresentation.{uF, uV} F ψ ν σ π P)
    (hQ : IsNormalizedPresentation.{uF, uV} F ψ ν (B := Bσ) σ πσ Q)
    (b : InnerProductSpace.Core ℂ (BlockTensor T₀ Bσ πσ))
    (hb : ∀ v w : ∀ k, (πσ k : Type (max uF uV)),
      b.inner (PiTensorProduct.tprod ℂ v) (PiTensorProduct.tprod ℂ w) =
        ∏ k, (h (σ⁻¹ k)).inner (v k) (w k))
    {s : Fin B.length → ℂ} (hs : ∀ k, (s k).re = 0)
    (hPs : P.IsRegularAt s) (hQs : Q.IsRegularAt (permutedParameter (B := B) σ s)) :
    letI := (T₀).topology
    letI := (T₀).generalLinearTopologicalGroup N
    letI : MeasurableSpace (maximalCompact T₀ N) := borel _
    ∀ (μ : Measure (maximalCompact T₀ N)), μ.IsHaarMeasure →
      ∀ f : induced F.canonicalTopologicalData B π s,
        let w (k : maximalCompact T₀ N) :=
          @inducedEval.{uF, max uF uV} p hp F F.canonicalTopologicalData N Bσ πσ
            (permutedParameter (B := B) σ s) (P.value s f) k.val
        let v (k : maximalCompact T₀ N) :=
          @inducedEval.{uF, max uF uV} p hp F F.canonicalTopologicalData N B π s f k.val
        (∫ k, b.inner (w k) (w k) ∂μ) =
          ∫ k, (permutedTensorCoreComap σ b).inner (v k) (v k) ∂μ := by
  let := (T₀).topology
  let := (T₀).generalLinearTopologicalGroup N
  let : MeasurableSpace (maximalCompact T₀ N) := borel _
  intro μ hμ f
  let : NormedAddCommGroup (BlockTensor T₀ Bσ πσ) := b.toNormedAddCommGroup
  let : InnerProductSpace ℂ (BlockTensor T₀ Bσ πσ) := InnerProductSpace.ofCore b.toCore
  have hstar : (fun k => -star (s k)) = s := by
    funext k
    apply Complex.ext <;> simp [hs]
  have ha := hadj p F ψ ν N B π hπ h σ (innerₛₗ ℂ) hb μ hμ s
  rw [hstar] at ha
  have hf := ha (P.value s) (Q.value (permutedParameter σ s))
    ⟨P, hP, hPs, rfl⟩ ⟨Q, hQ, hQs, rfl⟩ f (P.value s f)
  refine hf.trans (integral_congr_ae (ae_of_all _ fun k => ?_))
  let r := PiTensorProduct.reindex ℂ (fun k => (π k : Type (max uF uV))) σ
  let r' := PiTensorProduct.reindex ℂ (fun k => (πσ k : Type (max uF uV)))
    (σ⁻¹ : Equiv.Perm (Fin (Bσ).length))
  let v := @inducedEval.{uF, max uF uV} p hp F F.canonicalTopologicalData N B π s f k.val
  let w := @inducedEval.{uF, max uF uV} p hp F F.canonicalTopologicalData N
    (permutedShape B (σ * σ)) (permutedBlocks (σ * σ) π) (permutedParameter (B := B) (σ * σ) s)
    (Q.value (permutedParameter (B := B) σ s) (P.value s f)) k.val
  change b.inner (r'.symm w) (r v) = b.inner (r v) (r v)
  have hw : w = PiTensorProduct.reindex ℂ _ (σ * σ) v :=
    adjacentValue_comp_eval hinv hunn hπ hij hP hQ hPs hQs f k.val
  have hreindex : r' (r v) = PiTensorProduct.reindex ℂ _ (σ * σ) v :=
    PiTensorProduct.reindex_reindex (R := ℂ) σ σ v
  rw [hw, ← hreindex]
  exact congrArg (fun x => b.inner x (r v)) (r'.symm_apply_apply (r v))

end Langlands.NormalizedIntertwining
