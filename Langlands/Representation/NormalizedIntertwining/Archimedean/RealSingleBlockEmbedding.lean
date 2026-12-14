import Langlands.Representation.NormalizedIntertwining.Archimedean.RealExteriorTranslationOrders
import Langlands.Representation.NormalizedIntertwining.Archimedean.RealSingleSegmentTranslation

/-! # Exterior tensor embedding for a translated real segment block -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean
open Langlands.Archimedean Langlands.Archimedean.HarishChandraPair
open Langlands.RealReductive Langlands.GeneralLinear Langlands.Geometric
open Langlands.GroupScheme.GeneralLinear Langlands.Automorphic Langlands.Automorphic.ComplexPlaceParameter
open VoganThetaParabolic
open scoped TensorProduct
attribute [local instance 100] LieRing.ofAssociativeRing

/-- The compact-finite part of an individual real block in the real pair. -/
abbrev realBlockPairModule {n : ℕ} (b : Block ℝ n) : ModuleRep.{0,0,0} (glReal n).harishChandraPair where
  Space := b.KFinite
  groupAction := b.gkRep.comp (toUnitaryMatrix (glReal n) (glReal_mem_maximalCompact_iff n))
  lieAction := b.gkLie.comp (complexInclusion (glReal n))
  isGKModule := Block.isGKModule_comp (glReal n) (glReal_mem_maximalCompact_iff n) (glReal.toUnits_apply n) b

theorem realBlockTensorEmbedding_of_projection {n : ℕ} (X H : Block ℝ n)
    (F : ModuleRep.{0,0,0} (glReal n).harishChandraPair)
    {χ : (glReal n).envelopingCenter →ₐ[ℂ] ℂ}
    (hp : RealSegmentCentralProjection χ (realBlockPairModule H)
      ((realBlockPairModule X).tensorProduct F (fun _ _ h => (show (glReal n).IsPairTangent _ _ from h).1))) :
    RealBlockTensorEmbedding X H F := by
  obtain ⟨_,i,q,_,hi,_,hqi,_⟩ := hp
  refine ⟨i, ?_, fun k x => hi.1 (realCompactMap n k) x, fun a x => hi.2 (realBlockDirection a) x⟩
  exact Function.LeftInverse.injective (g := q) (fun x => DFunLike.congr_fun hqi x)

namespace SingleTranslation
variable {r : ℕ} (hr : 0 < r) (m : ℕ) (X H : Block ℝ (r+r))

abbrev frame (r : ℕ) : TranslationFrame (r+r) :=
  ⟨mergedComplexLeviPairing r, mergedComplexLeviPairing_involutive r⟩

/-- Simultaneous realizations for a higher and a lower parameter block,
using a line and its tensor with the extremal line. -/
def RealSingleBlockRealizations : Prop :=
  ∃ (b t : ℝ) (c : Fin 2 → ℂ) (Q : VoganThetaParabolic (glReal (r+r)))
    (hQ : ∀ A, A ∈ Q.lie ↔ (glRealPairedLieMatrix (mergedComplexLeviPairing r)
      (mergedComplexLeviPairing_involutive r) A).BlockTriangular (OrderDual.toDual ∘ mergedComplexLeviGrade r))
    (α : Q.levi.group.complexLieAlgebra →ₗ⁅ℂ⁆ ℂ) (D : ModuleRep.{0,0,0} Q.parabolicPair) (j : ℕ),
    let σ := mergedComplexLeviPairing r
    let hσ := mergedComplexLeviPairing_involutive r
    let e := mergedComplexLeviGrade r
    let d := realSegmentTranslationParabolicDiagonal e σ hσ Q hQ
    let C := realSegmentExtremalCoefficient (m := m) σ hσ e (mergedComplexLeviGrade_reversed r) Q hQ
      (half hr 0) (half hr 1) (disjoint hr) (grade_order hr)
    0 ≤ t ∧ (c 0).re = b-t-m+1/2 ∧ (c 1).re = b+t+m-r+1/2 ∧
    (∀ A : Q.lie, glRealPairedLieMatrix σ hσ (Q.levi.complexInclusion (Q.projection A)) =
      blockDiagonalPart ℂ e (glRealPairedLieMatrix σ hσ A.val)) ∧
    (∀ i, α (Q.projection (d (Pi.single i 1))) = c (blockIndex (shape hr) i)) ∧
    Nonempty (D.Space ≃ₗ[ℂ] ℂ) ∧ (∀ A x, D.lieAction A x = α (Q.projection A) • x) ∧
    IsCohomologicallyInducedFromTwist Q.coinductionMap Q.zuckermanMap j D (realBlockPairModule X) ∧
    IsCohomologicallyInducedFromTwist Q.coinductionMap Q.zuckermanMap j
      (D.tensorProduct C (fun _ _ h => Q.intermediateTangent_one h)) (realBlockPairModule H)

/-- Single-block embedding for the actual compact-finite spaces. -/
def RealSingleBlockEmbeddingStatement : Prop :=
  RealSingleBlockRealizations hr m X H → RealBlockTensorEmbedding X H ((frame r).pair r m)

theorem realSingleBlockEmbedding : RealSingleBlockEmbeddingStatement hr m X H := by
  rintro ⟨b,t,c,Q,hQ,α,D,j,ht,h₀,h₁,hProj,hα,hl,hD,hX,hH⟩
  exact realBlockTensorEmbedding_of_projection X H _ (realSingleSegmentTranslation hr m b t c Q hQ α D j
    (realBlockPairModule H) (realBlockPairModule X) ht h₀ h₁ hProj hα hl hD hX hH)

#check RealSingleBlockEmbeddingStatement
end SingleTranslation

/-- A degree-zero block stays fixed. A positive degree uses two equal halves. -/
def RealBlockExteriorShift {n : ℕ} (p m : ℕ) (X H : Block ℝ n) : Prop :=
  (p = 0 ∧ X = H) ∨ ∃ (hp : 0 < p) (e : n = p+p),
    SingleTranslation.RealSingleBlockRealizations hp m (e ▸ X) (e ▸ H)

theorem RealBlockExteriorShift.embedding {n p m : ℕ} {X H : Block ℝ n}
    (h : RealBlockExteriorShift p m X H) :
    ∃ u : TranslationFrame n, RealBlockTensorEmbedding X H (u.pair p m) := by
  rcases h with ⟨rfl,rfl⟩ | ⟨hp,rfl,h⟩
  · let u : TranslationFrame n := ⟨Equiv.refl _, fun _ => rfl⟩
    exact ⟨u,realBlockTensorEmbedding_zero u m X⟩
  · exact ⟨_,SingleTranslation.realSingleBlockEmbedding hp m X H h⟩

end Langlands.NormalizedIntertwining.Archimedean
