import Langlands.Endoscopy.CoTempered.MixedPairInputs
import Langlands.Endoscopy.TwistedGL.RightRectangleSquares
import Langlands.Endoscopy.TwistedGL.PinnedPullbackProof
import Langlands.Representation.NormalizedIntertwining.RefinedLocalImage

/-! # Transport of twisted values along isomorphisms of the blocks -/

noncomputable section

namespace Langlands.Endoscopy.CoTempered

open GeneralLinear HarmonicAnalysis NormalizedIntertwining
open Langlands.LocalFactor CommonClosure

universe u v

namespace MixedOperators

section Twist

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : Extension F}
  (σ : E.field ≃ₐ[F.Carrier] E.field) (hσ : σ * σ = 1)
  (hc : letI := (fieldData F E).topology; Continuous σ)
  {N : ℕ} {D : BlockShape N}

local notation "𝕋" => fieldData F E
local notation "𝔼" => E.asPadicField (p := p)

/-- When `w` undoes the reversal of the blocks, the reversed shape permuted by `w` is `D`. -/
theorem permutedShape_reverse_eq {w : Equiv.Perm (Fin D.length)}
    (hw : ∀ i, (w⁻¹ i).rev = i) : permutedShape D.reverse w = D :=
  BlockShape.ext_of_size rfl fun i => congrArg D.size (hw i)

/-- When `w` undoes the reversal of the blocks, the pinned pullbacks permuted by `w` are the
blocks `π_i ∘ θ`. -/
theorem thetaBlocks_permuted_heq {w : Equiv.Perm (Fin D.length)} (hw : ∀ i, (w⁻¹ i).rev = i)
    (π : NormalizedIntertwining.Blocks.{u, max u v} 𝕋 D) :
    HEq (permutedBlocks (B := D.reverse) w
        (TwistedGL.thetaBlocks 𝔼 (K := F.Carrier) σ hσ hc D π))
      (twistedBlocks.{u,v} σ hσ hc π) := by
  have key : ∀ a b : Fin D.length, a = b →
      HEq (twistedBlocks.{u,v} σ hσ hc π a) (twistedBlocks.{u,v} σ hσ hc π b) := by
    rintro a _ rfl
    rfl
  exact blocks_heq_of_cast 𝕋 (permutedShape_reverse_eq hw) _ _ fun i => key _ _ (hw i)

set_option maxHeartbeats 2000000 in
/-- Twisted values are transported along isomorphisms `φ` of the blocks that are compatible
with the block equivalences: conjugating a twisted value by the induced isomorphism gives a
twisted value. -/
theorem isTwistedValue_transport (ψW : AdditiveCharacter F E)
    (ν : LocalFactor.PadicAbelian.SelfDualHaar 𝕋 ψW)
    {π₁ π₂ : NormalizedIntertwining.Blocks.{u, max u v} 𝕋 D}
    {s : Fin D.length → ℂ} {w : Equiv.Perm (Fin D.length)}
    (hw : ∀ i, (w⁻¹ i).rev = i)
    (φ : ∀ i, letI := (fieldData F E).topology
      (π₁ i).representation.Equiv (π₂ i).representation)
    {e₁ : TwistedGL.BlockEquivalences 𝕋 D (twistedBlocks.{u,v} σ hσ hc π₁) π₁}
    {e₂ : TwistedGL.BlockEquivalences 𝕋 D (twistedBlocks.{u,v} σ hσ hc π₂) π₂}
    (he : ∀ i x, φ i (e₁ i x) = e₂ i (φ i x))
    {U : induced 𝕋 D π₁ s ≃ₗ[ℂ] induced 𝕋 D π₁ s}
    (hU : TwistedGL.IsTwistedValue.{u,v,u} 𝔼 (K := F.Carrier) σ hσ hc ψW ν D
      (twistedBlocks.{u,v} σ hσ hc π₁) π₁ s w e₁ U) :
    TwistedGL.IsTwistedValue.{u,v,u} 𝔼 (K := F.Carrier) σ hσ hc ψW ν D
      (twistedBlocks.{u,v} σ hσ hc π₂) π₂ s w e₂
      ((TwistedGL.inducedBlockEquiv φ s).toLinearEquiv.symm.trans
        (U.trans (TwistedGL.inducedBlockEquiv φ s).toLinearEquiv)) := by
  let := (fieldData F E).topology
  let := NormalizedIntertwining.isTopologicalRing 𝕋
  obtain ⟨P₁, R₁, ⟨h, hπ₁, hs, A, hA, rfl⟩, hU⟩ := hU
  obtain ⟨P₂⟩ := (TwistedGL.pinnedPullback.{u, max u v, u} 𝔼 (K := F.Carrier) σ hσ hc D π₂ s).1
  let θ₁ := TwistedGL.thetaBlocks 𝔼 (K := F.Carrier) σ hσ hc D π₁
  let θ₂ := TwistedGL.thetaBlocks 𝔼 (K := F.Carrier) σ hσ hc D π₂
  let eθ : ∀ i, (θ₂ i).representation.Equiv (θ₁ i).representation :=
    fun i => (SmoothRep.pullbackEquiv (glTwistContinuous σ (D.size i.rev) hσ hc) (φ i.rev)).symm
  let τ₁ := twistedBlocks.{u,v} σ hσ hc π₁
  let τ₂ := twistedBlocks.{u,v} σ hσ hc π₂
  let g : ∀ i, (τ₁ i).representation.IntertwiningMap (τ₂ i).representation :=
    fun i => SmoothRep.pullbackMap (glTwistContinuous σ (D.size i) hσ hc) (φ i).toIntertwiningMap
  have hA₂ := TwistedGL.isNormalizedValue_conj 𝔼 ψW ν (B := D.reverse) (π' := θ₂) (π := θ₁)
    w eθ (TwistedGL.thetaParameter s) hA
  have hπ₂ := thetaBlocks_permuted_heq.{u,v} σ hσ hc hw π₂
  refine ⟨P₂, _, ⟨h, hπ₂, hs, _, hA₂, rfl⟩, ?_⟩
  intro f
  have hpin : inducedBlockMap (fun i => (eθ i).toIntertwiningMap) (TwistedGL.thetaParameter s)
      (P₂.equiv.toLinearEquiv f) = P₁.equiv.toLinearEquiv
        (inducedBlockMap (fun i => (φ i).symm.toIntertwiningMap) s f) := by
    apply induced_ext 𝕋
    intro k
    refine (congrArg (PiTensorProduct.map (fun i => (eθ i).toIntertwiningMap.toLinearMap))
      (P₂.eval f k)).trans ?_
    refine Eq.trans ?_ (P₁.eval (inducedBlockMap (fun i => (φ i).symm.toIntertwiningMap) s f) k).symm
    exact PiTensorProduct.map_reindex (fun i => (φ i).symm.toIntertwiningMap.toLinearMap)
      Fin.revPerm (inducedEval f (glTwist σ N hσ k))
  have hab : ∀ (i : Fin (D.reverse.length)) (j : Fin D.length), i.val = j.val →
      HEq (eθ (w⁻¹ i)).symm.toIntertwiningMap (g j) := by
    intro i j hij
    obtain rfl : (w⁻¹ i).rev = j := (hw i).trans (Fin.ext hij)
    exact heq_of_eq (Representation.IntertwiningMap.ext (LinearMap.ext fun x => rfl))
  have hblocks : (fun i => (e₂ i).toIntertwiningMap.comp (g i)) =
      (fun i => (φ i).toIntertwiningMap.comp (e₁ i).toIntertwiningMap) := by
    funext i
    exact Representation.IntertwiningMap.ext (LinearMap.ext fun x => (he i x).symm)
  let y := A (inducedBlockMap (fun i => (eθ i).toIntertwiningMap) (TwistedGL.thetaParameter s)
    (P₂.equiv.toLinearEquiv f))
  have hcast := TwistedGL.inducedCast_inducedBlockMap 𝕋 h hπ₁ hπ₂ hs
    (fun i => (eθ (w⁻¹ i)).symm.toIntertwiningMap) g hab y
  have hleft : U ((TwistedGL.inducedBlockEquiv φ s).toLinearEquiv.symm f) =
      TwistedGL.induceBlocks 𝕋 D τ₁ π₁ e₁ s (inducedCast 𝕋 h hπ₁ hs y) :=
    (hU _).trans (congrArg (fun z => TwistedGL.induceBlocks 𝕋 D τ₁ π₁ e₁ s
      (inducedCast 𝕋 h hπ₁ hs (A z))) hpin.symm)
  have hmid : inducedBlockMap (fun i => (φ i).toIntertwiningMap) s
        (TwistedGL.induceBlocks 𝕋 D τ₁ π₁ e₁ s (inducedCast 𝕋 h hπ₁ hs y)) =
      TwistedGL.induceBlocks 𝕋 D τ₂ π₂ e₂ s (inducedBlockMap g s (inducedCast 𝕋 h hπ₁ hs y)) := by
    refine (inducedBlockMap_comp 𝕋 (π₁ := τ₁) (π₂ := π₁) (π₃ := π₂)
      (fun i => (e₁ i).toIntertwiningMap) (fun i => (φ i).toIntertwiningMap) s _).symm.trans ?_
    refine Eq.trans ?_ (inducedBlockMap_comp 𝕋 (π₁ := τ₁) (π₂ := τ₂) (π₃ := π₂)
      g (fun i => (e₂ i).toIntertwiningMap) s _)
    exact congrArg (fun l => inducedBlockMap (T := 𝕋) (π := τ₁) (π' := π₂) l s
      (inducedCast 𝕋 h hπ₁ hs y)) hblocks.symm
  exact (congrArg (inducedBlockMap (fun i => (φ i).toIntertwiningMap) s) hleft).trans
    (hmid.trans (congrArg (TwistedGL.induceBlocks 𝕋 D τ₂ π₂ e₂ s) hcast.symm))

end Twist

end MixedOperators

end Langlands.Endoscopy.CoTempered
