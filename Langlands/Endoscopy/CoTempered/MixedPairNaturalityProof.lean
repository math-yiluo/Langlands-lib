import Langlands.Endoscopy.CoTempered.MixedPairInputs
import Langlands.Endoscopy.TwistedGL.RightRectangleSquares
import Langlands.Representation.NormalizedIntertwining.PresentationChamberUniqueness
import Langlands.Representation.NormalizedIntertwining.SubblockUnnormalizedComparison
import Langlands.Representation.NormalizedIntertwining.RefinedLocalImage

/-! # Naturality of the mixed twisted operator with fixed reference blocks -/

noncomputable section

namespace Langlands.Endoscopy.CoTempered

open GeneralLinear HarmonicAnalysis NormalizedIntertwining MeasureTheory
open Langlands.LocalFactor CommonClosure

universe u v

namespace MixedOperators

section Normalization

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p}
  {ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier}
  {ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ}
  {N : ℕ} {B : BlockShape N}

local notation "𝕋" => F.canonicalTopologicalData

private theorem clearSquare {V : Type*} [AddCommGroup V] [Module ℂ V]
    {a b d d' u u' : ℂ} {x y y' x' : V}
    (ha : a ≠ 0) (hu : u ≠ 0) (hu' : u' ≠ 0)
    (h : (a * u) • x = (d * b) • y) (hm : u' • y = u • y')
    (h' : (a * u') • x' = (d' * b) • y') : d' • x = d • x' := by
  apply smul_right_injective _ (mul_ne_zero (mul_ne_zero ha hu) hu')
  dsimp only
  linear_combination (norm := module)
    (u' * d') • h + (d * d' * b) • hm - (u * d) • h'

set_option maxHeartbeats 1500000 in
/-- The reference factors are common to the two paths through the induced block maps.
Only the two normalized presentations need to be regular at the specified point. -/
private theorem referenceValue_natural (w : Equiv.Perm (Fin B.length))
    {π π' ρ : NormalizedIntertwining.Blocks.{u, max u v} 𝕋 B}
    (f : ∀ i, letI := F.canonicalTopologicalData.topology
      (π i).representation.IntertwiningMap (π' i).representation)
    {s : Fin B.length → ℂ}
    {R : InducedMap 𝕋 B π s (permutedBlocks w π) (permutedParameter w s)}
    {R' : InducedMap 𝕋 B π' s (permutedBlocks w π') (permutedParameter w s)}
    (hR : IsValueAt (IsReferenceNormalizedPresentation.{u,v} F ψ ν w π ρ) s R)
    (hR' : IsValueAt (IsReferenceNormalizedPresentation.{u,v} F ψ ν w π' ρ) s R')
    (x : induced 𝕋 B π s) :
    inducedBlockMap (B := permutedShape B w) (π := permutedBlocks w π)
      (π' := permutedBlocks w π') (fun i => f (w⁻¹ i)) (permutedParameter w s) (R x) =
      R' (inducedBlockMap f s x) := by
  let := F.canonicalTopologicalData.topology
  let := borel F.Carrier
  let : BorelSpace F.Carrier := ⟨rfl⟩
  obtain ⟨P, ⟨L, e, U, hL, hU, hP⟩, hs, rfl⟩ := hR
  obtain ⟨Q, ⟨L', e', U', hL', hU', hQ⟩, hs', rfl⟩ := hR'
  obtain ⟨hnum, hden⟩ := hL.normalizingFunctions_eq hL'
  rw [← hnum, ← hden] at hQ
  have hM := unnormalized_inducedBlockMap_cross_eq (μ := ν.val.measure) w f
    (U := U) (U' := U') hU hU'
  let g : ∀ i, (permutedBlocks w π i).representation.IntertwiningMap
      (permutedBlocks w π' i).representation := fun i => f (w⁻¹ i)
  let A := P.postcompChart (fun t => inducedBlockMap g (permutedParameter w t))
    (compactBlockMap g) (fun _ y => compactRestriction_inducedBlockMap _ _ y)
  let A' := Q.precompChart (fun t => inducedBlockMap f t) (compactBlockMap f)
    (fun _ y => compactRestriction_inducedBlockMap _ _ y)
  obtain ⟨c, hc⟩ := hL.exists_normalizingNumerator_ne_zero
  obtain ⟨r, hr⟩ := hU
  obtain ⟨r', hr'⟩ := hU'
  let W := convergenceChamber w (max (max r r') c)
  have hcross : ∀ t, A'.denAt t • A.num t = A.denAt t • A'.num t := by
    apply A.smul_num_eq_of_isOpen A' A'.denAt A.denAt
      (analyticOnNhd_regularEval _ _) (analyticOnNhd_regularEval _ _)
      (U := W) (isOpen_convergenceChamber _ _) (convergenceChamber_nonempty _ _)
    intro t ht
    have hu := (hr t fun ij hij =>
      ((le_max_left r r').trans (le_max_left _ _)).trans_lt (ht ij hij)).1
    have hu' := (hr' t fun ij hij =>
      ((le_max_right r r').trans (le_max_left _ _)).trans_lt (ht ij hij)).1
    have ha := hc t fun ij hij => (le_max_right _ _).trans_lt (ht ij hij)
    apply Representation.IntertwiningMap.ext
    apply LinearMap.ext
    intro y
    have h₁ := DFunLike.congr_fun (hP t) y
    have h₂ := DFunLike.congr_fun (hM t) y
    have h₃ := DFunLike.congr_fun (hQ t) (inducedBlockMap f t y)
    simp only [Representation.IntertwiningMap.smul_apply,
      Representation.IntertwiningMap.comp_apply] at h₁ h₂ h₃
    have hg := congrArg (inducedBlockMap g (permutedParameter w t)) h₁
    rw [map_smul, map_smul] at hg
    exact clearSquare ha hu hu' hg h₂ h₃
  have he := DFunLike.congr_fun (A.value_eq_of_cross_eq A' (hcross s) hs hs') x
  change inducedBlockMap g (permutedParameter w s) ((P.denAt s)⁻¹ • P.num s x) = _
  rw [map_smul]
  exact he

/-- Pass the square to the explicitly named targets using the given identifications. -/
private theorem referenceTo_natural {D : BlockShape N} (w : Equiv.Perm (Fin B.length))
    {π π' ρ : NormalizedIntertwining.Blocks.{u, max u v} 𝕋 B}
    {τ τ' : NormalizedIntertwining.Blocks.{u, max u v} 𝕋 D}
    (f : ∀ i, letI := F.canonicalTopologicalData.topology
      (π i).representation.IntertwiningMap (π' i).representation)
    (g : ∀ j, letI := F.canonicalTopologicalData.topology
      (τ j).representation.IntertwiningMap (τ' j).representation)
    (hfg : ∀ (i : Fin B.length) (j : Fin D.length), i.val = j.val → HEq (f (w⁻¹ i)) (g j))
    {s : Fin B.length → ℂ} {t : Fin D.length → ℂ}
    {R : InducedMap 𝕋 B π s τ t} {R' : InducedMap 𝕋 B π' s τ' t}
    (hR : IsReferenceNormalizedTo.{u,v} F ψ ν w ρ R)
    (hR' : IsReferenceNormalizedTo.{u,v} F ψ ν w ρ R') (x : induced 𝕋 B π s) :
    inducedBlockMap g t (R x) = R' (inducedBlockMap f s x) := by
  let := F.canonicalTopologicalData.topology
  obtain ⟨h, hπ, hs, A, hA, rfl⟩ := hR
  obtain ⟨_, hπ', _, A', hA', rfl⟩ := hR'
  have he := referenceValue_natural.{u,v} w f hA hA' x
  exact (TwistedGL.inducedCast_inducedBlockMap 𝕋 h hπ hπ' hs
    (fun i => f (w⁻¹ i)) g hfg (A x)).symm.trans
      (congrArg (inducedCast 𝕋 h hπ' hs) he)

end Normalization

section Twist

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : Extension F}
  (σ : E.field ≃ₐ[F.Carrier] E.field) (hσ : σ * σ = 1)
  (hc : letI := (fieldData F E).topology; Continuous σ)
  {N : ℕ} {D : BlockShape N}

local notation "𝕋" => fieldData F E
local notation "𝔼" => E.asPadicField (p := p)

set_option maxHeartbeats 2000000 in
/-- When the permutation undoes reversal, compatible maps on the blocks commute
with all three factors of the twisted operator. -/
private theorem referenceTwisted_natural (ψW : AdditiveCharacter F E)
    (ν : LocalFactor.PadicAbelian.SelfDualHaar 𝕋 ψW)
    {π π' ρ : NormalizedIntertwining.Blocks.{u, max u v} 𝕋 D}
    {s : Fin D.length → ℂ} {w : Equiv.Perm (Fin D.length)}
    (hw : ∀ i, (w⁻¹ i).rev = i)
    {e : TwistedGL.BlockEquivalences 𝕋 D (twistedBlocks.{u,v} σ hσ hc π) π}
    {e' : TwistedGL.BlockEquivalences 𝕋 D (twistedBlocks.{u,v} σ hσ hc π') π'}
    (f : ∀ i, letI := (fieldData F E).topology
      (π i).representation.IntertwiningMap (π' i).representation)
    (hf : ∀ i x, f i (e i x) = e' i (f i x))
    {U : induced 𝕋 D π s ≃ₗ[ℂ] induced 𝕋 D π s}
    {U' : induced 𝕋 D π' s ≃ₗ[ℂ] induced 𝕋 D π' s}
    (hU : IsReferenceTwistedValue.{u,v} 𝔼 ψW ν (K := F.Carrier) σ hσ hc D
      (twistedBlocks.{u,v} σ hσ hc π) π ρ s w e U)
    (hU' : IsReferenceTwistedValue.{u,v} 𝔼 ψW ν (K := F.Carrier) σ hσ hc D
      (twistedBlocks.{u,v} σ hσ hc π') π' ρ s w e' U') (x : induced 𝕋 D π s) :
    inducedBlockMap f s (U x) = U' (inducedBlockMap f s x) := by
  let := (fieldData F E).topology
  let := NormalizedIntertwining.isTopologicalRing 𝕋
  obtain ⟨P, R, hR, hU⟩ := hU
  obtain ⟨P', R', hR', hU'⟩ := hU'
  let τ := twistedBlocks.{u,v} σ hσ hc π
  let τ' := twistedBlocks.{u,v} σ hσ hc π'
  let g : ∀ i, (τ i).representation.IntertwiningMap (τ' i).representation :=
    fun i => SmoothRep.pullbackMap (glTwistContinuous σ (D.size i) hσ hc) (f i)
  let θπ := TwistedGL.thetaBlocks 𝔼 (K := F.Carrier) σ hσ hc D π
  let θπ' := TwistedGL.thetaBlocks 𝔼 (K := F.Carrier) σ hσ hc D π'
  let r : ∀ i, (θπ i).representation.IntertwiningMap (θπ' i).representation :=
    fun i => g i.rev
  have hpin : inducedBlockMap r (TwistedGL.thetaParameter s) (P.equiv.toLinearEquiv x) =
      P'.equiv.toLinearEquiv (inducedBlockMap f s x) := by
    apply induced_ext 𝕋
    intro k
    refine (congrArg (PiTensorProduct.map (fun i => (r i).toLinearMap)) (P.eval x k)).trans ?_
    refine Eq.trans ?_ (P'.eval (inducedBlockMap f s x) k).symm
    exact PiTensorProduct.map_reindex (fun i => (f i).toLinearMap) Fin.revPerm
      (inducedEval x (glTwist σ N hσ k))
  have hrg (i j : Fin D.length) (hij : i.val = j.val) : HEq (r (w⁻¹ i)) (g j) := by
    have heq : ∀ a b, a = b → HEq (g a) (g b) := by rintro a _ rfl; rfl
    exact heq _ _ ((hw i).trans (Fin.ext hij))
  have hmid := referenceTo_natural.{u,v} (F := 𝔼) (B := D.reverse) (D := D)
    w r g hrg hR hR' (P.equiv.toLinearEquiv x)
  have hblocks : (fun i => (f i).comp (e i).toIntertwiningMap) =
      (fun i => (e' i).toIntertwiningMap.comp (g i)) := by
    funext i
    exact Representation.IntertwiningMap.ext (LinearMap.ext (hf i))
  have hlast (y : induced 𝕋 D τ s) :
      inducedBlockMap f s (TwistedGL.induceBlocks 𝕋 D τ π e s y) =
        TwistedGL.induceBlocks 𝕋 D τ' π' e' s (inducedBlockMap g s y) := by
    refine (inducedBlockMap_comp 𝕋 (π₁ := τ) (π₂ := π) (π₃ := π')
      (fun i => (e i).toIntertwiningMap) f s y).symm.trans ?_
    refine Eq.trans ?_ (inducedBlockMap_comp 𝕋 (π₁ := τ) (π₂ := τ') (π₃ := π')
      g (fun i => (e' i).toIntertwiningMap) s y)
    exact congrArg (fun l => inducedBlockMap (T := 𝕋) (π := τ) (π' := π') l s y) hblocks
  exact (congrArg (inducedBlockMap f s) (hU x)).trans <| (hlast _).trans <|
    (congrArg (TwistedGL.induceBlocks 𝕋 D τ' π' e' s) (hmid.trans (congrArg R' hpin))).trans
      (hU' _).symm

end Twist

end MixedOperators

open MixedOperators

set_option maxHeartbeats 2000000 in
/-- Naturality in the second block of the twisted two-block operator, with the
normalizing pair fixed, as used in the proof of AGIKMS Proposition 4.5.2. -/
theorem mixedPairNaturality : MixedPairNaturalityStatement.{u,v} := by
  intro p hp F E σ hσ hc ψW ν N a b ha hb h P ρP Q Q' ρQ αP hP αQ hQ αQ' hQ' f hf U U' hU hU' x
  let := (fieldData F E).topology
  let π := pairBlocks.{u,v} ha hb h P Q
  let π' := pairBlocks.{u,v} ha hb h P Q'
  let m : ∀ i, (π i).representation.IntertwiningMap (π' i).representation :=
    Fin.cases (motive := fun i => (π i).representation.IntertwiningMap (π' i).representation)
      (Representation.IntertwiningMap.id P.representation)
      (Fin.cases
        (motive := fun i => (π i.succ).representation.IntertwiningMap (π' i.succ).representation)
        f finZeroElim)
  refine referenceTwisted_natural.{u,v} (F := F) (E := E) (D := BlockShape.ofPair a b ha hb h)
    σ hσ hc ψW ν (π := π) (π' := π') (ρ := pairBlocks.{u,v} ha hb h ρP ρQ)
    (s := ![0, 0]) (w := (Equiv.swap (0 : Fin 2) (1 : Fin 2) : Equiv.Perm (Fin 2))) ?_
    (e := pairEquivalences.{u,v} σ hσ hc ha hb h P Q αP hP αQ hQ)
    (e' := pairEquivalences.{u,v} σ hσ hc ha hb h P Q' αP hP αQ' hQ') m ?_ hU hU' x
  · change ∀ i : Fin 2, ((Equiv.swap (0 : Fin 2) 1)⁻¹ i).rev = i
    decide
  · intro i
    change Fin 2 at i
    fin_cases i
    · intro y; rfl
    · exact hf

end Langlands.Endoscopy.CoTempered
