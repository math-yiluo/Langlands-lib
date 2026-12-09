import Langlands.Representation.NormalizedIntertwining.SpehIntegralInStages

/-! Compact chart maps and an integral square for a family of refinement embeddings. -/

noncomputable section

namespace Langlands.NormalizedIntertwining

open GeneralLinear Geometric HarmonicAnalysis

universe uF uV

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p}
  (T : F.TopologicalData) {N : ℕ} (C B : BlockShape N) (S : BlockRefinement B)
  (e : ((i : Fin B.length) × Fin (S i).length) ≃ Fin C.length)
  (hs : ∀ a, (S a.1).size a.2 = C.size (e a))
  (hc : ∀ i j x, B.index i ((S i).index j x) =
    C.index (e ⟨i, j⟩) (Fin.cast (hs ⟨i, j⟩) x))
  (σ : Equiv.Perm (Fin B.length)) (τ : Equiv.Perm (Fin C.length))
  (hperm : B.blockPermutation σ⁻¹ = C.blockPermutation τ⁻¹)
  {J : Blocks.{uF, uV} T B} {ξ : Blocks.{uF, uV} T C}
  {u : (Fin B.length → ℂ) → Fin C.length → ℂ}

local notation "BT" => permutedShape B σ
local notation "CT" => permutedShape C τ
local notation "ST" => permutedRefinement B S σ
local notation "et" => permutedRefinementCoordinates C B S e σ τ
local notation "hst" => permutedRefinementCoordinates_size C B S e hs σ τ
local notation "hct" => permutedRefinementCoordinates_index C B S e hs hc σ τ hperm
local notation "JT" => permutedBlocks σ J
local notation "ξT" => permutedBlocks τ ξ

set_option maxHeartbeats 2400000 in
set_option backward.isDefEq.respectTransparency.types false in
/-- Inducing an injective family of block maps with fixed coefficients gives
injective realizations on both sides of the permutation. Their restrictions
to the compact charts are fixed, and the unnormalized integrals commute. -/
theorem orderedRefinementInducedIntegralSquare
    (f : ∀ s, RefinementStageMaps T C B S e hs (π := J) (ξ := ξ) (s := s) (t := u s))
    (hf : ∀ s i, Function.Injective (f s i))
    (L : BlockTensor T B J →ₗ[ℂ] BlockTensor T C ξ)
    (hL : ∀ s z, refinementCoefficientMap T C B S e hs (f s) z = L z)
    (ν : letI := T.topology; letI := borel F.Carrier; AdditiveHaarMeasure F.Carrier) :
    let E := fun s => orderedRefinementInducedMap T C B S e hs hc (f s)
    let D := fun s => orderedRefinementInducedMap T CT BT ST et hst hct
      (permutedRefinementStageMaps T C B S e hs (f s) σ τ)
    let r := PiTensorProduct.reindex ℂ (fun i => (J i : Type uV)) σ
    let q := PiTensorProduct.reindex ℂ (fun i => (ξ i : Type uV)) τ
    let Ec : CompactChart T B J →ₗ[ℂ] CompactChart T C ξ :=
      L.compLeft (maximalCompact T N)
    let Dc : CompactChart T BT JT →ₗ[ℂ] CompactChart T CT ξT :=
      (q.toLinearMap.comp (L.comp r.symm.toLinearMap)).compLeft (maximalCompact T N)
    (∀ s, Function.Injective (E s)) ∧ (∀ s, Function.Injective (D s)) ∧
    (∀ s v, compactRestriction (E s v) = Ec (compactRestriction v)) ∧
    (∀ s v, compactRestriction (D s v) = Dc (compactRestriction v)) ∧
    (letI := T.topology
     letI : MeasurableSpace F.Carrier := borel F.Carrier
     ∀ s (M : InducedMap T B J s JT (permutedParameter σ s))
       (M' : InducedMap T C ξ (u s) ξT (permutedParameter τ (u s))),
       IsIntertwiningIntegral ν.measure σ J s M →
       IsIntertwiningIntegral ν.measure τ ξ (u s) M' →
       (D s).comp M = M'.comp (E s)) := by
  intro E D r q Ec Dc
  let := T.topology
  let : MeasurableSpace F.Carrier := borel F.Carrier
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro s
    exact orderedRefinementInducedMap_injective T C B S e hs hc (f s) (hf s)
  · intro s
    exact orderedRefinementInducedMap_injective T CT BT ST et hst hct
      (permutedRefinementStageMaps T C B S e hs (f s) σ τ)
      (permutedRefinementStageMaps_injective T C B S e hs (f s) σ τ (hf s))
  · intro s v
    funext g
    exact (orderedRefinementInducedMap_eval T C B S e hs hc (f s) v g).trans (hL s _)
  · intro s v
    funext g
    let z := inducedEval (π := JT) (s := permutedParameter σ s) v g
    exact (orderedRefinementInducedMap_eval T CT BT ST et hst hct
        (permutedRefinementStageMaps T C B S e hs (f s) σ τ) v g).trans
      ((permutedRefinementStageMaps_eval T C B S e hs (f s) σ τ z).trans
        (congrArg q (hL s (r.symm z))))
  · intro s M M' hM hM'
    apply Representation.IntertwiningMap.ext
    exact LinearMap.ext fun v =>
      IsIntertwiningIntegral.congr_orderedRefinement T C B S e hs hc (f s) σ τ
        ν hperm hM hM' v

end Langlands.NormalizedIntertwining
