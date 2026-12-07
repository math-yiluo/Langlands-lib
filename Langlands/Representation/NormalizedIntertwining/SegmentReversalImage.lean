import Langlands.Representation.NormalizedIntertwining.SegmentReversalIntegralInStages
import Langlands.Representation.NormalizedIntertwining.AdjacentIntegralComparison

/-! Factoring reversal in stages through the product of the local images. -/

noncomputable section

namespace Langlands.NormalizedIntertwining

open GeneralLinear

universe uF uV

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p} (T : F.TopologicalData)
  {m : ℕ} (n k : Fin m → ℕ)
  (π : letI := T.topology
    ∀ i, SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear (n i + 1) F.Carrier))

local notation "B₀" => segmentShape n k
local notation "C₀" => segmentBlockShape n k
local notation "w" => segmentReversal k
local notation "ρ₀" => segmentBlocks T k π
local notation "B₁" => permutedShape B₀ w
local notation "ρ₁" => permutedBlocks (T := T) (B := B₀) w ρ₀

set_option backward.isDefEq.respectTransparency.types true in
set_option maxHeartbeats 2600000 in
/-- Factoring each local map through its image induces a surjection and an
injection with fixed compact-chart maps. -/
theorem exists_segmentReversal_factorization
    (a : ∀ i, Fin (k i + 1) → ℂ) (A : SegmentLocalReversal.{uF, uV} T n k π a)
    (J : Blocks.{uF, max uF uV} T C₀)
    (hA : ∀ i : Fin m, letI := T.topology; Nonempty ((A i).range.toRepresentation.Equiv (J i).representation)) :
    let s (t : Fin m → ℂ) := segmentParametersWithOffsets k a t
    let r (t : Fin m → ℂ) := permutedParameter (B := B₀) w (s t)
    ∃ (D : ∀ t : Fin m → ℂ, InducedMap T B₀ ρ₀ (s t) J t)
      (E : ∀ t : Fin m → ℂ, InducedMap T C₀ J t (B' := B₁) ρ₁ (r t))
      (d : CompactChart T B₀ ρ₀ →ₗ[ℂ] CompactChart T C₀ J)
      (e : CompactChart T C₀ J →ₗ[ℂ] CompactChart T B₁ ρ₁),
      (∀ t, Function.Surjective (D t)) ∧ (∀ t, Function.Injective (E t)) ∧
      (∀ t f, compactRestriction (B := C₀) (π := J) (s := t) (D t f) =
        d (compactRestriction (B := B₀) (π := ρ₀) (s := s t) f)) ∧
      (∀ t f, compactRestriction (B := B₁) (π := ρ₁) (s := r t) (E t f) =
        e (compactRestriction (B := C₀) (π := J) (s := t) f)) ∧
      ∀ t, segmentReversalMapInStages.{uF, uV} T n k π a t A = (E t).comp (D t) := by
  let := T.topology
  let s (t : Fin m → ℂ) := segmentParametersWithOffsets k a t
  let r (t : Fin m → ℂ) := permutedParameter (B := B₀) w (s t)
  let X := @segmentInnerBlocks.{uF, uV} p _ F T m n k π a
  let Y := @segmentInnerBlocks.{uF, uV} p _ F T m n k π (fun i j => a i j.rev)
  choose q j hq hj hjq using fun i : Fin m => exists_imageFactorization (A i) (hA i).some
  let K (i : Fin m) := @segmentLocalReverseShapeEquiv.{uF, uV} p _ F T m n k π i (a i)
  let iota (i : Fin m) : (J i).representation.IntertwiningMap (Y i).representation :=
    (K i).toIntertwiningMap.comp (j i)
  have hiota (i : Fin m) : Function.Injective (iota i) := (K i).injective.comp (hj i)
  let M := @segmentLocalReversalInStages.{uF, uV} p _ F T m n k π a A
  have hM : (fun i => (iota i).comp (q i)) = M := by
    funext i
    apply Representation.IntertwiningMap.ext
    apply LinearMap.ext
    intro x
    exact congrArg (K i : _ → _) (DFunLike.congr_fun (hjq i) x)
  let L (t : Fin m → ℂ) := @segmentInductionStages.{uF, uV} p _ F T m n k π a t
  let R (t : Fin m → ℂ) := @segmentReverseInductionStages.{uF, uV} p _ F T m n k π a t
  let Q t := inducedBlockMap (T := T) (B := C₀) (π := X) (π' := J) q t
  let I t := inducedBlockMap (T := T) (B := C₀) (π := J) (π' := Y) iota t
  let D (t : Fin m → ℂ) : InducedMap T B₀ ρ₀ (s t) J t :=
    (Q t).comp (L t).toIntertwiningMap
  let E (t : Fin m → ℂ) : InducedMap T C₀ J t (B' := B₁) ρ₁ (r t) :=
    (R t).symm.toIntertwiningMap.comp (I t)
  let l := @segmentStagesForwardChart.{uF, uV} p _ F T m n k π a
  let rChart := @segmentReverseStagesInverseChart.{uF, uV} p _ F T m n k π a
  let qChart := compactBlockMap (T := T) (B := C₀) (π := X) (π' := J) q
  let iChart := compactBlockMap (T := T) (B := C₀) (π := J) (π' := Y) iota
  let d := qChart.comp l
  let e := rChart.comp iChart
  have hD (t : Fin m → ℂ) : Function.Surjective (D t) :=
    (inducedBlockMap_surjective (B := C₀) (π := X) (π' := J) q hq t).comp (L t).surjective
  have hE (t : Fin m → ℂ) : Function.Injective (E t) :=
    (R t).symm.injective.comp (inducedBlockMap_injective (B := C₀) (π := J) (π' := Y) iota hiota t)
  have hd (t : Fin m → ℂ) (f : induced T B₀ ρ₀ (s t)) :
      compactRestriction (B := C₀) (π := J) (s := t) (D t f) =
        d (compactRestriction (B := B₀) (π := ρ₀) (s := s t) f) := by
    have h := @compactRestriction_segmentStages.{uF, uV} p _ F T m n k π a t f
    exact (compactRestriction_inducedBlockMap (B := C₀) (π := X) (π' := J) q t (L t f)).trans
      (congrArg qChart h)
  have he (t : Fin m → ℂ) (f : induced T C₀ J t) :
      compactRestriction (B := B₁) (π := ρ₁) (s := r t) (E t f) =
        e (compactRestriction (B := C₀) (π := J) (s := t) f) := by
    have h := @compactRestriction_segmentReverseStages_symm.{uF, uV} p _ F T m n k π a t (I t f)
    exact h.trans (congrArg rChart
      (compactRestriction_inducedBlockMap (B := C₀) (π := J) (π' := Y) iota t f))
  refine ⟨D, E, d, e, hD, hE, hd, he, ?_⟩
  intro t
  apply Representation.IntertwiningMap.ext
  apply LinearMap.ext
  intro f
  apply compactRestriction_injective (B := B₁) (π := ρ₁) (r t)
  let v : induced T C₀ X t := L t f
  let U := inducedBlockMap (T := T) (B := C₀) (π := X) (π' := Y) M t
  let c := compactRestriction (B := C₀) (π := X) (s := t) v
  have hcomp : compactBlockMap (B := C₀) (π := X) (π' := Y) M = iChart.comp qChart :=
    (congrArg (compactBlockMap (B := C₀) (π := X) (π' := Y)) hM).symm.trans
      (compactBlockMap_comp (B := C₀) (π := X) (J := J) (π' := Y) q iota)
  have hl := @compactRestriction_segmentStages.{uF, uV} p _ F T m n k π a t f
  have hu := compactRestriction_inducedBlockMap (B := C₀) (π := X) (π' := Y) M t v
  have hr := @compactRestriction_segmentReverseStages_symm.{uF, uV} p _ F T m n k π a t (U v)
  have hleft := hr.trans (congrArg rChart (hu.trans (LinearMap.congr_fun hcomp c)))
  have hright := (he t (D t f)).trans (congrArg e (hd t f))
  change compactRestriction (B := B₁) (π := ρ₁) (s := r t) ((R t).symm (U v)) =
    compactRestriction (B := B₁) (π := ρ₁) (s := r t) (E t (D t f))
  exact hleft.trans ((congrArg e (congrArg qChart hl)).trans hright.symm)

end Langlands.NormalizedIntertwining
