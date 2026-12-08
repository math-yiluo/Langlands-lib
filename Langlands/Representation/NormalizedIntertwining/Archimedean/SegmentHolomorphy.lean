import Langlands.Representation.NormalizedIntertwining.Archimedean.SegmentPresentation

/-!
# The reversal inside segments along a segment parameter

For base vectors `ψ_i` of the segments, the induced family of segment presentations regular at
the `ψ_i` is regular at every point of `t ↦ (ψ_i(a) + t_i)`. Its restriction along this map is
holomorphic at every `t`, and its value there is the induced map of the values of the segments
at the `ψ_i`. See the paired Markdown.
-/

open scoped Manifold ContDiff Matrix.Norms.Operator Topology NNReal

open MeasureTheory

set_option backward.isDefEq.respectTransparency false

namespace Langlands.NormalizedIntertwining.Archimedean.Stages

open Langlands.GeneralLinear Langlands.Archimedean Langlands.HarmonicAnalysis

attribute [local instance 100] LieRing.ofAssociativeRing

variable {F : Type} [RCLike F] {m : ℕ} {n k : Fin m → ℕ} {π : ∀ i, Block F (n i + 1)}

/-! ### The segment parameter -/

variable (k) in
/-- The centred parameter `(b_i, b_i - 1, …, -b_i)`, `b_i = k_i / 2`, of segment `i`. -/
noncomputable def segBase (i : Fin m) : Fin (k i + 1) → ℂ :=
  fun j => (((k i : ℝ) / 2 - (j : ℕ) : ℝ) : ℂ)

/-- The centre `ψ_i(0)` of segment `i` for base vectors `ψ_i`. -/
noncomputable def segCenter (ψ : ∀ i, Fin (k i + 1) → ℂ) : Fin m → ℂ := fun i => ψ i 0

/-- The parameter `(i, a) ↦ ψ_i(a) + t_i` of the segment shape: segment `i` carries its base
vector `ψ_i` shifted by `t_i`. For `ψ_i(a) = k_i / 2 - a` it is `segmentParameter k t`. -/
noncomputable def segParam (ψ : ∀ i, Fin (k i + 1) → ℂ) (t : Fin m → ℂ) :
    Fin (∑ i, (k i + 1)) → ℂ :=
  fun j => (fun p : Σ i, Fin (k i + 1) => ψ p.1 p.2 + t p.1) ((segmentPosition k).symm j)

theorem segmentParameter_eq_segParam (t : Fin m → ℂ) :
    segmentParameter k t = segParam (segBase k) t :=
  rfl

variable (ψ : ∀ i, Fin (k i + 1) → ℂ)

theorem segParam_position (t : Fin m → ℂ) (i : Fin m) (a : Fin (k i + 1)) :
    segParam ψ t (segmentPosition k ⟨i, a⟩) = ψ i a + t i := by
  show (fun p : Σ i, Fin (k i + 1) => ψ p.1 p.2 + t p.1)
    ((segmentPosition k).symm (segmentPosition k ⟨i, a⟩)) = _
  rw [Equiv.symm_apply_apply]

theorem segZ_segParam (t : Fin m → ℂ) :
    segZ (n := n) (segCenter ψ) (segParam ψ t) = t := by
  funext i
  change segParam ψ t (segmentPosition k ⟨i, 0⟩) - segCenter ψ i = t i
  rw [segParam_position]
  simp only [segCenter]
  ring

theorem segU_segParam (t : Fin m → ℂ) (i : Fin m) :
    segU (n := n) (segCenter ψ) (segParam ψ t) i = ψ i := by
  funext a
  change segParam ψ t (segmentPosition k ⟨i, a⟩) -
    segZ (n := n) (segCenter ψ) (segParam ψ t) i = _
  rw [segZ_segParam, segParam_position]
  ring

theorem differentiable_segParam : Differentiable ℂ (segParam ψ) :=
  differentiable_pi.mpr fun _ => (differentiable_apply _).const_add _

variable {ψ}

/-! ### The centred family -/

theorem segCentred_ne
    {P : ∀ i, MeromorphicFamily (segInner n k π i) (segInner' n k π i) id
      (permutedParameter Fin.revPerm)}
    (hreg : ∀ i, (P i).den (ψ i) ≠ 0) :
    ∃ s, ∀ i, (P i).den (segU (n := n) (segCenter ψ) s i) ≠ 0 :=
  ⟨segParam ψ 0, fun i =>
    ne_of_eq_of_ne (congrArg (P i).den (segU_segParam (n := n) ψ 0 i)) (hreg i)⟩

/-- The induced family of the segment presentations with centre `ψ_i(0)`, so that along
`segParam ψ` segment `i` is evaluated at `ψ_i`, transported to the permuted target. -/
noncomputable def segCentredFamily
    (P : ∀ i, MeromorphicFamily (segInner n k π i) (segInner' n k π i) id
      (permutedParameter Fin.revPerm))
    (hreg : ∀ i, (P i).den (ψ i) ≠ 0) :
    MeromorphicFamily (B := segmentShape n k) (segmentBlocks k π)
      (permutedBlocks (segmentReversal k) (segmentBlocks k π)) id
      (permutedParameter (segmentReversal k)) :=
  castTargetFamily (segFamily P (segCenter ψ) (segCentred_ne hreg)) (flatten_segRef' n k)
    (segInner'_heq π) segRevParam_heq

theorem segCentredFamily_den
    (P : ∀ i, MeromorphicFamily (segInner n k π i) (segInner' n k π i) id
      (permutedParameter Fin.revPerm))
    (hreg : ∀ i, (P i).den (ψ i) ≠ 0) (t : Fin m → ℂ) :
    (segCentredFamily P hreg).den (segParam ψ t) = ∏ i, (P i).den (ψ i) := by
  refine (congrFun (castTargetFamily_den (segFamily P (segCenter ψ) (segCentred_ne hreg))
    (flatten_segRef' n k) (segInner'_heq π) segRevParam_heq) _).trans ?_
  refine (segFamily_den P (segCenter ψ) (segCentred_ne hreg) _).trans ?_
  exact Finset.prod_congr rfl fun i _ => congrArg (P i).den (segU_segParam (n := n) ψ t i)

theorem segCentredFamily_den_ne
    (P : ∀ i, MeromorphicFamily (segInner n k π i) (segInner' n k π i) id
      (permutedParameter Fin.revPerm))
    (hreg : ∀ i, (P i).den (ψ i) ≠ 0) (t : Fin m → ℂ) :
    (segCentredFamily P hreg).den (segParam ψ t) ≠ 0 := by
  rw [segCentredFamily_den]
  exact Finset.prod_ne_zero_iff.mpr fun i _ => hreg i

open StageTensor in
/-- **The value along the segment parameter**: the induced map, with the determinant twist `t`,
of the values of the segments at their base vectors. -/
theorem segCentredFamily_value_apply
    (P : ∀ i, MeromorphicFamily (segInner n k π i) (segInner' n k π i) id
      (permutedParameter Fin.revPerm))
    (hreg : ∀ i, (P i).den (ψ i) ≠ 0) (t : Fin m → ℂ)
    (f : inducedKFinite (segmentBlocks k π) (segParam ψ t)) :
    (((segCentredFamily P hreg).value (segParam ψ t)).1 f :
        Langlands.GeneralLinear _ F → ℂ) =
      stageMap (segmentBlockShape n k) t
        (tensorMap fun i => inducedMapExtend ((P i).value (ψ i))) f := by
  have h1 := castTargetFamily_value_apply (segFamily P (segCenter ψ) (segCentred_ne hreg))
    (flatten_segRef' n k) (segInner'_heq π) segRevParam_heq (segParam ψ t) f
  have h2 := segFamily_value_apply P (segCenter ψ) (segCentred_ne hreg) (segParam ψ t) f
  have h3 : (fun i => inducedMapExtend ((P i).value
      (segU (n := n) (segCenter ψ) (segParam ψ t) i))) =
      fun i => inducedMapExtend ((P i).value (ψ i)) :=
    funext fun i => congrArg (fun u => inducedMapExtend ((P i).value u))
      (segU_segParam (n := n) ψ t i)
  refine h1.trans (h2.trans ?_)
  rw [segZ_segParam, h3]

variable [MeasurableSpace F] (S : ParameterSystem F)

/-- **Holomorphy along the segment parameter.** If the segment presentations are normalized
presentations regular at the base vectors `ψ_i`, the reversal inside segments, restricted along
`segParam ψ`, is holomorphic at every `t`. -/
theorem segment_isHolomorphicAt (a : Fˣ)
    (P : ∀ i, MeromorphicFamily (segInner n k π i) (segInner' n k π i) id
      (permutedParameter Fin.revPerm))
    (hP : ∀ i, IsNormalizedPresentation S a Fin.revPerm (segInner n k π i) (P i))
    (hreg : ∀ i, (P i).den (ψ i) ≠ 0) (t : Fin m → ℂ) :
    IsHolomorphicAt (IsRestrictedPresentation
      (IsNormalizedPresentation S a (B := segmentShape n k) (segmentReversal k)
        (segmentBlocks k π)) (segParam ψ)) t := by
  obtain ⟨Q, hQ, hQt, -⟩ := exists_restricted_regular _ (segParam ψ)
    (differentiable_segParam ψ) (segCentredFamily P hreg)
    (segFamily_isNormalized S a P hP (segCenter ψ) (segCentred_ne hreg)) t
    (segCentredFamily_den_ne P hreg t)
  exact ⟨Q, hQ, hQt⟩

end Langlands.NormalizedIntertwining.Archimedean.Stages
