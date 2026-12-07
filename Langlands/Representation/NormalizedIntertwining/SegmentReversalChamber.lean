import Langlands.Representation.NormalizedIntertwining.SegmentReversalNormalization
import Langlands.Representation.NormalizedIntertwining.CocycleAnalytic
import Mathlib.Topology.Baire.Lemmas

/-! The common convergence chamber for normalized segment reversal. -/

noncomputable section

namespace Langlands.NormalizedIntertwining

open GeneralLinear Geometric HarmonicAnalysis Set

universe uF uV

variable {m : ℕ} (k : Fin m → ℕ)

local notation "I₀" => Fin (∑ i, (k i + 1))

/-- Extract the offsets of one segment from the full list of offsets. -/
def segmentOffsetProjection (i : Fin m) : (I₀ → ℂ) →L[ℂ] (Fin (k i + 1) → ℂ) :=
  ContinuousLinearMap.pi fun j =>
    ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : I₀ => ℂ) (segmentPosition k ⟨i, j⟩)

theorem segmentOffsetProjection_surjective (i : Fin m) :
    Function.Surjective (segmentOffsetProjection k i) := by
  have hinj : Function.Injective (fun j : Fin (k i + 1) => segmentPosition k ⟨i, j⟩) :=
    fun _ _ h => Sigma.mk.inj_iff.mp ((segmentPosition k).injective h) |>.2 |> eq_of_heq
  obtain ⟨r, hr⟩ := hinj.hasLeftInverse
  intro v
  exact ⟨fun j => v (r j), funext fun j => congrArg v (hr j)⟩

theorem segmentParametersWithOffsets_projection (t : Fin m → ℂ) (u : I₀ → ℂ) :
    segmentParametersWithOffsets k (fun i => segmentOffsetProjection k i u) t =
      u + fun j => t ((segmentPosition k).symm j).1 := by
  funext j
  let q := (segmentPosition k).symm j
  change u (segmentPosition k ⟨q.1, q.2⟩) + t q.1 = u j + t q.1
  exact congrArg (fun l => u l + t q.1) ((segmentPosition k).apply_symm_apply j)

private theorem segmentReversal_commonBound (c : ℝ) (c' : Fin m → ℝ) (t : Fin m → ℂ) :
    ∃ b : ℝ, ∀ u ∈ convergenceRegion (∑ i, (k i + 1)) b,
      let a := fun i => segmentOffsetProjection k i u
      let s := segmentParametersWithOffsets k a t
      (∀ q ∈ permutationInversions _ (segmentReversal k), c < (s q.1 - s q.2).re) ∧
      ∀ i, ∀ q ∈ permutationInversions _ (Fin.revPerm : Equiv.Perm (Fin (k i + 1))),
        c' i < (a i q.1 - a i q.2).re := by
  let b₀ := ∑ i, max (c' i) 0
  let b := max c b₀
  have hb (i : Fin m) : c' i ≤ b :=
    (le_max_left _ _).trans ((Finset.single_le_sum (f := fun j => max (c' j) 0)
      (fun j _ => le_max_right (c' j) 0) (Finset.mem_univ i)).trans (le_max_right _ _))
  refine ⟨b, fun u hu => ⟨?_, ?_⟩⟩
  · intro q hq
    rcases q with ⟨x, y⟩
    obtain ⟨⟨i, j⟩, rfl⟩ := (segmentPosition k).surjective x
    obtain ⟨⟨i', j'⟩, rfl⟩ := (segmentPosition k).surjective y
    have hlt := ((mem_permutationInversions_iff _ _ _).mp hq).1
    obtain ⟨rfl, _⟩ := (mem_segmentReversal_inversions_positions k i i' j j').mp hq
    have h := (le_max_left c b₀).trans_lt (hu _ _ hlt)
    rw [segmentParametersWithOffsets_projection]
    simpa only [Pi.add_apply, Equiv.symm_apply_apply, add_sub_add_right_eq_sub] using h
  · intro i q hq
    have hlt := ((mem_permutationInversions_iff _ _ _).mp hq).1
    have h := (mem_segmentReversal_inversions_positions k i i q.1 q.2).mpr ⟨rfl, hlt⟩
    have h' := ((mem_permutationInversions_iff _ _ _).mp h).1
    exact (hb i).trans_lt (hu _ _ h')

theorem IsEntire.comp_add_const {ι : Type} [Fintype ι] {f : (ι → ℂ) → ℂ}
    (hf : IsEntire f) (z : ι → ℂ) : IsEntire (fun u => f (u + z)) := by
  intro u _
  have h : AnalyticAt ℂ (fun v : ι → ℂ => v + z) u :=
    analyticAt_id.add analyticAt_const
  exact AnalyticAt.comp (f := fun v : ι → ℂ => v + z) (x := u) (hf _ (mem_univ _)) h

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p}
  (ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier)
  (ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ)
  (n : Fin m → ℕ)
  (π : letI := F.canonicalTopologicalData.topology
    ∀ i, SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear (n i + 1) F.Carrier))

local notation "T₀" => F.canonicalTopologicalData
local notation "B₀" => segmentShape n k
local notation "S₀" => segmentRefinement n k
local notation "w" => segmentReversal k

/-- A family with the source and target of simultaneous reversal. -/
abbrev SegmentReversalPresentation :=
  let ρ := segmentBlocks.{uF, max uF uV} T₀ (n := n) k π
  RationalFamily.{uF, max uF uV} (T := T₀) (B := B₀) (B' := permutedShape B₀ w)
    ρ (permutedBlocks (T := T₀) (B := B₀) w ρ) id (permutedParameter (B := B₀) w)

/-- The local families reversing each segment in its own parameter space. -/
abbrev SegmentLocalReversalPresentations :=
  ∀ i : Fin m,
    let D := segmentLocalBlocks.{uF, uV} T₀ n k π i
    RationalFamily.{uF, max uF uV} (T := T₀) (B := S₀ i)
      (B' := permutedShape (S₀ i) Fin.revPerm) D
      (permutedBlocks (T := T₀) (B := S₀ i) Fin.revPerm D) id (permutedParameter (B := S₀ i) Fin.revPerm)

set_option backward.isDefEq.respectTransparency.types true in
set_option maxHeartbeats 1500000 in
/-- There is a nonempty open set of offsets where the simultaneous reversal and the
local reversals have regular presentations and the normalized maps agree in stages. -/
theorem exists_segmentReversal_value_eq_on_open
    (t : Fin m → ℂ) (hπ : letI := F.canonicalTopologicalData.topology; ∀ i, (π i).IsAdmissible)
    (P : SegmentReversalPresentation.{uF, uV} k n π)
    (Q : SegmentLocalReversalPresentations.{uF, uV} k n π)
    (hP : IsNormalizedPresentation.{uF, uV} F ψ ν (B := B₀)
      w (segmentBlocks.{uF, max uF uV} T₀ (n := n) k π) P)
    (hQ : ∀ i : Fin m, IsNormalizedPresentation.{uF, uV} F ψ ν (B := S₀ i)
      Fin.revPerm (segmentLocalBlocks.{uF, uV} T₀ n k π i) (Q i)) :
    ∃ U : Set (I₀ → ℂ), IsOpen U ∧ U.Nonempty ∧ ∀ u ∈ U,
      let a := fun i => segmentOffsetProjection k i u
      let s := segmentParametersWithOffsets k a t
      P.IsRegularAt s ∧ (∀ i, (Q i).IsRegularAt (a i)) ∧
        P.value s = segmentReversalMapInStages.{uF, uV} T₀ n k π a t
          (fun i => (Q i).value (a i)) := by
  classical
  obtain ⟨L, e, P₀, hL, hP₀, hG⟩ := hP
  choose L' e' Q₀ hL' hQ₀ hG' using hQ
  let r (i : Fin m) := normalizingNumeratorRegular T₀ Fin.revPerm (L' i)
  have hr (i : Fin m) : ∃ v, regularEval T₀ (r i) v ≠ 0 := by
    obtain ⟨v, hv⟩ := exists_normalizingNumerator_mul_denAt_ne_zero (hL' i) (hQ₀ i)
    exact ⟨v, left_ne_zero_of_mul hv⟩
  obtain ⟨c, hc⟩ := hP₀
  choose c' hc' using hQ₀
  obtain ⟨b, hb⟩ := segmentReversal_commonBound k c c' t
  let z : I₀ → ℂ := fun j => t ((segmentPosition k).symm j).1
  let E := segmentOffsetProjection k
  let C := convergenceRegion (∑ i, (k i + 1)) b
  let V₀ : Set (I₀ → ℂ) := {u | P.denAt (u + z) ≠ 0}
  let V₁ (i : Fin m) := {u | (Q i).denAt (E i u) ≠ 0}
  let V₂ (i : Fin m) := {u | regularEval T₀ (r i) (E i u) ≠ 0}
  have he₀ := (isEntire_regularEval T₀ P.den).comp_add_const z
  have hd₀ : Dense V₀ := he₀.dense_ne_zero (by
    obtain ⟨v, hv⟩ := P.den_ne_zero
    let v' : I₀ → ℂ := v
    refine ⟨v' - z, ?_⟩
    change P.denAt (v' - z + z) ≠ 0
    rwa [sub_add_cancel])
  have he₁ (i : Fin m) := (isEntire_regularEval T₀ (Q i).den).comp_clm (E i)
  have he₂ (i : Fin m) := (isEntire_regularEval T₀ (r i)).comp_clm (E i)
  have hd₁ (i : Fin m) : Dense (V₁ i) := (he₁ i).dense_ne_zero (by
    obtain ⟨v, hv⟩ := (Q i).den_ne_zero
    obtain ⟨u, rfl⟩ := segmentOffsetProjection_surjective k i v
    exact ⟨u, hv⟩)
  have hd₂ (i : Fin m) : Dense (V₂ i) := (he₂ i).dense_ne_zero (by
    obtain ⟨v, hv⟩ := hr i
    obtain ⟨u, rfl⟩ := segmentOffsetProjection_surjective k i v
    exact ⟨u, hv⟩)
  let V := V₀ ∩ ⋂ i, (V₁ i ∩ V₂ i)
  have ho (i : Fin m) : IsOpen (V₁ i ∩ V₂ i) :=
    (he₁ i).isOpen_ne_zero.inter (he₂ i).isOpen_ne_zero
  have hoV : IsOpen V := he₀.isOpen_ne_zero.inter (isOpen_iInter_of_finite ho)
  have hdV : Dense V := hd₀.inter_of_isOpen_left
    (dense_iInter_of_isOpen ho fun i => (hd₁ i).inter_of_isOpen_left (hd₂ i) (he₁ i).isOpen_ne_zero)
    he₀.isOpen_ne_zero
  have hoC : IsOpen C := isOpen_convergenceRegion _ _
  refine ⟨C ∩ V, hoC.inter hoV, hdV.inter_open_nonempty C hoC (convergenceRegion_nonempty _ _), ?_⟩
  intro u hu
  let a := fun i => E i u
  let s := segmentParametersWithOffsets k a t
  have hPu : P.IsRegularAt s :=
    fun h => hu.2.1 ((congrArg P.denAt (segmentParametersWithOffsets_projection k t u)).symm.trans h)
  have hQu (i : Fin m) : (Q i).IsRegularAt (a i) := (mem_iInter.mp hu.2.2 i).1
  refine ⟨hPu, hQu, ?_⟩
  have hnu (i : Fin m) : normalizingNumerator T₀ Fin.revPerm (L' i) (a i) ≠ 0 :=
    fun h => (mem_iInter.mp hu.2.2 i).2
      ((regularEval_normalizingNumeratorRegular Fin.revPerm (L' i) (a i)).trans h)
  obtain ⟨hb₀, hb'⟩ := hb u hu.1
  have hu₀ := hc s hb₀
  have hu' (i : Fin m) := hc' i (a i) (hb' i)
  have hnu₀ : normalizingNumerator T₀ w L s ≠ 0 :=
    fun h => (Finset.prod_ne_zero_iff.mpr fun i _ => hnu i)
      ((normalizingFactors_segmentReversal.{uF, uV} ψ ν n k π hL hL' a t).1.symm.trans h)
  let hPu' := RationalFamily.value_eq_smul_of_normalizing_relation (hG s) hnu₀ hPu hu₀.1
  let hQu' (i : Fin m) :=
    RationalFamily.value_eq_smul_of_normalizing_relation (hG' i (a i)) (hnu i) (hQu i) (hu' i).1
  let h := segmentReversal_normalized_inStages.{uF, uV} ψ ν n k π a t hπ hL hL'
    (fun i => (Q₀ i).value (a i)) (fun i => (hu' i).2) (P₀.value s) hu₀.2
  let M := @segmentReversalMapInStages.{uF, uV} p _ F T₀ m n k π a t
  exact hPu'.trans (h.trans (congrArg M (funext hQu').symm))

end Langlands.NormalizedIntertwining
