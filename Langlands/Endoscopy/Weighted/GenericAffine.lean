import Langlands.Endoscopy.Weighted.IndependentComplement
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.StdBasis

/-! # Affine systems at a moving point -/

noncomputable section

namespace Langlands.Endoscopy.Weighted

open Set Algebra

variable {k Ω ι σ : Type*} [Field k] [Field Ω] [Algebra k Ω]

/-- An affine system in parameters `Y` with independent rows and coefficients
algebraic over the coordinates `s`. -/
def GenericAffine (k : Type*) [Field k] {Ω : Type*} [Field Ω] [Algebra k Ω]
    [Fintype ι] (s : Set Ω) (Y : ι → Ω) (y : σ → Ω) : Prop :=
  ∃ (b : σ → Ω) (m : σ → ι → Ω), LinearIndependent Ω m ∧
    (∀ i, IsAlgebraic (adjoin k s) (b i)) ∧
    (∀ i j, IsAlgebraic (adjoin k s) (m i j)) ∧
    ∀ i, y i = b i + ∑ j, m i j * Y j

namespace GenericAffine

private theorem alg_mem {s : Set Ω} {x : Ω} (hx : x ∈ s) : IsAlgebraic (adjoin k s) x :=
  isAlgebraic_algebraMap (⟨x, subset_adjoin hx⟩ : adjoin k s)

private theorem independent [Finite ι] {Y : ι → Ω} (hY : IsTranscendenceBasis k Y)
    (z : ι → Ω) (hz : ∀ i, IsAlgebraic (adjoin k (range z)) (Y i)) :
    AlgebraicIndependent k z := by
  have : Algebra.IsAlgebraic (adjoin k (range z)) Ω := by
    constructor
    intro a
    apply IsAlgebraic.adjoin_of_forall_isAlgebraic (s := range Y) _ (hY.isAlgebraic.1 a)
    rintro _ ⟨⟨i, rfl⟩, _⟩
    exact hz i
  exact (Algebra.IsAlgebraic.isTranscendenceBasis_of_lift_le_trdeg_of_finite k z
    hY.lift_cardinalMk_eq_trdeg.le).1

private theorem exchange [Finite ι] {Y z : ι → Ω} (hY : IsTranscendenceBasis k Y)
    (t : Ω) (hz : ∀ i, IsAlgebraic (adjoin k ({t} ∪ range z)) (Y i)) :
    IndependentComplement k z := by
  classical
  by_cases hi : AlgebraicIndependent k z
  · exact .inl hi
  have ex : ∃ (s : Set ι) (i : ι), i ∉ s ∧ IsAlgebraic (adjoin k (z '' s)) (z i) := by
    by_contra he
    exact hi (algebraicIndependent_of_finite_type' (algebraMap k Ω).injective
      fun s _ _ i h h' => he ⟨s, i, h, h'⟩)
  obtain ⟨s, i, his, hz'⟩ := ex
  let w : ι → Ω := Function.update z i t
  have hne (j : ι) (hj : j ≠ i) : z j ∈ range w := ⟨j, Function.update_of_ne hj ..⟩
  have hw : AlgebraicIndependent k w := by
    apply independent hY
    intro j
    apply IsAlgebraic.adjoin_of_forall_isAlgebraic _ (hz j)
    rintro a ⟨ha, ha'⟩
    rcases ha with ha | ⟨l, rfl⟩
    · obtain rfl : a = t := ha
      exact (ha' ⟨i, Function.update_self ..⟩).elim
    by_cases h : l = i
    · subst l
      apply IsAlgebraic.tower_top_of_subalgebra_le _ hz'
      apply Algebra.adjoin_mono
      rintro _ ⟨l, hl, rfl⟩
      exact hne l (fun he => his (he ▸ hl))
    exact (ha' (hne l h)).elim
  right
  refine ⟨i, ?_⟩
  have hs := hw.comp (fun j : {j // j ≠ i} => j.val) Subtype.val_injective
  convert hs using 1
  funext j
  exact (Function.update_of_ne (β := fun _ => Ω) j.2 t z).symm

private def coeffField (k : Type*) [Field k] {Ω : Type*} [Field Ω] [Algebra k Ω]
    (s : Set Ω) : Subfield Ω where
  __ := (Subalgebra.algebraicClosure (adjoin k s) Ω).toSubring
  inv_mem' _ hx := IsAlgebraic.inv (R := adjoin k s) hx

variable [Fintype ι] {Y : ι → Ω} {s : Set Ω} {y : σ → Ω}

private theorem complete (h : GenericAffine k s Y y) :
    ∃ (z : ι → Ω) (u : σ ↪ ι), y = z ∘ u ∧
      ∀ i, IsAlgebraic (adjoin k (s ∪ range z)) (Y i) := by
  classical
  obtain ⟨b, m, hm, hb, hc, he⟩ := h
  let F := coeffField k s
  let r : σ → ι → F := fun i j => ⟨m i j, hc i j⟩
  let inc : (ι → F) →ₗ[F] (ι → Ω) :=
    { toFun := fun v i => (v i : Ω)
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have hr : LinearIndependent F r :=
    LinearIndependent.of_comp inc (hm.restrict_scalars' F)
  let S := hr.linearIndepOn_id.extend (subset_univ _)
  let B : Module.Basis S F (ι → F) := Module.Basis.extend hr.linearIndepOn_id
  let e := B.indexEquiv (Pi.basisFun F ι)
  let a : σ → S := fun i => ⟨r i, hr.linearIndepOn_id.subset_extend _ (mem_range_self _)⟩
  have ha : Function.Injective a := fun _ _ h => hr.injective (congrArg Subtype.val h)
  let u : σ ↪ ι := ⟨e ∘ a, e.injective.comp ha⟩
  let L : (ι → F) → Ω := fun v => ∑ j, (v j : Ω) * Y j
  let z : ι → Ω := Function.extend u y (L ∘ B ∘ e.symm)
  have hz (i : σ) : z (u i) = y i := u.injective.extend_apply _ _ _
  refine ⟨z, u, funext fun i => (hz i).symm, ?_⟩
  let A := adjoin k (s ∪ range z)
  have hle : adjoin k s ≤ A := Algebra.adjoin_mono subset_union_left
  have hL (v : ι → F) (hv : v ∈ Submodule.span F (range B)) : IsAlgebraic A (L v) := by
    induction hv using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨j, rfl⟩ := hv
      have hzj : IsAlgebraic A (z (e j)) := alg_mem (.inr (mem_range_self _))
      by_cases h : e j ∈ range u
      · obtain ⟨i, hi⟩ := h
        have hji : a i = j := e.injective hi
        subst j
        rw [← hi, hz, he] at hzj
        have hh := hzj.sub (IsAlgebraic.tower_top_of_subalgebra_le hle (hb i))
        rw [add_sub_cancel_left] at hh
        rw [show B (a i) = r i from Module.Basis.extend_apply_self _ _]
        exact hh
      · rw [show z (e j) = L (B j) by
          simp only [z, Function.extend_apply' _ _ _ h, Function.comp_apply, e.symm_apply_apply]]
          at hzj
        exact hzj
    | zero =>
      simpa [L] using (isAlgebraic_zero (R := A) (A := Ω))
    | add v w _ _ hv hw =>
      simpa [L, add_mul, Finset.sum_add_distrib] using hv.add hw
    | smul c v _ hv =>
      have hc : IsAlgebraic A (c : Ω) := IsAlgebraic.tower_top_of_subalgebra_le hle c.property
      simpa [L, mul_assoc, Finset.mul_sum] using hc.mul hv
  intro i
  have hi := hL (Pi.single i 1) (by rw [B.span_eq]; trivial)
  simpa [L, Pi.single_apply, apply_ite (fun c : F => (c : Ω))] using hi

theorem fixed (hY : IsTranscendenceBasis k Y) (h : GenericAffine k ∅ Y y) :
    AlgebraicIndependent k y := by
  obtain ⟨z, u, rfl, hz⟩ := h.complete
  have ha (i : ι) : IsAlgebraic (adjoin k (range z)) (Y i) :=
    IsAlgebraic.tower_top_of_subalgebra_le
      (Algebra.adjoin_mono (union_subset (empty_subset _) (Set.Subset.refl _))) (hz i)
  exact (independent hY z ha).comp u u.injective

theorem moving (hY : IsTranscendenceBasis k Y) {t : Ω} (h : GenericAffine k {t} Y y) :
    IndependentComplement k y := by
  obtain ⟨z, u, rfl, hz⟩ := h.complete
  exact (exchange hY t hz).comp u u.injective

end GenericAffine
end Langlands.Endoscopy.Weighted
