import Langlands.Group.GL.InversionRoots
import Langlands.Representation.NormalizedIntertwining.Archimedean.DiscreteSeriesHolomorphyReduction
import Langlands.Representation.NormalizedIntertwining.Archimedean.LanglandsQuotientImageReductionProof
import Langlands.Representation.NormalizedIntertwining.Archimedean.NormalizedComposition
import Langlands.Representation.NormalizedIntertwining.Archimedean.TemperedAdjacentReduction
import Langlands.Representation.NormalizedIntertwining.Archimedean.UnitaryIsomorphismReductionProof
import Langlands.Representation.NormalizedIntertwining.Archimedean.NormalizePresentation

/-!
# Proof of the reduction of MW Proposition I.10 for discrete series

Holomorphy of `N(σ, δ, ·)` at `s` follows by peeling off adjacent descents of `σ`: each
adjacent transposition is holomorphic at a difference of real part `> -1`, by
`DiscreteSeriesAdjacentHolomorphyFor` below `0` and by tempered holomorphy from `0` on, and
the cocycle relation composes holomorphic factors. For nonvanishing, let `ρ` sort the real
parts of `s` decreasingly. Then `σ = (σρ⁻¹)ρ`, the value of `N(ρ, δ, ·)` at `s` is bijective by
the cocycle relation with `ρ⁻¹`, and the value of `N(σρ⁻¹, ρδ, ·)` at `ρs` is nonzero by
tempered nonvanishing. See the paired Markdown.
-/

noncomputable section

open private bijective_of_comp_bijective from Langlands.Representation.NormalizedIntertwining.Archimedean.UnitaryIsomorphismReductionProof

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear

variable {F : Type} [RCLike F] [MeasurableSpace F] {S : ParameterSystem F}

private theorem exists_adjacent_descent_of_ne_one {m : ℕ} {σ : Equiv.Perm (Fin m)}
    (hσ : σ ≠ 1) : ∃ i j : Fin m, i.val + 1 = j.val ∧ σ j < σ i := by
  cases m with
  | zero => exact (hσ (Subsingleton.elim _ _)).elim
  | succ m => exact PositiveSpherical.exists_descent hσ

/-! ### Discrete series blocks are tempered -/

/-- Irreducible admissible discrete series blocks are irreducible admissible tempered blocks
when the discrete blocks of `S` have exponents of real part `0`. -/
theorem isTempered_of_isDiscreteSeries (hS : ∀ x, S.IsDiscrete x → S.exponentRe x = 0)
    {N : ℕ} {B : BlockShape N} {δ : Blocks F B}
    (hδ : ∀ l, (δ l).IsIrreducibleAdmissible ∧ ∃ t : ℝ, IsDiscreteSeriesBlock S (δ l) t) :
    ∀ l, (δ l).IsIrreducibleAdmissible ∧ IsTemperedBlock S (δ l) := by
  intro l
  obtain ⟨hirr, t, ht⟩ := hδ l
  exact ⟨hirr, isTemperedBlock_of_isDiscreteSeriesBlock hS ht⟩

/-! ### Normalized presentations -/

/-- Tempered holomorphy at the point `s_i = -i`, where every inversion difference is
positive, gives a normalized presentation of `N(σ, π, ·)` for tempered blocks. -/
theorem exists_normalizedPresentation_of_temperedHolomorphy
    (htemp : TemperedHolomorphyFor F S) (a : Fˣ) {N : ℕ} {B : BlockShape N} {π : Blocks F B}
    (hπ : ∀ i, (π i).IsIrreducibleAdmissible ∧ IsTemperedBlock S (π i))
    (σ : Equiv.Perm (Fin B.length)) : ∃ R, IsNormalizedPresentation S a σ π R := by
  let s : Fin B.length → ℂ := fun i => -(i.val : ℂ)
  have hs : ∀ ij ∈ permutationInversions B.length σ, 0 ≤ (s ij.1 - s ij.2).re := by
    intro ij hij
    have hi : ij.1.val < ij.2.val := ((mem_permutationInversions_iff _ _ _).mp hij).1
    have hi' : (ij.1.val : ℝ) < (ij.2.val : ℝ) := by exact_mod_cast hi
    simp only [s, Complex.sub_re, Complex.neg_re, Complex.natCast_re]
    linarith only [hi']
  obtain ⟨R, hR, -⟩ := (htemp a N B π hπ σ s hs).1
  exact ⟨R, hR⟩

/-! ### Holomorphy -/

/-- An adjacent transposition of discrete series is holomorphic where the real part of its
inversion difference is `> -1`. -/
theorem discreteSeries_adjacent_holomorphicAt (htemp : TemperedHolomorphyFor F S)
    (hadj : DiscreteSeriesAdjacentHolomorphyFor F S)
    (hS : ∀ x, S.IsDiscrete x → S.exponentRe x = 0) (a : Fˣ) {N : ℕ} {B : BlockShape N}
    {δ : Blocks F B}
    (hδ : ∀ l, (δ l).IsIrreducibleAdmissible ∧ ∃ t : ℝ, IsDiscreteSeriesBlock S (δ l) t)
    {i j : Fin B.length} (hij : j.val = i.val + 1) {s : Fin B.length → ℂ}
    (hs : -1 < (s i - s j).re) : IsNormalizedHolomorphicAt S a (Equiv.swap i j) δ s := by
  rcases lt_or_ge (s i - s j).re 0 with h | h
  · exact hadj a N B δ hδ i j hij s hs (h.trans one_pos)
  · refine (htemp a N B δ (isTempered_of_isDiscreteSeries hS hδ) (Equiv.swap i j) s ?_).1
    intro p hp
    rw [permutationInversions_adjacentSwap hij.symm] at hp
    obtain rfl := Finset.mem_singleton.mp hp
    exact h

/-- `N(σ, δ, ·)` for discrete series blocks is holomorphic at `s` when every inversion
`(i, j)` of `σ` has `Re(s_i - s_j) > -1`: induction on the number of inversions, peeling off
an adjacent descent. -/
theorem discreteSeries_holomorphicAt_of_inversions (hcoc : NormalizedCocycleFor F S)
    (htemp : TemperedHolomorphyFor F S) (hadj : DiscreteSeriesAdjacentHolomorphyFor F S)
    (hε : ∀ a xs ys, Differentiable ℂ (fun z => (S.pairEpsilon xs ys a z : ℂ)))
    (hS : ∀ x, S.IsDiscrete x → S.exponentRe x = 0) (a : Fˣ) {N : ℕ} {B : BlockShape N}
    (δ : Blocks F B)
    (hδ : ∀ l, (δ l).IsIrreducibleAdmissible ∧ ∃ t : ℝ, IsDiscreteSeriesBlock S (δ l) t)
    (σ : Equiv.Perm (Fin B.length)) (s : Fin B.length → ℂ)
    (hs : ∀ ij ∈ permutationInversions B.length σ, -1 < (s ij.1 - s ij.2).re) :
    IsNormalizedHolomorphicAt S a σ δ s := by
  suffices h : ∀ k (B' : BlockShape N) (δ' : Blocks F B'),
      (∀ l, (δ' l).IsIrreducibleAdmissible ∧ ∃ t : ℝ, IsDiscreteSeriesBlock S (δ' l) t) →
      ∀ (σ' : Equiv.Perm (Fin B'.length)), permutationInversionCount B'.length σ' = k →
        ∀ s' : Fin B'.length → ℂ,
          (∀ ij ∈ permutationInversions B'.length σ', -1 < (s' ij.1 - s' ij.2).re) →
          IsNormalizedHolomorphicAt S a σ' δ' s' from h _ B δ hδ σ rfl s hs
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    clear B δ hδ σ s hs
    intro B δ hδ σ hk s hs
    have hT := isTempered_of_isDiscreteSeries hS hδ
    by_cases hσ : σ = 1
    · subst σ
      obtain ⟨ds, hds⟩ := exists_temperedBlockParameters S (fun l => (hT l).2)
      exact normalizedHolomorphicAt_one S a δ s hds.1
    obtain ⟨i, j, hij, hd⟩ := exists_adjacent_descent_of_ne_one hσ
    let τ := Equiv.swap i j
    have hprod : (σ * τ) * τ = σ := by simp [τ, mul_assoc]
    have hcount : permutationInversionCount B.length (σ * τ) + 1 =
        permutationInversionCount B.length σ :=
      permutationInversionCount_mul_simpleReflection hij hd
    have hlen : permutationInversionCount B.length ((σ * τ) * τ) =
        permutationInversionCount B.length (σ * τ) + permutationInversionCount B.length τ := by
      rw [hprod, show permutationInversionCount B.length τ = 1 from
        permutationInversionCount_simpleReflection hij]
      exact hcount.symm
    have hlt : i < j := by rw [Fin.lt_def]; omega
    have hpair : (i, j) ∈ permutationInversions B.length σ :=
      (mem_permutationInversions_iff _ _ _).mpr ⟨hlt, hd⟩
    have hfirst : IsNormalizedHolomorphicAt S a τ δ s :=
      discreteSeries_adjacent_holomorphicAt htemp hadj hS a hδ hij.symm (hs _ hpair)
    have hdesc : permutationInversionCount B.length (σ * τ) < k := by omega
    have hs' (ab) (hab : ab ∈ permutationInversions B.length (σ * τ)) :
        -1 < (permutedParameter τ s ab.1 - permutedParameter τ s ab.2).re := by
      refine hs (τ.symm ab.1, τ.symm ab.2) ?_
      rw [← hprod, (permutationInversions_mul_of_length_additive (σ * τ) τ hlen).1]
      exact Finset.mem_union_right _ (Finset.mem_map.mpr ⟨ab, hab, rfl⟩)
    have hsecond := ih _ hdesc (permutedShape B τ) (permutedBlocks τ δ)
      (fun l => hδ (τ⁻¹ l)) (σ * τ) rfl (permutedParameter τ s) hs'
    have hR := exists_normalizedPresentation_of_temperedHolomorphy htemp a hT ((σ * τ) * τ)
    exact hprod ▸ normalizedHolomorphicAt_mul hcoc (hε a) (fun l => (hδ l).1) hfirst hsecond hR

/-! ### Bijective values -/

/-- If `N(ρ⁻¹, ρπ, ·)` is holomorphic at `ρs` and `N(ρ, ρ⁻¹ρπ, ·)` at `ρ⁻¹ρs`, every value of
`N(ρ, π, ·)` at `s` is bijective: by the cocycle relation both composites with the value of
`N(ρ⁻¹, ρπ, ·)` are values of the identity. -/
theorem normalizedValue_bijective_of_inverse (hcoc : NormalizedCocycleFor F S) {a : Fˣ}
    {N : ℕ} {B : BlockShape N} {π : Blocks F B} (hπ : ∀ i, (π i).IsIrreducibleAdmissible)
    {ρ : Equiv.Perm (Fin B.length)} {s : Fin B.length → ℂ}
    {A : InducedMap π s (permutedBlocks ρ π) (permutedParameter ρ s)}
    (hA : IsNormalizedValue S a ρ π s A)
    (hQ : IsNormalizedHolomorphicAt S a (B := permutedShape B ρ) ρ⁻¹ (permutedBlocks ρ π)
      (permutedParameter ρ s))
    (hR : IsNormalizedHolomorphicAt S a (B := permutedShape (permutedShape B ρ) ρ⁻¹) ρ⁻¹⁻¹
      (permutedBlocks (B := permutedShape B ρ) ρ⁻¹ (permutedBlocks ρ π))
      (permutedParameter (B := permutedShape B ρ) ρ⁻¹ (permutedParameter ρ s))) :
    Function.Bijective A.1 := by
  obtain ⟨P, hP, hPs, rfl⟩ := hA
  obtain ⟨Q, hQ, hQs⟩ := hQ
  obtain ⟨R, hR, hRs⟩ := hR
  have hπ' (i : Fin (permutedShape B ρ).length) :
      (permutedBlocks ρ π i).IsIrreducibleAdmissible :=
    hπ (ρ⁻¹ i)
  have hcomp := bijective_comp_of_mul_eq_one hcoc hπ (inv_mul_cancel ρ) hP hQ hPs hQs
  have hcomp' := bijective_comp_of_mul_eq_one hcoc hπ' (inv_mul_cancel ρ⁻¹) hQ hR hQs hRs
  exact bijective_of_comp_bijective hcomp hcomp'

/-! ### The reduction -/

set_option maxHeartbeats 400000 in
/-- MW Proposition I.10 for discrete series from the cocycle relation, tempered holomorphy
and nonvanishing, and holomorphy for adjacent discrete series with `|Re(s_i - s_j)| < 1`. -/
theorem discreteSeriesHolomorphyFor_of_inputs (hcoc : NormalizedCocycleFor F S)
    (htemp : TemperedHolomorphyFor F S) (hadj : DiscreteSeriesAdjacentHolomorphyFor F S)
    (hε : ∀ a xs ys, Differentiable ℂ (fun z => (S.pairEpsilon xs ys a z : ℂ)))
    (hS : ∀ x, S.IsDiscrete x → S.exponentRe x = 0) : DiscreteSeriesHolomorphyFor F S := by
  intro a N B δ hδ σ s hs
  have hirr : ∀ l, (δ l).IsIrreducibleAdmissible := fun l => (hδ l).1
  refine ⟨discreteSeries_holomorphicAt_of_inversions hcoc htemp hadj hε hS a δ hδ σ s
    fun ij hij => hs _ _ ((mem_permutationInversions_iff _ _ _).mp hij).1, ?_⟩
  -- `ρ` sorts the real parts of `s` decreasingly: `t = ρs` has antitone real parts.
  let τ := Tuple.sort (fun i => -(s i).re)
  let ρ : Equiv.Perm (Fin B.length) := τ⁻¹
  let t := permutedParameter ρ s
  have ht : Antitone (fun i => (t i).re) := by
    intro i j hij
    exact neg_le_neg_iff.mp (Tuple.monotone_sort (fun i => -(s i).re) hij)
  have hδρ (l : Fin (permutedShape B ρ).length) :
      (permutedBlocks ρ δ l).IsIrreducibleAdmissible ∧
        ∃ t : ℝ, IsDiscreteSeriesBlock S (permutedBlocks ρ δ l) t :=
    hδ (ρ⁻¹ l)
  have hTρ := isTempered_of_isDiscreteSeries hS hδρ
  -- The value `C` of `N(ρ, δ, ·)` at `s` is bijective.
  obtain ⟨P, hP, hPs⟩ := discreteSeries_holomorphicAt_of_inversions hcoc htemp hadj hε hS a δ
    hδ ρ s fun ij hij => hs _ _ ((mem_permutationInversions_iff _ _ _).mp hij).1
  have hC : IsNormalizedValue S a ρ δ s (P.value s) := ⟨P, hP, hPs, rfl⟩
  have hQ : IsNormalizedHolomorphicAt S a (B := permutedShape B ρ) ρ⁻¹
      (permutedBlocks ρ δ) t :=
    (htemp a N (permutedShape B ρ) (permutedBlocks ρ δ) hTρ ρ⁻¹ t fun ij hij => by
      rw [Complex.sub_re, sub_nonneg]
      exact ht ((mem_permutationInversions_iff _ _ _).mp hij).1.le).1
  have hR : IsNormalizedHolomorphicAt S a (B := permutedShape (permutedShape B ρ) ρ⁻¹) ρ⁻¹⁻¹
      (permutedBlocks (B := permutedShape B ρ) ρ⁻¹ (permutedBlocks ρ δ))
      (permutedParameter (B := permutedShape B ρ) ρ⁻¹ t) := by
    have hδρρ (l : Fin (permutedShape (permutedShape B ρ) ρ⁻¹).length) :
        (permutedBlocks (B := permutedShape B ρ) ρ⁻¹ (permutedBlocks ρ δ) l).IsIrreducibleAdmissible ∧
          ∃ u : ℝ, IsDiscreteSeriesBlock S
            (permutedBlocks (B := permutedShape B ρ) ρ⁻¹ (permutedBlocks ρ δ) l) u :=
      hδρ (ρ⁻¹⁻¹ l)
    refine discreteSeries_holomorphicAt_of_inversions hcoc htemp hadj hε hS a
      (permutedBlocks (B := permutedShape B ρ) ρ⁻¹ (permutedBlocks ρ δ))
      hδρρ ρ⁻¹⁻¹ _ fun ij hij => ?_
    have hlt := ((mem_permutationInversions_iff _ _ _).mp hij).1
    change -1 < (s (ρ⁻¹ (ρ⁻¹⁻¹ ij.1)) - s (ρ⁻¹ (ρ⁻¹⁻¹ ij.2))).re
    have hinv (i : Fin B.length) : ρ⁻¹ (ρ⁻¹⁻¹ i) = i :=
      (ρ⁻¹ : Equiv.Perm (Fin B.length)).apply_symm_apply i
    rw [hinv ij.1, hinv ij.2]
    exact hs _ _ hlt
  have hbij : Function.Bijective (P.value s).1 :=
    normalizedValue_bijective_of_inverse hcoc hirr hC hQ hR
  -- The value `D` of `N(σρ⁻¹, ρδ, ·)` at `t` is nonzero, and `E = D ∘ C`.
  have htσ := htemp a N (permutedShape B ρ) (permutedBlocks ρ δ) hTρ (σ * ρ⁻¹) t
    fun ij hij => by
      rw [Complex.sub_re, sub_nonneg]
      exact ht ((mem_permutationInversions_iff _ _ _).mp hij).1.le
  obtain ⟨Q', hQ', hQ's⟩ := htσ.1
  have hD : IsNormalizedValue S a (B := permutedShape B ρ) (σ * ρ⁻¹) (permutedBlocks ρ δ) t
      (Q'.value t) := ⟨Q', hQ', hQ's, rfl⟩
  have hDne := htσ.2 _ hD
  have key : ∀ E, IsNormalizedValue S a ((σ * ρ⁻¹) * ρ) δ s E → E ≠ 0 := by
    intro E hE hE0
    have hcomp := normalizedValue_comp hcoc hirr ρ (σ * ρ⁻¹) s hC hD hE
    subst hE0
    apply hDne
    apply Subtype.ext
    apply LinearMap.ext
    intro y
    obtain ⟨x, rfl⟩ := hbij.2 y
    exact (LinearMap.congr_fun hcomp x).symm
  rw [inv_mul_cancel_right] at key
  exact key

/-- The cocycle relation, tempered holomorphy and nonvanishing, and holomorphy for adjacent
discrete series with `|Re(s_i - s_j)| < 1` imply MW Proposition I.10 for discrete series
blocks, for `GL_N(ℝ)` and for `GL_N(ℂ)`. -/
theorem discreteSeriesHolomorphyReduction : DiscreteSeriesHolomorphyReductionStatement :=
  fun hcoc htemp hadj =>
    ⟨discreteSeriesHolomorphyFor_of_inputs hcoc.1 htemp.1 hadj.1 realPairEpsilon_differentiable
        fun _ hx => hx.1,
      discreteSeriesHolomorphyFor_of_inputs hcoc.2 htemp.2 hadj.2
        complexPairEpsilon_differentiable fun _ hx => hx⟩

end Langlands.NormalizedIntertwining.Archimedean
