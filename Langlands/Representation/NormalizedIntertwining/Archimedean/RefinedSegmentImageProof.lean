import Langlands.Representation.NormalizedIntertwining.Archimedean.RefinedDiscreteImageAtPoint
import Langlands.Representation.NormalizedIntertwining.Archimedean.DiscreteSeriesPointQuotientImage
import Langlands.Representation.NormalizedIntertwining.Archimedean.TemperedNonvanishingReduction

/-! # The image comparison for the flattened segment operators -/

noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean

open GeneralLinear Geometric

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 10000

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The nonnegative inversion bounds compose. An inverted pair either changes order
in the first permutation or stays ordered there and changes order in the second. -/
theorem inversion_real_nonneg_mul {N : ℕ} {B : BlockShape N}
    (σ τ : Equiv.Perm (Fin B.length)) (s : Fin B.length → ℂ)
    (hσ : ∀ ij ∈ permutationInversions B.length σ, 0 ≤ (s ij.1 - s ij.2).re)
    (hτ : ∀ ij ∈ permutationInversions B.length τ,
      0 ≤ (permutedParameter (B := B) σ s ij.1 - permutedParameter (B := B) σ s ij.2).re) :
    ∀ ij ∈ permutationInversions B.length (τ * σ), 0 ≤ (s ij.1 - s ij.2).re := by
  rintro ⟨i, j⟩ hij
  obtain ⟨hij, hprod⟩ := (mem_permutationInversions_iff _ _ _).mp hij
  by_cases h : σ j < σ i
  · exact hσ (i, j) ((mem_permutationInversions_iff _ _ _).mpr ⟨hij, h⟩)
  · have hlt : σ i < σ j := lt_of_le_of_ne (le_of_not_gt h) (fun he => hij.ne (σ.injective he))
    have h' := hτ (σ i, σ j) ((mem_permutationInversions_iff _ _ _).mpr ⟨hlt, hprod⟩)
    change 0 ≤ (s (σ.symm (σ i)) - s (σ.symm (σ j))).re at h'
    rwa [σ.symm_apply_apply, σ.symm_apply_apply] at h'

variable {F : Type} [RCLike F] [MeasurableSpace F] {S : ParameterSystem F}

/-- The three normalized arrows are regular at the point, and the full arrow covers
the image of the arrow starting at the intermediate order. -/
def RegularRangeComparison (S : ParameterSystem F) {N : ℕ} {B : BlockShape N} (a : Fˣ) (D : Blocks F B)
    (s : Fin B.length → ℂ) (ξ W : Equiv.Perm (Fin B.length)) : Prop :=
  let D₂ := permutedBlocks ξ D
  let s₂ := permutedParameter (B := B) ξ s
  IsNormalizedHolomorphicAt S a (B := B) ξ D s ∧
  IsNormalizedHolomorphicAt S a (B := permutedShape B ξ) W D₂ s₂ ∧
  IsNormalizedHolomorphicAt S a (B := B) (W * ξ) D s ∧
  ∃ A₂ A₃, IsNormalizedValue S a (B := permutedShape B ξ) W D₂ s₂ A₂ ∧
    IsNormalizedValue S a (B := B) (W * ξ) D s A₃ ∧ LinearMap.range A₂.1 ≤ LinearMap.range A₃.1

section Composition

variable {N : ℕ} {B : BlockShape N} {D : Blocks F B} {a : Fˣ} (s : Fin B.length → ℂ)
  (ξ V R T : Equiv.Perm (Fin B.length))

set_option maxHeartbeats 12000000 in
/-- At a regular point the two factorizations through the same last arrow transfer
the grouped range inclusion to the two normalized operators on the copy order. -/
private theorem range_le_of_grouped_composition (hcoc : DiscreteSeriesNormalizedCocycleFor F S)
    (hD : ∀ i, (D i).IsIrreducibleAdmissible ∧ ∃ x : ℝ, IsDiscreteSeriesBlock S (D i) x) :
    let ν := V * ξ
    let D₂ := permutedBlocks ξ D
    let s₂ := permutedParameter (B := B) ξ s
    let Dg := permutedBlocks ν D
    let sg := permutedParameter (B := B) ν s
    let Du := permutedBlocks (R * ν) D
    let su := permutedParameter (B := B) (R * ν) s
    IsNormalizedHolomorphicAt S a (B := permutedShape B ξ) V D₂ s₂ →
    IsNormalizedHolomorphicAt S a (B := permutedShape B ν) R Dg sg →
    IsNormalizedHolomorphicAt S a (B := permutedShape B ξ) (R * V) D₂ s₂ →
    IsNormalizedHolomorphicAt S a (R * ν) D s →
    IsNormalizedHolomorphicAt S a (B := permutedShape B (R * ν)) T Du su →
    (∀ G₂ G₃, IsNormalizedValue S a (B := permutedShape B ν) R Dg sg G₂ →
      IsNormalizedValue S a (R * ν) D s G₃ → LinearMap.range G₂.1 ≤ LinearMap.range G₃.1) →
    ∀ A₂ A₃, IsNormalizedValue S a (B := permutedShape B ξ) (T * (R * V)) D₂ s₂ A₂ →
      IsNormalizedValue S a (T * (R * ν)) D s A₃ → LinearMap.range A₂.1 ≤ LinearMap.range A₃.1 := by
  intro ν D₂ s₂ Dg sg Du su
  rintro ⟨PV, hPV, hPVr⟩ ⟨PR, hPR, hPRr⟩ ⟨PW, hPW, hPWr⟩ ⟨PQ, hPQ, hPQr⟩
    ⟨PT, hPT, hPTr⟩ hgroup A₂ A₃ h₂ h₃
  let AV := PV.value s₂
  let AR := PR.value sg
  let AW := PW.value s₂
  let AQ := PQ.value s
  let AT := PT.value su
  have hAV : IsNormalizedValue S a (B := permutedShape B ξ) V D₂ s₂ AV := ⟨PV, hPV, hPVr, rfl⟩
  have hAR : IsNormalizedValue S a (B := permutedShape B ν) R Dg sg AR := ⟨PR, hPR, hPRr, rfl⟩
  have hAW : IsNormalizedValue S a (B := permutedShape B ξ) (R * V) D₂ s₂ AW := ⟨PW, hPW, hPWr, rfl⟩
  have hAQ : IsNormalizedValue S a (R * ν) D s AQ := ⟨PQ, hPQ, hPQr, rfl⟩
  have hAT : IsNormalizedValue S a (B := permutedShape B (R * ν)) T Du su AT := ⟨PT, hPT, hPTr, rfl⟩
  have hD₂ (j : Fin B.length) :
      (D₂ j).IsIrreducibleAdmissible ∧ ∃ x : ℝ, IsDiscreteSeriesBlock S (D₂ j) x := hD (ξ⁻¹ j)
  have hW := normalizedValue_compAt (B := permutedShape B ξ) (π := D₂) (a := a)
    (hcoc a N (permutedShape B ξ) D₂ hD₂ V R) s₂ (A := AV) (D := AR) (E := AW) hAV hAR hAW
  have hleft := normalizedValue_compAt (B := permutedShape B ξ) (π := D₂) (a := a)
    (hcoc a N (permutedShape B ξ) D₂ hD₂ (R * V) T) s₂
    (A := AW) (D := AT) (E := A₂) hAW hAT h₂
  have hright := normalizedValue_compAt (B := B) (π := D) (a := a)
    (hcoc a N B D hD (R * ν) T) s (A := AQ) (D := AT) (E := A₃) hAQ hAT h₃
  intro y hy
  obtain ⟨g, rfl⟩ := hy
  have hmem : AR.1 (AV.1 g) ∈ LinearMap.range AQ.1 := hgroup AR AQ hAR hAQ ⟨AV.1 g, rfl⟩
  obtain ⟨f, hf⟩ := hmem
  exact ⟨f, (LinearMap.congr_fun hright f).trans
    ((congrArg AT.1 hf).trans ((congrArg AT.1 (LinearMap.congr_fun hW g)).symm.trans
      (LinearMap.congr_fun hleft g).symm))⟩

set_option maxHeartbeats 8500000 in
/-- The cocycle and the three inversion bounds suffice once the grouped reversal
image is known and the initial parameters satisfy the discrete-series gap. -/
private theorem refined_range_of_regrouping (hcoc : DiscreteSeriesNormalizedCocycleFor F S)
    (hT : TemperedHolomorphyOnClosedCone S) (hDhol : DiscreteSeriesHolomorphyFor F S)
    (hd : ∀ j, (D j).IsIrreducibleAdmissible ∧ ∃ x : ℝ, IsDiscreteSeriesBlock S (D j) x)
    (htemp : ∀ j, IsTemperedBlock S (D j)) (ν : Equiv.Perm (Fin B.length)) (hν : V * ξ = ν)
    (ha : ∀ i j : Fin B.length, i < j → -1 < (s i - s j).re) :
    let tr := permutedParameter (B := B) ξ s
    let Dg := permutedBlocks ν D
    let tg := permutedParameter (B := B) ν s
    let tu := permutedParameter (B := B) (R * ν) s
    let W := T * (R * V)
    (∀ ij ∈ permutationInversions B.length V, 0 ≤ (tr ij.1 - tr ij.2).re) →
    (∀ ij ∈ permutationInversions B.length R, 0 ≤ (tg ij.1 - tg ij.2).re) →
    (∀ ij ∈ permutationInversions B.length T, 0 ≤ (tu ij.1 - tu ij.2).re) →
    (∀ G₂ G₃, IsNormalizedValue S a (B := permutedShape B ν) R Dg tg G₂ →
      IsNormalizedValue S a (R * ν) D s G₃ → LinearMap.range G₂.1 ≤ LinearMap.range G₃.1) →
    RegularRangeComparison S (B := B) a D s ξ W := by
  subst ν
  intro tr Dg tg tu W hVb hRb hTb hGroup
  let Dr := permutedBlocks ξ D
  let ν := V * ξ
  let Du := permutedBlocks (R * ν) D
  have htemp' (σ : Equiv.Perm (Fin B.length)) (j : Fin B.length) :
      (permutedBlocks σ D j).IsIrreducibleAdmissible ∧ IsTemperedBlock S (permutedBlocks σ D j) :=
    ⟨(hd (σ⁻¹ j)).1, htemp (σ⁻¹ j)⟩
  have hRVb := inversion_real_nonneg_mul (B := permutedShape B ξ) V R tr hVb hRb
  have hWb := inversion_real_nonneg_mul (B := permutedShape B ξ) (R * V) T tr hRVb hTb
  have hVhol := hT a N (permutedShape B ξ) Dr (htemp' ξ) V tr hVb
  have hRhol := hT a N (permutedShape B ν) Dg (htemp' ν) R tg hRb
  have hRVhol := hT a N (permutedShape B ξ) Dr (htemp' ξ) (R * V) tr hRVb
  have hThol := hT a N (permutedShape B (R * ν)) Du (htemp' (R * ν)) T tu hTb
  have hI₁ := (hDhol a N B D hd ξ s ha).1
  have hIr := (hDhol a N B D hd (R * ν) s ha).1
  have hI₂ := hT a N (permutedShape B ξ) Dr (htemp' ξ) W tr hWb
  have hI₃ := (hDhol a N B D hd (W * ξ) s ha).1
  refine ⟨hI₁, hI₂, hI₃, ?_⟩
  obtain ⟨P₂, hP₂, hP₂r⟩ := hI₂
  obtain ⟨P₃, hP₃, hP₃r⟩ := hI₃
  let A₂ := P₂.value tr
  let A₃ := P₃.value s
  have h₂ : IsNormalizedValue S a (B := permutedShape B ξ) W Dr tr A₂ := ⟨P₂, hP₂, hP₂r, rfl⟩
  have h₃ : IsNormalizedValue S a (B := B) (W * ξ) D s A₃ := ⟨P₃, hP₃, hP₃r, rfl⟩
  exact ⟨A₂, A₃, h₂, h₃, range_le_of_grouped_composition (B := B) (D := D) (a := a)
    s ξ V R T hcoc hd hVhol hRhol hRVhol hIr hThol hGroup A₂ A₃ h₂ h₃⟩

end Composition

namespace SegmentRefinement

variable {m : ℕ} {n : Fin m → ℕ} (k : Fin m → ℕ) {C : ∀ i, BlockShape (n i + 1)}
  (δ : ∀ i, Blocks F (C i)) (v : ∀ i, Fin (C i).length → ℝ) (s : Fin m → ℂ)

set_option maxHeartbeats 2500000 in
/-- For the flattened data satisfying the refined bounds, both arrows are regular,
and the image of the reversal in copy order lies in the image of the full operator. -/
theorem refinedImageAtPoint_of_discreteSeriesCocycle (hS : ∀ x, S.IsDiscrete x → S.exponentRe x = 0)
    (hcoc : DiscreteSeriesNormalizedCocycleFor F S) (hT : TemperedHolomorphyOnClosedCone S)
    (hDhol : DiscreteSeriesHolomorphyFor F S) (hD : DiscreteSeriesSegmentDiagramAtPointFor F S)
    (hE : SegmentQuotientExistenceFor F S) (a : Fˣ)
    (hδ : ∀ i l, (δ i l).IsIrreducibleAdmissible ∧ ∃ x : ℝ, IsDiscreteSeriesBlock S (δ i l) x)
    (p : Equiv.Perm (Fin (∑ i, (k i + 1)))) (ε : ℝ)
    (hv : ∀ i l, |v i l| < 1 / 2 ∧ ε ≤ 1 - 2 * |v i l|)
    (hc : ∀ i j : Fin m, i < j → -ε < (s i - s j).re) :
    let E := flatShape k C p
    let D := copyBlocks k δ p
    let t := copyParameter k v s p
    let ξ := toCopies k C p
    let ν := toGrouped k C p
    let R := groupedReversal k C p
    let W := (ξ * ν⁻¹) * R * (ν * ξ⁻¹)
    (∀ i j : Fin E.length, i < j → -1 < (t i - t j).re) →
    RegularRangeComparison S (B := E) a D t ξ W := by
  intro E D t ξ ν R W ha
  let T := ξ * ν⁻¹
  let V := ν * ξ⁻¹
  have hν : V * ξ = ν := by simp [V, mul_assoc]
  have hd (j : Fin E.length) : (D j).IsIrreducibleAdmissible ∧
      ∃ x : ℝ, IsDiscreteSeriesBlock S (D j) x :=
    hδ (copyLabel k C p j).1.1 (copyLabel k C p j).1.2
  have htemp (j : Fin E.length) : IsTemperedBlock S (D j) :=
    isTemperedBlock_of_exists_isDiscreteSeriesBlock S hS (hd j).2
  obtain ⟨hVb, hRb, hTb⟩ := regrouping_inversion_bounds k v s p (fun i l => (hv i l).1)
  have hGroup := regrouped_image_le k δ v s hD hE a hδ p ε hv hc ha
  have h := refined_range_of_regrouping (B := E) (D := D) (a := a) t ξ V R T
    hcoc hT hDhol hd htemp ν hν ha hVb hRb hTb hGroup
  exact h

/-- The refined comparison obtained from the cocycle on all irreducible admissible blocks. -/
theorem refinedImageAtPoint (hS : ∀ x, S.IsDiscrete x → S.exponentRe x = 0)
    (hcoc : NormalizedCocycleFor F S) (hT : TemperedHolomorphyOnClosedCone S)
    (hDhol : DiscreteSeriesHolomorphyFor F S) (hD : DiscreteSeriesSegmentDiagramAtPointFor F S)
    (hE : SegmentQuotientExistenceFor F S) (a : Fˣ)
    (hδ : ∀ i l, (δ i l).IsIrreducibleAdmissible ∧ ∃ x : ℝ, IsDiscreteSeriesBlock S (δ i l) x)
    (p : Equiv.Perm (Fin (∑ i, (k i + 1)))) (ε : ℝ)
    (hv : ∀ i l, |v i l| < 1 / 2 ∧ ε ≤ 1 - 2 * |v i l|)
    (hc : ∀ i j : Fin m, i < j → -ε < (s i - s j).re) :
    let E := flatShape k C p
    let D := copyBlocks k δ p
    let t := copyParameter k v s p
    let ξ := toCopies k C p
    let ν := toGrouped k C p
    let R := groupedReversal k C p
    let W := (ξ * ν⁻¹) * R * (ν * ξ⁻¹)
    (∀ i j : Fin E.length, i < j → -1 < (t i - t j).re) →
    RegularRangeComparison S (B := E) a D t ξ W :=
  refinedImageAtPoint_of_discreteSeriesCocycle k δ v s hS
    (fun a N B D hD => hcoc a N B D (fun i => (hD i).1)) hT hDhol hD hE a hδ p ε hv hc

end SegmentRefinement

end Langlands.NormalizedIntertwining.Archimedean
