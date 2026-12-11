import Langlands.Representation.NormalizedIntertwining.Archimedean.SegmentQuotientCoarseComposition
import Langlands.Representation.NormalizedIntertwining.Archimedean.SegmentQuotientHolomorphyReduction
import Langlands.Representation.NormalizedIntertwining.Archimedean.SegmentQuotientFactorizationReduction
import Langlands.Representation.NormalizedIntertwining.Archimedean.RestrictedCocycleProof

/-! # Transfer of the fine reversal image across a coarse segment permutation -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.Archimedean Langlands.GeneralLinear Langlands.LocalFactor.Archimedean
open private range_value_eq from
  Langlands.Representation.NormalizedIntertwining.Archimedean.SegmentQuotientHolomorphyReduction

attribute [local instance 100] LieRing.ofAssociativeRing

variable {F : Type} [RCLike F] [MeasurableSpace F] {S : ParameterSystem F}

section Range

variable {N : ℕ} {ι : Type} [Fintype ι] {B C D V BJ : BlockShape N}
  {π : Blocks F B} {ρ : Blocks F C} {η : Blocks F D} {ν : Blocks F V} {J : Blocks F BJ}
  {θ : (ι → ℂ) → Fin B.length → ℂ} {χ : (ι → ℂ) → Fin C.length → ℂ}
  {ψ : (ι → ℂ) → Fin D.length → ℂ} {ω : (ι → ℂ) → Fin V.length → ℂ}
  {μ : (ι → ℂ) → Fin BJ.length → ℂ}

omit [MeasurableSpace F] in
set_option maxHeartbeats 1500000 in
private theorem range_eq_of_cleared_swap
    (P₁ : MeromorphicFamily π ρ θ χ) (P₂ : MeromorphicFamily ρ η χ ψ)
    (P₃ : MeromorphicFamily π η θ ψ) (G : MeromorphicFamily η ν ψ ω)
    (P₅ : MeromorphicFamily π ν θ ω) (Q : MeromorphicFamily J ν μ ω)
    (E : ∀ t, InducedMap J (μ t) η (ψ t))
    (e : CompactChart F BJ →ₗ[ℂ] CompactChart F D)
    (he : ∀ t f, compactRestriction ((E t).1 f) = e (compactRestriction f))
    (hi : ∀ t, Function.Injective (E t).1)
    (hadm : ∀ i, IsAdmissibleGKModule (η i).gkRep)
    (hrange : ∀ t, P₂.IsRegularAt t → LinearMap.range (P₂.value t).1 = LinearMap.range (E t).1)
    (hcoc₁ : ∀ t, P₃.den t • (P₂.num t).1.comp (P₁.num t).1 =
      (P₁.den t * P₂.den t) • (P₃.num t).1)
    (hcoc₂ : ∀ t, P₅.den t • (G.num t).1.comp (P₃.num t).1 =
      (P₃.den t * G.den t) • (P₅.num t).1)
    (hQ : ∀ t f, G.den t • (Q.num t).1 f = Q.den t • (G.num t).1 ((E t).1 f))
    (hω : Continuous ω) {s : ι → ℂ}
    (h₃s : P₃.IsRegularAt s) (h₅s : P₅.IsRegularAt s) (hQs : Q.IsRegularAt s)
    (hs : LinearMap.range (E s).1 ≤ LinearMap.range (P₃.value s).1) :
    LinearMap.range (P₅.value s).1 = LinearMap.range (Q.value s).1 := by
  have h₁dense := dense_ne_zero_of_differentiable P₁.den_differentiable P₁.den_ne_zero
  have h₂dense := dense_ne_zero_of_differentiable P₂.den_differentiable P₂.den_ne_zero
  have h₁open : IsOpen {t | P₁.den t ≠ 0} :=
    isOpen_ne_fun P₁.den_differentiable.continuous continuous_const
  have hnum : ∀ t, LinearMap.range (P₃.num t).1 ≤ LinearMap.range (E t).1 := by
    apply P₃.range_le_of_dense hadm E e he (h₁dense.inter_of_isOpen_left h₂dense h₁open)
    rintro t ⟨h₁t, h₂t⟩
    rw [← hrange t h₂t, range_value_eq P₂ h₂t]
    rintro _ ⟨f, rfl⟩
    apply ((LinearMap.range (P₂.num t).1).smul_mem_iff (mul_ne_zero h₁t h₂t)).mp
    have hf : P₃.den t • (P₂.num t).1 ((P₁.num t).1 f) =
        (P₁.den t * P₂.den t) • (P₃.num t).1 f :=
      LinearMap.congr_fun (hcoc₁ t) f
    exact hf ▸ Submodule.smul_mem _ _ ⟨_, rfl⟩
  have hlift (t : ι → ℂ) (ht : P₃.IsRegularAt t) (f : inducedKFinite π (θ t)) :
      ∃ g, (E t).1 g = (P₃.value t).1 f := by
    apply hnum t
    rw [← range_value_eq P₃ ht]
    exact LinearMap.mem_range_self _ _
  have hvalue (f : inducedKFinite π (θ s)) (g : inducedKFinite J (μ s))
      (h : (E s).1 g = (P₃.value s).1 f) :
      (Q.value s).1 g = (P₅.value s).1 f := by
    apply Subtype.ext
    exact value_eq_value_of_cleared_cocycle P₃ G P₅ Q E e he hi hadm hlift
      (fun t x => congrArg Subtype.val (LinearMap.congr_fun (hcoc₂ t) x))
      (fun t x => congrArg Subtype.val (hQ t x)) hω hω h₃s h₅s hQs f g h
  apply le_antisymm
  · rintro _ ⟨f, rfl⟩
    obtain ⟨g, hg⟩ := hlift s h₃s f
    exact ⟨g, hvalue f g hg⟩
  · rintro _ ⟨g, rfl⟩
    obtain ⟨f, hf⟩ := hs (LinearMap.mem_range_self (E s).1 g)
    exact ⟨f, (hvalue f g hf.symm).symm⟩

end Range

/-- When a restricted fine reversal fills the original segment induction, a regular
surjective coarse permutation makes the fine composite fill an embedding of the
permuted segment induction. -/
def SegmentQuotientCoarseRangeFor (F : Type) [RCLike F] [MeasurableSpace F]
    (S : ParameterSystem F) : Prop :=
  ∀ (c : Fˣ) (m : ℕ) (n k : Fin m → ℕ) (π : ∀ i, Block F (n i + 1)),
    (∀ i, (π i).IsIrreducibleAdmissible ∧ ∃ t : ℝ, IsDiscreteSeriesBlock S (π i) t) →
    ∀ (x : Fin m → ℝ) (J : Blocks F (segmentBlockShape n k)),
    (∀ i, IsSegmentQuotient (J i) (π i) (k i) (n i).succ_pos rfl (x i)) →
    ∀ (τ : Equiv.Perm (Fin m)) (w' : Equiv.Perm (Fin (∑ i, (k i + 1)))),
    let σ : Equiv.Perm (Fin (∑ i, (k i + 1))) := refinedPermutation (segmentBlockShape n k)
      (fun i => BlockShape.uniform (k i + 1) (n i + 1) (n i).succ_pos) τ
    let μ : (Fin m → ℂ) → Fin m → ℂ := fun t i => t i + ((x i + (k i : ℝ) / 2 : ℝ) : ℂ)
    let S₀ := segmentShape n k
    let SJ := segmentBlockShape n k
    let w := segmentReversal k
    let S₁ := permutedShape S₀ w'⁻¹
    let π' := permutedBlocks (B := S₀) w'⁻¹ (segmentBlocks k π)
    let lam' : (Fin m → ℂ) → Fin S₁.length → ℂ :=
      fun t => permutedParameter (B := S₀) w'⁻¹ (segmentParameter k (μ t))
    let S₂ := permutedShape S₁ w'
    let ρ := permutedBlocks (B := S₁) w' π'
    let lam : (Fin m → ℂ) → Fin S₂.length → ℂ :=
      fun t => permutedParameter (B := S₁) w' (lam' t)
    let S₃ := permutedShape S₂ w
    let wρ := permutedBlocks (B := S₂) w ρ
    let wlam : (Fin m → ℂ) → Fin S₃.length → ℂ := fun t => permutedParameter (B := S₂) w (lam t)
    ∀ P₁, IsRestrictedPresentation (IsNormalizedPresentation S c (B := S₁) w' π') lam' P₁ →
    ∀ P₂, IsRestrictedPresentation (IsNormalizedPresentation S c (B := S₂) w ρ) lam P₂ →
    ∀ P₃, IsRestrictedPresentation (IsNormalizedPresentation S c (B := S₁) (w * w') π') lam' P₃ →
    ∀ G, IsRestrictedPresentation (IsNormalizedPresentation S c (B := S₃) σ wρ) wlam G →
    ∀ P₅, IsRestrictedPresentation
      (IsNormalizedPresentation S c (B := S₁) (σ * (w * w')) π') lam' P₅ →
    ∀ P, IsNormalizedPresentation S c (B := SJ) τ J P →
    ∀ s, P₂.IsRegularAt s → P₃.IsRegularAt s → P₅.IsRegularAt s → P.IsRegularAt s →
    LinearMap.range (P₂.value s).1 ≤ LinearMap.range (P₃.value s).1 →
    Function.Surjective (P.value s).1 →
    ∃ E : InducedMap (permutedBlocks (B := SJ) τ J) (permutedParameter (B := SJ) τ s)
        (permutedBlocks (B := S₃) σ wρ) (permutedParameter (B := S₃) σ (wlam s)),
      Function.Injective E.1 ∧ LinearMap.range (P₅.value s).1 = LinearMap.range E.1

set_option maxHeartbeats 5000000 in
private theorem coarseRangeFor_of_composition
    (hcomp : SegmentQuotientCoarseCompositionFor F S) (hcoc : RestrictedCocycleFor F S) :
    SegmentQuotientCoarseRangeFor F S := by
  intro c m n k π hπ x J hJ τ w' σ μ S₀ SJ w S₁ π' lam' S₂ ρ lam S₃ wρ wlam
    P₁ h₁ P₂ h₂ P₃ h₃ G hG P₅ h₅ P hP s h₂s h₃s h₅s hPs hr hs
  obtain ⟨E₁, E₂, e₁, _, he₁, _, hi₁, hi₂, hE₁, hQexists⟩ :=
    hcomp c m n k π hπ x J hJ τ w'
  obtain ⟨Q, u, hQden, hu, hQnum, hQ⟩ := hQexists P hP G hG
  have hQs : Q.IsRegularAt s := by
    change Q.den s ≠ 0
    rw [hQden]
    exact hPs
  have hπ'a : ∀ i, (π' i).IsIrreducibleAdmissible :=
    fun i => (hπ ((segmentPosition k).symm (w' i)).1).1
  have hwa : ∀ i, IsAdmissibleGKModule (wρ i).gkRep :=
    fun i => (hπ'a (w'⁻¹ (w⁻¹ i))).2
  have hfinal : Differentiable ℂ (fun t => permutedParameter (B := S₃) σ (wlam t)) := by
    refine differentiable_pi.2 fun j => ?_
    simp only [wlam, lam, lam', permutedParameter, segmentParameter, μ]
    fun_prop
  have hsrc : LinearMap.range (E₁ s).1 ≤ LinearMap.range (P₃.value s).1 :=
    (hE₁ s _ ⟨P₂, h₂, h₂s, rfl⟩) ▸ hr
  have hRange := range_eq_of_cleared_swap P₁ P₂ P₃ G P₅ Q E₁ e₁ he₁ hi₁ hwa
    (fun t ht => (hE₁ t _ ⟨P₂, h₂, ht, rfl⟩).symm)
    (hcoc c _ S₁ π' hπ'a w' w (Fin m) lam' P₁ P₂ P₃ h₁ h₂ h₃)
    (hcoc c _ S₁ π' hπ'a (w * w') σ (Fin m) lam' P₃ G P₅ h₃ hG h₅)
    hQ hfinal.continuous h₃s h₅s hQs hsrc
  refine ⟨E₂ s, hi₂ s, hRange.trans ?_⟩
  have hnum : (Q.num s).1 = u s • (E₂ s).1.comp (P.num s).1 :=
    LinearMap.ext (hQnum s)
  rw [range_value_eq Q hQs, hnum, LinearMap.range_smul _ _ (hu s), LinearMap.range_comp,
    ← range_value_eq P hPs, LinearMap.range_eq_top.mpr hs, Submodule.map_top]

/-- Transfer through the normalized coarse permutation over both archimedean fields. -/
def SegmentQuotientCoarseRangeStatement : Prop :=
  SegmentQuotientCoarseRangeFor ℝ realParameterSystem ∧
    SegmentQuotientCoarseRangeFor ℂ complexParameterSystem

theorem segmentQuotientCoarseRange : SegmentQuotientCoarseRangeStatement :=
  ⟨coarseRangeFor_of_composition segmentQuotientCoarseComposition.1 restrictedCocycle.1,
    coarseRangeFor_of_composition segmentQuotientCoarseComposition.2 restrictedCocycle.2⟩

end Langlands.NormalizedIntertwining.Archimedean
