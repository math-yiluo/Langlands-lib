import Langlands.Representation.NormalizedIntertwining.Archimedean.DiscreteSeriesPointInternalNormalizedRange
import Langlands.Representation.NormalizedIntertwining.Archimedean.DiscreteSeriesPointRefinedQuotientImage
import Langlands.Representation.NormalizedIntertwining.Archimedean.RefinedInducingCharacter

/-! # Kernels of regular normalized internal permutations -/

noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean Langlands.Geometric LeviTensor MeasureTheory
open private tensorOp_comp_on_leviSpan from
  Langlands.Representation.NormalizedIntertwining.Archimedean.DiscreteSeriesPointRefinedQuotientImage

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

attribute [local instance 100] LieRing.ofAssociativeRing

private theorem exists_linear_factor_of_ker_le {U V W : Type*}
    [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (A : U →ₗ[ℂ] V) (D : U →ₗ[ℂ] W) (h : LinearMap.ker A ≤ LinearMap.ker D) :
    ∃ L : V →ₗ[ℂ] W, L.comp A = D := by
  let H := ((LinearMap.ker A).liftQ D h).comp A.quotKerEquivRange.symm.toLinearMap
  obtain ⟨L, hL⟩ := LinearMap.exists_extend H
  refine ⟨L, LinearMap.ext fun x => ?_⟩
  calc
    L (A x) = H ⟨A x, LinearMap.mem_range_self A x⟩ :=
      LinearMap.congr_fun hL ⟨A x, LinearMap.mem_range_self A x⟩
    _ = D x := by
      change (LinearMap.ker A).liftQ D h
        (A.quotKerEquivRange.symm ⟨A x, LinearMap.mem_range_self A x⟩) = D x
      rw [A.quotKerEquivRange_symm_apply_image]
      rfl

/-- A range equality under precomposition passes to a map with a larger kernel. -/
theorem range_comp_eq_range_of_ker_le {T U V W : Type*}
    [AddCommGroup T] [Module ℂ T] [AddCommGroup U] [Module ℂ U]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (P : T →ₗ[ℂ] U) (A : U →ₗ[ℂ] V) (D : U →ₗ[ℂ] W)
    (hker : LinearMap.ker A ≤ LinearMap.ker D)
    (hP : LinearMap.range (A.comp P) = LinearMap.range A) :
    LinearMap.range (D.comp P) = LinearMap.range D := by
  obtain ⟨L, hL⟩ := exists_linear_factor_of_ker_le A D hker
  rw [← hL, LinearMap.comp_assoc, LinearMap.range_comp (A.comp P) L, hP,
    ← LinearMap.range_comp]

variable {F : Type} [RCLike F] [MeasurableSpace F]
variable {N : ℕ} {B : BlockShape N} {R : BlockRefinement B}

private abbrev InternalNormalizedMap
    (σ : ∀ i, Equiv.Perm (Fin (R i).length)) (δ : ∀ i, Blocks F (R i))
    (s : Fin B.length → ℂ) (v : ∀ i, Fin (R i).length → ℂ) :=
  InducedMap (flattenedBlocks δ) (complexRefinedParameter B R v s)
    (permutedBlocks (internalRefinementPermutation B R σ) (flattenedBlocks δ))
    (permutedParameter (internalRefinementPermutation B R σ) (complexRefinedParameter B R v s))

/-- Regular normalized values for two internal permutations have the same kernel
if their inner values have the same kernel in each coarse block. -/
def DiscreteSeriesInternalNormalizedKernelFor (F : Type) [RCLike F] [MeasurableSpace F]
    (S : ParameterSystem F) : Prop :=
  ∀ (a : Fˣ) (N : ℕ) (B : BlockShape N) (R : BlockRefinement B)
    (δ : ∀ i, Blocks F (R i)),
    (∀ i j, ((δ i) j).IsIrreducibleAdmissible ∧ ∃ x : ℝ, IsDiscreteSeriesBlock S ((δ i) j) x) →
    ∀ (s : Fin B.length → ℂ) (v : ∀ i, Fin (R i).length → ℂ)
      (σ τ : ∀ i, Equiv.Perm (Fin (R i).length))
      (A : InternalNormalizedMap σ δ s v) (D : InternalNormalizedMap τ δ s v)
      (Q : ∀ i, InternalRefinementMap σ δ v i) (T : ∀ i, InternalRefinementMap τ δ v i),
      IsNormalizedValue S a (internalRefinementPermutation B R σ) (flattenedBlocks δ)
        (complexRefinedParameter B R v s) A →
      IsNormalizedValue S a (internalRefinementPermutation B R τ) (flattenedBlocks δ)
        (complexRefinedParameter B R v s) D →
      (∀ i, IsNormalizedValue S a (σ i) (δ i) (v i) (Q i)) →
      (∀ i, IsNormalizedValue S a (τ i) (δ i) (v i) (T i)) →
      (∀ i, LinearMap.ker (Q i).val = LinearMap.ker (T i).val) →
      LinearMap.ker A.val = LinearMap.ker D.val

set_option maxHeartbeats 3200000 in
private theorem internalNormalizedValue_slice (S : ParameterSystem F) (a : Fˣ)
    [SigmaFinite (S.selfDualMeasure a).measure]
    (κ : ∀ i : Fin B.length, CompactFactor F (B.size i))
    {δ : ∀ i, Blocks F (R i)}
    (hδ : ∀ i j, ((δ i) j).IsIrreducibleAdmissible ∧ ∃ x : ℝ, IsDiscreteSeriesBlock S ((δ i) j) x)
    (hParameter : ∀ {d : ℕ} (b : Block F d), b.IsIrreducibleAdmissible →
      (∃ x : ℝ, IsDiscreteSeriesBlock S b x) →
      ∀ p q, S.IsParameter b p → S.IsParameter b q → p = q)
    {s : Fin B.length → ℂ} {v : ∀ i, Fin (R i).length → ℂ}
    {σ : ∀ i, Equiv.Perm (Fin (R i).length)}
    {A : InternalNormalizedMap σ δ s v} {Q : ∀ i, InternalRefinementMap σ δ v i}
    (hA : IsNormalizedValue S a (internalRefinementPermutation B R σ) (flattenedBlocks δ)
      (complexRefinedParameter B R v s) A)
    (hQ : ∀ i, IsNormalizedValue S a (σ i) (δ i) (v i) (Q i))
    (f : inducedKFinite (flattenedBlocks δ) (complexRefinedParameter B R v s))
    (k : unitaryCompact F N) :
    slice B s (A.val f).val k.val =
      tensorOp (extendInternalRefinementMap σ δ v Q) (slice B s f.val k.val) := by
  let e := B.flattenBlockEquiv R
  let w := internalRefinementPermutation B R σ
  let t : InternalRefinementParameters R := fun p => v p.1 p.2
  obtain ⟨P, ⟨d, P₀, hd, hP₀, hP⟩, hPreg, rfl⟩ := hA
  choose Pᵢ hPi hPireg hQi using hQ
  choose dᵢ P₀ᵢ hdi hP₀i hNorm using hPi
  have hdEq (j : Fin (B.flatten R).length) : d j = dᵢ (e.symm j).1 (e.symm j).2 := by
    let p := e.symm j
    exact hParameter (δ p.1 p.2) (hδ p.1 p.2).1 (hδ p.1 p.2).2
      (d j) (dᵢ p.1 p.2) (hd j) (hdi p.1 p.2)
  have hP' : ∀ z, (normalizingNumerator S w (fun j => dᵢ (e.symm j).1 (e.symm j).2) z *
      P₀.den z) • P.num z =
      (P.den z * normalizingDenominator S w (fun j => dᵢ (e.symm j).1 (e.symm j).2) a z) •
        P₀.num z := fun z => by simpa only [← funext hdEq] using hP z
  rw [show Q = fun i => (Pᵢ i).value (v i) from funext hQi]
  exact internalRefinementNormalizedSlice F S a N B R σ δ dᵢ P P₀ Pᵢ P₀ᵢ
    hP₀ hP₀i hP' hNorm (exists_normalizingNumerator_ne_zero_of_entire S w _) s t
    hPreg hPireg f k (complexGroupedCompactSlices δ s v κ (fun i j => (hδ i j).1.2) f k)

omit [MeasurableSpace F] in
set_option maxHeartbeats 3200000 in
private theorem ker_le_of_internalSlices (κ : ∀ n, CompactFactor F n)
    {δ : ∀ i, Blocks F (R i)} (hδ : ∀ i j, IsAdmissibleGKModule ((δ i) j).gkRep)
    {s : Fin B.length → ℂ} {v : ∀ i, Fin (R i).length → ℂ}
    {σ τ : ∀ i, Equiv.Perm (Fin (R i).length)}
    (A : InternalNormalizedMap σ δ s v) (D : InternalNormalizedMap τ δ s v)
    (Q : ∀ i, InternalRefinementMap σ δ v i) (T : ∀ i, InternalRefinementMap τ δ v i)
    (hA : ∀ f (k : unitaryCompact F N), slice B s (A.val f).val k.val =
      tensorOp (extendInternalRefinementMap σ δ v Q) (slice B s f.val k.val))
    (hD : ∀ f (k : unitaryCompact F N), slice B s (D.val f).val k.val =
      tensorOp (extendInternalRefinementMap τ δ v T) (slice B s f.val k.val))
    (hker : ∀ i, LinearMap.ker (Q i).val ≤ LinearMap.ker (T i).val) :
    LinearMap.ker A.val ≤ LinearMap.ker D.val := by
  choose L hL using fun i => exists_linear_factor_of_ker_le (Q i).val (T i).val (hker i)
  let U (i : Fin B.length) := inducedKFinite (permutedBlocks (σ i) (δ i)) (permutedParameter (σ i) (v i))
  let V (i : Fin B.length) := inducedKFinite (permutedBlocks (τ i) (δ i)) (permutedParameter (τ i) (v i))
  let M (i : Fin B.length) := extendLinear (U i) ((V i).subtype.comp (L i))
  have hLocal (i : Fin B.length) (p : GeneralLinear (B.size i) F → ℂ)
      (hp : p ∈ inducedKFinite (δ i) (v i)) :
      ((M i).comp (extendInternalRefinementMap σ δ v Q i)) p =
        extendInternalRefinementMap τ δ v T i p := by
    simp only [LinearMap.comp_apply, extendInternalRefinementMap, extendLinear_apply_of_mem _ _ hp]
    change extendLinear (U i) _ ((Q i).val ⟨p, hp⟩).val = ((T i).val ⟨p, hp⟩).val
    rw [extendLinear_apply]
    exact congrArg Subtype.val (LinearMap.congr_fun (hL i) ⟨p, hp⟩)
  intro f hf
  have hAf := LinearMap.mem_ker.mp hf
  have hs (k : unitaryCompact F N) : slice B s (D.val f).val k.val = 0 := by
    have hspan := complexGroupedCompactSlices δ s v (fun i => κ (B.size i)) hδ f k
    rw [hD, ← tensorOp_eq_of_eqOn hLocal hspan, tensorOp_comp_on_leviSpan _ _ hspan, ← hA, hAf]
    change tensorOp M (sliceLinear (B := B) s k.val 0) = 0
    rw [map_zero, map_zero]
  have hshape : permutedShape (B := B.flatten R) (internalRefinementPermutation B R τ) =
      B.flatten (fun i => permutedShape (B := R i) (τ i)) := by
    change (B.flatten R).permute (internalRefinementPermutation B R τ)⁻¹ = _
    rw [internalRefinementPermutation_inv]
    exact permute_flatten_internalRefinementPermutation B R (fun i => (τ i)⁻¹)
  have hU (u : GeneralLinear N F) (hu : u ∈ B.unipotentSubgroup F) (g : GeneralLinear N F) :
      (D.val f).val (u * g) = (D.val f).val g := by
    apply ((D.val f).2.1.2 []).1
    rw [hshape]
    exact unipotentSubgroup_le_flatten B _ hu
  apply LinearMap.mem_ker.mpr
  apply Subtype.ext
  funext g
  have hk := hs ⟨(κ N).part g, (κ N).part_mem g⟩
  change slice B s (D.val f).val ((κ N).part g) = 0 at hk
  rw [← apply_eq_slice_part s (κ N) hU g, hk]
  simp

set_option maxHeartbeats 3200000 in
private theorem discreteSeriesInternalNormalizedKernelFor_of_parameter (S : ParameterSystem F)
    (κ : ∀ n, CompactFactor F n) (hμ : ∀ a, SigmaFinite (S.selfDualMeasure a).measure)
    (hParameter : ∀ {d : ℕ} (b : Block F d), b.IsIrreducibleAdmissible →
      (∃ x : ℝ, IsDiscreteSeriesBlock S b x) →
      ∀ p q, S.IsParameter b p → S.IsParameter b q → p = q) :
    DiscreteSeriesInternalNormalizedKernelFor F S := by
  intro a N B R δ hδ s v σ τ A D Q T hA hD hQ hT hker
  let _ : SigmaFinite (S.selfDualMeasure a).measure := hμ a
  have hAction := internalNormalizedValue_slice S a (fun i => κ (B.size i)) hδ hParameter hA hQ
  have hAction' := internalNormalizedValue_slice S a (fun i => κ (B.size i)) hδ hParameter hD hT
  refine le_antisymm ?_ ?_
  · exact ker_le_of_internalSlices κ (fun i j => (hδ i j).1.2) A D Q T hAction hAction'
      (fun i => (hker i).le)
  · exact ker_le_of_internalSlices κ (fun i j => (hδ i j).1.2) D A T Q hAction' hAction
      (fun i => (hker i).ge)

/-- The internal normalized kernel comparison over both archimedean fields. -/
def DiscreteSeriesInternalNormalizedKernelStatement : Prop :=
  DiscreteSeriesInternalNormalizedKernelFor ℝ realParameterSystem ∧
  DiscreteSeriesInternalNormalizedKernelFor ℂ complexParameterSystem

theorem discreteSeriesInternalNormalizedKernel : DiscreteSeriesInternalNormalizedKernelStatement := by
  constructor
  · refine discreteSeriesInternalNormalizedKernelFor_of_parameter realParameterSystem
      realCompactFactor (fun _ => inferInstance) ?_
    intro d b hB h p q hp hq
    obtain ⟨_, δ, hδ, hUnitary, _⟩ := h
    have hList (l : List realParameterSystem.Param) (hl : realParameterSystem.IsParameter b l) :
        l = [δ] := by
      apply List.perm_singleton.mp
      refine (realLanglandsParameter_perm_of_tempered hB hδ hl (fun x hx => ?_)).symm
      obtain rfl := List.mem_singleton.mp hx
      exact hUnitary.1
    exact (hList p hp).trans (hList q hq).symm
  · refine discreteSeriesInternalNormalizedKernelFor_of_parameter complexParameterSystem
      complexCompactFactor (fun _ => inferInstance) ?_
    intro d b hb h p q hp hq
    obtain ⟨_, δ, hδ, _, _⟩ := h
    exact (List.perm_singleton.mp (complexLanglandsParameter_perm hb hp hδ)).trans
      (List.perm_singleton.mp (complexLanglandsParameter_perm hb hq hδ)).symm

end Langlands.NormalizedIntertwining.Archimedean
