import Langlands.Representation.NormalizedIntertwining.Archimedean.ReverseInducedKernel

/-!
# Proof of the reduction of MW §I.2 (1) for `GL_N(ℝ)` and `GL_N(ℂ)`

Proof of `LanglandsQuotientImageReduction`. See the paired Markdown.
-/

noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean

attribute [local instance 100] LieRing.ofAssociativeRing

variable {F : Type} [RCLike F] [MeasurableSpace F]

/-- A discrete series block is tempered when every discrete parameter block has exponent of
real part `0`. -/
theorem isTemperedBlock_of_isDiscreteSeriesBlock {S : ParameterSystem F}
    (hS : ∀ x, S.IsDiscrete x → S.exponentRe x = 0) {n : ℕ} {b : Block F n} {t : ℝ}
    (hb : IsDiscreteSeriesBlock S b t) : IsTemperedBlock S b := by
  obtain ⟨x, hx, hd, -⟩ := hb
  exact ⟨[x], hx, fun y hy => by
    rw [List.mem_singleton] at hy
    rw [hy]
    exact hS x hd⟩

omit [MeasurableSpace F] in
/-- The kernel of a `(𝔤, K)`-map between block inductions is a `(𝔤, K)`-submodule. -/
theorem isGKSubmodule_ker {N : ℕ} {B B' : BlockShape N} {π : Blocks F B} {s : Fin B.length → ℂ}
    {π' : Blocks F B'} {s' : Fin B'.length → ℂ} (A : InducedMap π s π' s') :
    IsGKSubmodule (inducedRep π s) (inducedLie π s) (LinearMap.ker A.1) := by
  obtain ⟨hK, hL⟩ := HarishChandraPair.mem_coefficientIntertwiners.mp A.2
  refine ⟨fun k w hw => ?_, fun X w hw => ?_⟩
  · rw [LinearMap.mem_ker] at hw ⊢
    rw [hK, hw, map_zero]
  · rw [LinearMap.mem_ker] at hw ⊢
    rw [hL, hw, map_zero]

/-- The inversions of the order-reversing permutation are the pairs `i < j`, on which an
antitone family of real parts has nonnegative differences. -/
theorem revPerm_inversion_nonneg {m : ℕ} {s : Fin m → ℂ} (hs : Antitone fun i => (s i).re) :
    ∀ ij ∈ permutationInversions m Fin.revPerm, 0 ≤ (s ij.1 - s ij.2).re := by
  intro ij hij
  simp only [permutationInversions, Finset.mem_filter, Finset.mem_univ, true_and] at hij
  have h := hs hij.1.le
  rw [Complex.sub_re]
  linarith

/-- The reduction for one archimedean field. -/
theorem langlandsQuotientImageFor_of {S : ParameterSystem F}
    (hS : ∀ x, S.IsDiscrete x → S.exponentRe x = 0)
    (hT : TemperedHolomorphyFor F S) (hK : ReverseInducedKernelFor F S) :
    LanglandsQuotientImageFor F S := by
  intro a N B δ hδ s hs
  have htemp : ∀ i, (δ i).IsIrreducibleAdmissible ∧ IsTemperedBlock S (δ i) := fun i =>
    ⟨(hδ i).1, isTemperedBlock_of_isDiscreteSeriesBlock hS (hδ i).2.choose_spec⟩
  obtain ⟨hhol, hne⟩ := hT a N B δ htemp Fin.revPerm s (revPerm_inversion_nonneg hs)
  refine ⟨hhol, fun A hA => ⟨isGKSubmodule_ker A, fun htop => hne A hA ?_,
    fun W hW hWne => hK N B δ hδ s hs A W hW hWne⟩⟩
  exact Subtype.ext (LinearMap.ker_eq_top.mp htop)

/-- **MW §I.2 (1) from MW §I.1 (2) and the kernel property.** -/
theorem langlandsQuotientImageReduction : LanglandsQuotientImageReduction := by
  intro hT hK
  refine ⟨langlandsQuotientImageFor_of (fun x hx => hx.1) hT.1 hK.1,
    langlandsQuotientImageFor_of (fun x hx => hx) hT.2 hK.2⟩

end Langlands.NormalizedIntertwining.Archimedean
