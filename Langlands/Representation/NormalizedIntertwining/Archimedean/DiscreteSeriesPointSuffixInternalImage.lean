import Langlands.Representation.NormalizedIntertwining.Archimedean.DiscreteSeriesPointQuotientImage
import Langlands.Representation.NormalizedIntertwining.Archimedean.DiscreteSeriesPointImage
import Langlands.Representation.NormalizedIntertwining.Archimedean.RealDiscreteInversionHolomorphy

/-! # The image of the internal head crossing by the normalized cocycle -/

noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

attribute [local instance 100] LieRing.ofAssociativeRing

variable {F : Type} [RCLike F] [MeasurableSpace F] {S : ParameterSystem F}
  {a : Fˣ} {N : ℕ} {B : BlockShape N} {π : Blocks F B}
  {s : Fin B.length → ℂ}

private theorem normalizedValue_surjective_of_equalInversionsAt
    (hC : DiscreteSeriesNormalizedCocycleFor F S)
    (hH : DiscreteSeriesInversionHolomorphyFor F S (Set.Ioi (-1)))
    (hπ : ∀ i, (π i).IsIrreducibleAdmissible ∧ ∃ x : ℝ, IsDiscreteSeriesBlock S (π i) x)
    {σ : Equiv.Perm (Fin B.length)} (hs : s ∈ equalInversionCone σ)
    {A : InducedMap π s (permutedBlocks σ π) (permutedParameter σ s)}
    (hA : IsNormalizedValue S a σ π s A) : Function.Surjective A.1 := by
  let π' := permutedBlocks σ π
  let s' := permutedParameter (B := B) σ s
  have hπ' i := hπ (σ⁻¹ i)
  have hs' : s' ∈ equalInversionCone σ⁻¹ := mem_equalInversionCone_inv hs
  have hreg := hH a N (permutedShape B σ) π' hπ' σ⁻¹ s' (fun ij hij => by
    rw [Set.mem_Ioi, hs' ij hij]
    norm_num)
  obtain ⟨P, hP, hPs⟩ := hreg
  have hPval : IsNormalizedValue S a (B := permutedShape B σ) σ⁻¹ π' s' (P.value s') :=
    ⟨P, hP, hPs, rfl⟩
  have hreorder (ω : Equiv.Perm (Fin B.length)) (hω : ω = 1) :
      ∃ D, IsNormalizedValue S a (B := permutedShape B ω) σ (permutedBlocks ω π)
        (permutedParameter ω s) D ∧ (Function.Surjective D.1 → Function.Surjective A.1) := by
    subst ω
    exact ⟨A, hA, id⟩
  obtain ⟨D, hD, hsurj⟩ := hreorder (σ⁻¹ * σ) (inv_mul_cancel σ)
  have hidentity (ω : Equiv.Perm (Fin B.length)) (hω : ω = 1) :
      ∃ E, IsNormalizedValue S a (B := permutedShape B σ) ω π' s' E ∧
        Function.Surjective E.1 := by
    subst ω
    choose x d hd _ _ using fun i => (hπ' i).2
    have hds : IsBlockParameters S π' (fun i => [d i]) := hd
    let Q := identityPresentation π'
    have hQ : IsNormalizedValue S a (B := permutedShape B σ) 1 π' s' (Q.value s') :=
      ⟨Q, identityPresentation_isNormalized S a π' hds, one_ne_zero, rfl⟩
    refine ⟨Q.value s', hQ, ?_⟩
    rw [normalizedValue_one S a hQ]
    exact fun f => ⟨f, rfl⟩
  obtain ⟨E, hE, hEonto⟩ := hidentity (σ * σ⁻¹) (mul_inv_cancel σ)
  have hcomp := normalizedValue_compAt
    (hC a N (permutedShape B σ) π' hπ' σ⁻¹ σ) s' hPval hD hE
  rw [hcomp] at hEonto
  apply hsurj
  intro y
  obtain ⟨f, hf⟩ := hEonto y
  exact ⟨(P.value s').1 f, hf⟩

private theorem exists_normalizedValue_of_perm_eq {σ τ : Equiv.Perm (Fin B.length)}
    (h : σ = τ) {A : InducedMap π s (permutedBlocks σ π) (permutedParameter σ s)}
    (hA : IsNormalizedValue S a σ π s A) :
    ∃ D, IsNormalizedValue S a τ π s D ∧
      ∀ f, (D.1 f : GeneralLinear N F → ℂ) = A.1 f := by
  subst τ
  exact ⟨A, hA, fun _ => rfl⟩

/-- In the suffix insertion, the product of the prefix exchange and the head crossing
carries the image of the old reversal onto the image of the enlarged reversal.
The two computations start at the arrangement in which the old suffix is decreasing. -/
def DiscreteSeriesSuffixInternalImageFor (F : Type) [RCLike F] [MeasurableSpace F]
    (S : ParameterSystem F) : Prop :=
  ∀ (a : Fˣ) (N : ℕ) (B : BlockShape N) (π : Blocks F B),
    (∀ i, (π i).IsIrreducibleAdmissible ∧ ∃ x : ℝ, IsDiscreteSeriesBlock S (π i) x) →
    ∀ (R U W : Equiv.Perm (Fin B.length)) (s : Fin B.length → ℂ),
    U * R = R * U → s ∈ equalInversionCone U →
    let H := W * R⁻¹ * U
    ∀ (A : InducedMap π s (permutedBlocks R π) (permutedParameter R s))
      (D : InducedMap (permutedBlocks R π) (permutedParameter R s)
        (permutedBlocks (B := permutedShape B R) H (permutedBlocks R π))
        (permutedParameter (B := permutedShape B R) H (permutedParameter R s)))
      (E : InducedMap (permutedBlocks U π) (permutedParameter U s)
        (permutedBlocks (B := permutedShape B U) W (permutedBlocks U π))
        (permutedParameter (B := permutedShape B U) W (permutedParameter U s))),
      IsNormalizedValue S a R π s A →
      IsNormalizedValue S a (B := permutedShape B R) H (permutedBlocks R π)
        (permutedParameter R s) D →
      IsNormalizedValue S a (B := permutedShape B U) W (permutedBlocks U π)
        (permutedParameter U s) E →
      IsNormalizedHolomorphicAt S a (W * U) π s →
      Set.range (fun f => (D.1 (A.1 f) : GeneralLinear N F → ℂ)) = inducedFunctionRange E

set_option maxHeartbeats 1500000 in
private theorem discreteSeriesSuffixInternalImageFor_of_cocycle
    (hC : DiscreteSeriesNormalizedCocycleFor F S)
    (hH : DiscreteSeriesInversionHolomorphyFor F S (Set.Ioi (-1))) :
    DiscreteSeriesSuffixInternalImageFor F S := by
  intro a N B π hπ R U W s hcomm hs H A D E hA hD hE hreg
  have hperm : W * U = H * R := by
    dsimp only [H]
    rw [mul_assoc, hcomm, mul_assoc W, ← mul_assoc R⁻¹, inv_mul_cancel, one_mul]
  obtain ⟨T, hT, hTs⟩ := hreg
  have hTval : IsNormalizedValue S a (W * U) π s (T.value s) := ⟨T, hT, hTs, rfl⟩
  obtain ⟨T', hT', hpoint⟩ := exists_normalizedValue_of_perm_eq hperm hTval
  have hc := normalizedValue_compAt (hC a N B π hπ R H) s hA hD hT'
  obtain ⟨P, hP, hPs⟩ := hH a N B π hπ U s (fun ij hij => by
    rw [Set.mem_Ioi, hs ij hij]
    norm_num)
  have hPval : IsNormalizedValue S a U π s (P.value s) := ⟨P, hP, hPs, rfl⟩
  have ho := normalizedValue_surjective_of_equalInversionsAt hC hH hπ hs hPval
  have hc' := normalizedValue_compAt (hC a N B π hπ U W) s hPval hE hTval
  have hpt (f : inducedKFinite π s) :
      (D.1 (A.1 f) : GeneralLinear N F → ℂ) = E.1 ((P.value s).1 f) := by
    calc
      _ = (T'.1 f : GeneralLinear N F → ℂ) :=
        (congrArg Subtype.val (LinearMap.congr_fun hc f)).symm
      _ = ((T.value s).1 f : GeneralLinear N F → ℂ) := hpoint f
      _ = _ := congrArg Subtype.val (LinearMap.congr_fun hc' f)
  apply Set.ext
  intro g
  constructor
  · rintro ⟨f, rfl⟩
    exact ⟨(P.value s).1 f, (hpt f).symm⟩
  · rintro ⟨y, rfl⟩
    obtain ⟨f, rfl⟩ := ho y
    exact ⟨f, hpt f⟩

/-- The internal suffix image comparison holds over both archimedean fields. -/
def DiscreteSeriesSuffixInternalImageStatement : Prop :=
  DiscreteSeriesSuffixInternalImageFor ℝ realParameterSystem ∧
    DiscreteSeriesSuffixInternalImageFor ℂ complexParameterSystem

theorem discreteSeriesSuffixInternalImage : DiscreteSeriesSuffixInternalImageStatement :=
  ⟨discreteSeriesSuffixInternalImageFor_of_cocycle realDiscreteSeriesNormalizedCocycle
      realDiscreteInversionHolomorphy,
    discreteSeriesSuffixInternalImageFor_of_cocycle ComplexAdjacent.discreteSeriesNormalizedCocycle_complex
      discreteSeriesInversionHalfPlane.1⟩

end Langlands.NormalizedIntertwining.Archimedean
