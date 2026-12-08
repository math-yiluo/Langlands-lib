import Langlands.Representation.NormalizedIntertwining.Archimedean.ComplexAdjacentInverse
import Langlands.Representation.NormalizedIntertwining.Archimedean.TemperedEqualInversions
import Langlands.Representation.NormalizedIntertwining.Archimedean.TemperedLengthAdditiveHolomorphy
import Langlands.Representation.NormalizedIntertwining.Archimedean.TemperedSingletonStrict
import Langlands.Representation.NormalizedIntertwining.Archimedean.ReverseInducedKernelProof
import Langlands.Representation.NormalizedIntertwining.Archimedean.LanglandsQuotientImageReductionProof

/-! # The Langlands quotient image for complex discrete series -/

noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean Langlands.LocalFactor.Archimedean

attribute [local instance 100] LieRing.ofAssociativeRing

variable {F : Type} [RCLike F] [MeasurableSpace F] {S : ParameterSystem F}

set_option backward.isDefEq.respectTransparency false in
/-- The cocycle for fixed blocks and permutations gives composition on regular values. -/
theorem normalizedValue_compAt {N : ℕ} {B : BlockShape N} {π : Blocks F B} {a : Fˣ}
    {σ τ : Equiv.Perm (Fin B.length)} (hcoc : NormalizedCocycleAt S a σ τ π)
    (s : Fin B.length → ℂ)
    {A : InducedMap π s (permutedBlocks σ π) (permutedParameter σ s)}
    {D : InducedMap (permutedBlocks σ π) (permutedParameter σ s)
      (permutedBlocks (B := permutedShape B σ) τ (permutedBlocks σ π))
      (permutedParameter (B := permutedShape B σ) τ (permutedParameter σ s))}
    {E : InducedMap π s (permutedBlocks (τ * σ) π) (permutedParameter (τ * σ) s)}
    (hA : IsNormalizedValue S a σ π s A)
    (hD : IsNormalizedValue S a (B := permutedShape B σ) τ (permutedBlocks σ π)
      (permutedParameter σ s) D)
    (hE : IsNormalizedValue S a (τ * σ) π s E) :
    E.val = D.val.comp A.val := by
  symm
  obtain ⟨P, hP, hPs, rfl⟩ := hA
  obtain ⟨Q, hQ, hQs, rfl⟩ := hD
  obtain ⟨R, hR, hRs, rfl⟩ := hE
  change ((Q.den (permutedParameter σ s))⁻¹ • (Q.num (permutedParameter σ s)).val).comp
    ((P.den s)⁻¹ • (P.num s).val) = (R.den s)⁻¹ • (R.num s).val
  rw [LinearMap.smul_comp, LinearMap.comp_smul, smul_smul]
  exact smul_eq_of_cocycle hRs hPs hQs (hcoc P Q R hP hQ hR s)

/-- Regularity for each reordering and the cocycle give injectivity when every inverted
difference has real part zero. -/
theorem normalizedValue_injective_of_equalInversionsAt
    {N : ℕ} {B : BlockShape N} {a : Fˣ} {π : Blocks F B}
    (σ : Equiv.Perm (Fin B.length)) (hcoc : NormalizedCocycleAt S a σ σ⁻¹ π)
    (hparams : ∃ ds, IsBlockParameters S π ds) (hhol : NormalizedHolomorphicOnReorderings S a π)
    (s : Fin B.length → ℂ)
    (hs : s ∈ equalInversionCone σ)
    (A) (hA : IsNormalizedValue S a σ π s A) : Function.Injective A.1 := by
  have hs' : ∀ ij ∈ permutationInversions (permutedShape B σ).length σ⁻¹,
      0 ≤ (permutedParameter σ s ij.1 - permutedParameter σ s ij.2).re :=
    fun ij hij => (mem_equalInversionCone_inv (σ := σ) (s := s) hs ij hij).ge
  obtain ⟨Q, hQ, hQs⟩ := hhol σ σ⁻¹ (permutedParameter (B := B) σ s) hs'
  have hD : IsNormalizedValue S a (B := permutedShape B σ) σ⁻¹ (permutedBlocks σ π)
      (permutedParameter σ s) (Q.value (permutedParameter σ s)) :=
    ⟨Q, hQ, hQs, rfl⟩
  have hidentity (ω : Equiv.Perm (Fin B.length)) (hω : ω = 1) :
      ∃ E, IsNormalizedValue S a ω π s E ∧ Function.Injective E.1 := by
    subst ω
    obtain ⟨ds, hds⟩ := hparams
    obtain ⟨P, hP, hPs⟩ := normalizedHolomorphicAt_one S a π s hds
    have hPval : IsNormalizedValue S a 1 π s (P.value s) := ⟨P, hP, hPs, rfl⟩
    refine ⟨P.value s, hPval, ?_⟩
    rw [normalizedValue_one S a hPval]
    exact fun _ _ h => h
  obtain ⟨E, hE, hEinj⟩ := hidentity (σ⁻¹ * σ) (inv_mul_cancel σ)
  have hcomp := normalizedValue_compAt hcoc s hA hD hE
  intro f g hfg
  apply hEinj
  rw [hcomp]
  exact congrArg (Q.value (permutedParameter σ s)).1 hfg

private theorem inv_sort_inversions_strict {m : ℕ} (r : Fin m → ℝ)
    {i j : Fin m} (h : (i, j) ∈ permutationInversions m (Tuple.sort r)⁻¹) :
    r j < r i := by
  let ρ := Tuple.sort r
  obtain ⟨hij, hji⟩ := (mem_permutationInversions_iff _ _ _).mp h
  change ρ.symm j < ρ.symm i at hji
  have hsort := (Tuple.eq_sort_iff (f := r) (σ := ρ)).mp rfl
  have hle : r j ≤ r i := by
    simpa only [Function.comp_apply, Equiv.apply_symm_apply] using hsort.1 hji.le
  refine lt_of_le_of_ne hle ?_
  intro he
  have htie := hsort.2 (ρ.symm j) (ρ.symm i) hji
    (by simpa only [Equiv.apply_symm_apply] using he)
  exact hij.not_gt (by simpa only [Equiv.apply_symm_apply] using htie)

private theorem rev_sort_inversions_equal {m : ℕ} (r : Fin m → ℝ) (hr : Antitone r)
    {i j : Fin m} (h : (i, j) ∈ permutationInversions m (Fin.revPerm * Tuple.sort r)) :
    r (Tuple.sort r i) = r (Tuple.sort r j) := by
  obtain ⟨hij, hji⟩ := (mem_permutationInversions_iff _ _ _).mp h
  change Fin.rev (Tuple.sort r j) < Fin.rev (Tuple.sort r i) at hji
  rw [Fin.rev_lt_rev] at hji
  exact le_antisymm (Tuple.monotone_sort r hij.le) (hr hji.le)

set_option maxHeartbeats 450000 in
/-- Sorting the real parts factors the longest permutation into one whose inversions are
strict and one whose inversions are equal. A nonzero strict value followed by an
injective equal-inversion value is nonzero. -/
theorem normalizedValue_revPerm_ne_zero_of_strict_and_equalAt
    {N : ℕ} {B : BlockShape N} {a : Fˣ} {π : Blocks F B}
    (hcoc : ∀ (σ τ : Equiv.Perm (Fin B.length)), NormalizedCocycleAt S a σ τ π)
    (hhol : NormalizedHolomorphicOnReorderings S a π)
    (hstrict : ∀ (σ : Equiv.Perm (Fin B.length)) (s : Fin B.length → ℂ),
      (∀ ij ∈ permutationInversions B.length σ, 0 < (s ij.1 - s ij.2).re) →
        ∀ A, IsNormalizedValue S a σ π s A → A ≠ 0)
    (hequal : ∀ (ρ σ : Equiv.Perm (Fin B.length)) (s : Fin B.length → ℂ),
      (∀ ij ∈ permutationInversions B.length σ, (s ij.1 - s ij.2).re = 0) →
        ∀ A, IsNormalizedValue S a (B := permutedShape B ρ) σ
          (permutedBlocks ρ π) s A → Function.Injective A.1)
    (s : Fin B.length → ℂ) (hs : Antitone (fun i => (s i).re))
    (W) (hW : IsNormalizedValue S a Fin.revPerm π s W) : W ≠ 0 := by
  let ρ := Tuple.sort (fun i => (s i).re)
  let q := ρ⁻¹
  let v := (Fin.revPerm : Equiv.Perm (Fin B.length)) * ρ
  let πq := permutedBlocks q π
  let t := permutedParameter (B := B) q s
  have hq : ∀ ij ∈ permutationInversions B.length q, 0 < (s ij.1 - s ij.2).re := by
    intro ij hij
    rw [Complex.sub_re, sub_pos]
    exact inv_sort_inversions_strict (fun i => (s i).re) hij
  have hv : ∀ ij ∈ permutationInversions B.length v, (t ij.1 - t ij.2).re = 0 := by
    intro ij hij
    rw [Complex.sub_re, sub_eq_zero]
    change (s (ρ ij.1)).re = (s (ρ ij.2)).re
    exact rev_sort_inversions_equal (fun i => (s i).re) hs hij
  obtain ⟨P, hP, hPs⟩ := hhol 1 q s (fun ij hij => (hq ij hij).le)
  obtain ⟨Q, hQ, hQt⟩ := hhol q v t
    (fun ij hij => (hv ij hij).ge)
  have hA : IsNormalizedValue S a (B := B) q π s (P.value s) := ⟨P, hP, hPs, rfl⟩
  have hD : IsNormalizedValue S a (B := permutedShape B q) v πq t (Q.value t) :=
    ⟨Q, hQ, hQt, rfl⟩
  have hA₀ := hstrict q s hq (P.value s) hA
  have hDinj := hequal q v t hv (Q.value t) hD
  have hprod : v * q = Fin.revPerm := by simp [v, q, mul_assoc]
  suffices h : ∀ ω : Equiv.Perm (Fin B.length), ω = v * q →
      ∀ U, IsNormalizedValue S a (B := B) ω π s U → U ≠ 0 from h _ hprod.symm W hW
  rintro ω rfl U hU rfl
  have H := normalizedValue_compAt (B := B) (hcoc q v) s hA hD hU
  apply hA₀
  apply Subtype.ext
  apply LinearMap.ext
  intro x
  change (P.value s).1 x = 0
  apply hDinj
  have hx := LinearMap.congr_fun H x
  change 0 = (Q.value t).1 ((P.value s).1 x) at hx
  exact hx.symm.trans (map_zero (Q.value t).1).symm

set_option maxHeartbeats 1700000 in
private theorem complex_normalizedValue_revPerm_ne_zero_discrete (a : ℂˣ) {N : ℕ} {B : BlockShape N}
    (π : Blocks ℂ B)
    (hπ : ∀ i, (π i).IsIrreducibleAdmissible ∧ ∃ x : ℝ, IsDiscreteSeriesBlock complexParameterSystem (π i) x)
    (s : Fin B.length → ℂ) (hs : Antitone (fun i => (s i).re))
    (A) (hA : IsNormalizedValue complexParameterSystem a Fin.revPerm π s A) : A ≠ 0 := by
  let S := complexParameterSystem
  have htemp (i : Fin B.length) : IsTemperedBlock S (π i) :=
    isTemperedBlock_of_isDiscreteSeriesBlock (fun _ hx => hx) (hπ i).2.choose_spec
  have hhol := complexDiscreteSeriesClosedConeHolomorphy a N B π hπ
  have hcomp := ComplexAdjacent.discreteSeriesNormalizedCocycle_complex a N B π hπ
  refine normalizedValue_revPerm_ne_zero_of_strict_and_equalAt hcomp hhol ?_ ?_ s hs A hA
  · intro σ u hu W hW
    obtain ⟨U, hU, hUr⟩ := complex_discreteStrictUnnormalizedNonvanishing a π hπ σ
    obtain ⟨hUs, hUne⟩ := hUr u hu
    refine normalizedValue_ne_zero_of_unnormalized (complexPairEpsilon_differentiable a) ?_
      hU hUs hUne W hW
    intro ds hds
    have ht := complexBlockParameters_tempered (fun i => (hπ i).1) htemp hds
    exact (complexNormalizingFactors_ne_zero_of_tempered σ ds u ht.2).2 hu a
  · intro ρ σ u hu W hW
    let π' := permutedBlocks ρ π
    have hπ' i := hπ (ρ⁻¹ i)
    have hparams : ∃ ds, IsBlockParameters S π' ds := by
      obtain ⟨ds, hds⟩ := exists_temperedBlockParameters S htemp
      exact ⟨fun i => ds (ρ⁻¹ i), fun i => hds.1 (ρ⁻¹ i)⟩
    exact normalizedValue_injective_of_equalInversionsAt (π := π') σ
      (ComplexAdjacent.discreteSeriesNormalizedCocycle_complex a N _ π' hπ' σ σ⁻¹)
      hparams (fun (η : Equiv.Perm (Fin B.length)) => hhol (η * ρ)) u hu W hW

/-- The value of the longest normalized operator on an ordered induction of complex
discrete series has the Langlands quotient as its image. -/
def ComplexDiscreteSeriesLanglandsQuotientImageStatement : Prop :=
  LanglandsQuotientImageFor ℂ complexParameterSystem

theorem complexDiscreteSeriesLanglandsQuotientImage : ComplexDiscreteSeriesLanglandsQuotientImageStatement := by
  intro a N B π hπ s hs
  have hhol := complexDiscreteSeriesClosedConeHolomorphy a N B π hπ
  refine ⟨hhol 1 Fin.revPerm s ?_, fun A hA => ⟨isGKSubmodule_ker A, ?_, ?_⟩⟩
  · intro ij hij
    rw [Complex.sub_re]
    exact sub_nonneg.mpr (hs ((mem_permutationInversions_iff _ _ _).mp hij).1.le)
  · intro htop
    exact complex_normalizedValue_revPerm_ne_zero_discrete a π hπ s hs A hA
      (Subtype.ext (LinearMap.ker_eq_top.mp htop))
  · exact reverseInducedKernel.2 N B π hπ s hs A

end Langlands.NormalizedIntertwining.Archimedean
