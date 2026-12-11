import Langlands.Representation.NormalizedIntertwining.Archimedean.CenteredCharacterSegmentSwap
import Langlands.Representation.NormalizedIntertwining.Archimedean.DiscreteSeriesHolomorphyReductionProof
import Langlands.Representation.NormalizedIntertwining.Archimedean.NormalizedCocycleProof

/-! # Invertibility of the normalized swap of two centered rank-one segments -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.Archimedean Langlands.GeneralLinear Langlands.LocalFactor.Archimedean
open Langlands.Global.CuspidalPairEisenstein.LocalJacquet (swapBlocks)

private abbrev pairRank (k : Fin 2 → ℕ) := ∑ i, (k i + 1) * 1

private abbrev pairShape (k : Fin 2 → ℕ) {N : ℕ} (hN : pairRank k = N) : BlockShape N :=
  ⟨2, fun i => (k i + 1) * 1, fun _ => Nat.mul_pos (Nat.succ_pos _) Nat.one_pos, hN⟩

private abbrev Unseparated (k : Fin 2 → ℕ) (x : Fin 2 → ℂ) : Prop :=
  ¬ SegmentEndpointsSeparated ((x 0).re - (k 0 : ℝ) / 2) ((x 0).re + (k 0 : ℝ) / 2)
    ((x 1).re - (k 1 : ℝ) / 2) ((x 1).re + (k 1 : ℝ) / 2)

private abbrev CharacterSegments {F : Type} [RCLike F] [MeasurableSpace F]
    (S : ParameterSystem F) (k : Fin 2 → ℕ) {N : ℕ} (hN : pairRank k = N)
    (η : Fin 2 → Block F 1) (J : Blocks F (pairShape k hN)) : Prop :=
  (∀ i, (η i).IsIrreducibleAdmissible ∧ ∃ t : ℝ, IsDiscreteSeriesBlock S (η i) t) ∧
  (∀ i, IsSegmentQuotient (J i) (η i) (k i) Nat.one_pos rfl (-(k i : ℝ) / 2))

private abbrev RegularSwap (F : Type) [RCLike F] [MeasurableSpace F] (S : ParameterSystem F) : Prop :=
  ∀ (k : Fin 2 → ℕ) (η : Fin 2 → Block F 1) (a : Fˣ) (x : Fin 2 → ℂ)
      (N : ℕ) (hN : pairRank k = N) (J : Blocks F (pairShape k hN)),
    CharacterSegments S k hN η J → Unseparated k x →
    IsNormalizedHolomorphicAt S a (B := pairShape k hN) swapBlocks J x

/-- The normalized swap of centered rank-one segment quotients is regular and every
value is bijective when the shifted endpoints are unseparated, over either field. -/
def CenteredCharacterSegmentSwapIsomorphismStatement : Prop :=
  (∀ (k : Fin 2 → ℕ) (η : Fin 2 → Block ℝ 1) (a : ℝˣ) (x : Fin 2 → ℂ)
      (N : ℕ) (hN : pairRank k = N) (J : Blocks ℝ (pairShape k hN)),
    CharacterSegments realParameterSystem k hN η J → Unseparated k x →
    IsNormalizedHolomorphicAt realParameterSystem a (B := pairShape k hN) swapBlocks J x ∧
    ∀ A, IsNormalizedValue realParameterSystem a (B := pairShape k hN) swapBlocks J x A →
      Function.Bijective A.val) ∧
  (∀ (k : Fin 2 → ℕ) (η : Fin 2 → Block ℂ 1) (a : ℂˣ) (x : Fin 2 → ℂ)
      (N : ℕ) (hN : pairRank k = N) (J : Blocks ℂ (pairShape k hN)),
    CharacterSegments complexParameterSystem k hN η J → Unseparated k x →
    IsNormalizedHolomorphicAt complexParameterSystem a (B := pairShape k hN) swapBlocks J x ∧
    ∀ A, IsNormalizedValue complexParameterSystem a (B := pairShape k hN) swapBlocks J x A →
      Function.Bijective A.val)

private theorem real_swap_regular : RegularSwap ℝ realParameterSystem := by
  intro k η a x N hN J hJ hx
  subst N
  have hparam (i : Fin 2) : ∃ p : RealCharacterData,
      IsRealLanglandsParameter (η i) [.character p] ∧ IsRealUnitaryDiscreteBlock (.character p) := by
    obtain ⟨t, p, hp, hu, _⟩ := (hJ.1 i).2
    cases p with
    | character p => exact ⟨p, hp, hu⟩
    | induced p =>
      have hr : 2 = 1 := hp.1
      omega
  choose p hp hu using hparam
  exact centeredCharacterSegmentSwap.1 k η p J a x (fun i => (hJ.1 i).1) hp hu hJ.2 hx

private theorem complex_swap_regular : RegularSwap ℂ complexParameterSystem := by
  intro k η a x N hN J hJ hx
  subst N
  have hparam (i : Fin 2) : ∃ p : ComplexCharacterData,
      IsComplexLanglandsParameter (η i) [p] ∧ p.exponent.re = 0 := by
    obtain ⟨t, p, hp, hu, _⟩ := (hJ.1 i).2
    exact ⟨p, hp, hu⟩
  choose p hp hu using hparam
  exact centeredCharacterSegmentSwap.2 k η p J a x (fun i => (hJ.1 i).1) hp hu hJ.2 hx

private theorem rank_after_swap (k : Fin 2 → ℕ) :
    pairRank (fun i => k (swapBlocks⁻¹ i)) = pairRank k := by
  simp [pairRank, Fin.sum_univ_two, swapBlocks, add_comm]

private theorem unseparated_after_swap {k : Fin 2 → ℕ} {x : Fin 2 → ℂ} (hx : Unseparated k x) :
    Unseparated (fun i => k (swapBlocks⁻¹ i)) (fun i => x (swapBlocks⁻¹ i)) := by
  simpa [Unseparated, SegmentEndpointsSeparated, swapBlocks, or_comm] using hx

private theorem swap_isomorphism {F : Type} [RCLike F] [MeasurableSpace F] {S : ParameterSystem F}
    (hreg : RegularSwap F S) (hcoc : NormalizedCocycleFor F S)
    (k : Fin 2 → ℕ) (η : Fin 2 → Block F 1) (a : Fˣ) (x : Fin 2 → ℂ)
    (N : ℕ) (hN : pairRank k = N) (J : Blocks F (pairShape k hN))
    (hJ : CharacterSegments S k hN η J) (hx : Unseparated k x) :
    IsNormalizedHolomorphicAt S a (B := pairShape k hN) swapBlocks J x ∧
    ∀ A, IsNormalizedValue S a (B := pairShape k hN) swapBlocks J x A → Function.Bijective A.val := by
  let σ := swapBlocks
  let k₁ : Fin 2 → ℕ := fun i => k (σ⁻¹ i)
  let k₂ : Fin 2 → ℕ := fun i => k₁ (σ⁻¹ i)
  have hN₁ : pairRank k₁ = N := (rank_after_swap k).trans hN
  have hN₂ : pairRank k₂ = N := (rank_after_swap k₁).trans hN₁
  let J₁ : Blocks F (pairShape k₁ hN₁) := permutedBlocks (B := pairShape k hN) σ J
  let J₂ : Blocks F (pairShape k₂ hN₂) := permutedBlocks (B := pairShape k₁ hN₁) σ J₁
  refine ⟨hreg k η a x N hN J hJ hx, ?_⟩
  intro A hA
  have hQ := hreg k₁ (fun i => η (σ⁻¹ i)) a (permutedParameter (B := pairShape k hN) σ x) N hN₁ J₁
    ⟨fun i => hJ.1 (σ⁻¹ i), fun i => hJ.2 (σ⁻¹ i)⟩ (unseparated_after_swap hx)
  have hR := hreg k₂ (fun i => η (σ⁻¹ (σ⁻¹ i))) a
    (permutedParameter (B := pairShape k₁ hN₁) σ (permutedParameter (B := pairShape k hN) σ x)) N hN₂ J₂
    ⟨fun i => hJ.1 (σ⁻¹ (σ⁻¹ i)), fun i => hJ.2 (σ⁻¹ (σ⁻¹ i))⟩
    (unseparated_after_swap (unseparated_after_swap hx))
  exact normalizedValue_bijective_of_inverse hcoc (fun i => (hJ.2 i).1) hA hQ hR

theorem centeredCharacterSegmentSwapIsomorphism : CenteredCharacterSegmentSwapIsomorphismStatement :=
  ⟨swap_isomorphism real_swap_regular normalizedCocycle.1,
    swap_isomorphism complex_swap_regular normalizedCocycle.2⟩

end Langlands.NormalizedIntertwining.Archimedean
