import Langlands.Representation.NormalizedIntertwining.AdjacentPairStages
import Langlands.Representation.Shahidi.ThreeBlockSwapPermutations
import Langlands.Representation.NormalizedIntertwining.BlockDiagonalHolomorphyProof
import Langlands.Representation.NormalizedIntertwining.NormalizedTransport
import Langlands.Representation.NormalizedIntertwining.IdentityPresentation
import Langlands.Representation.NormalizedIntertwining.CocycleIntegral
import Langlands.Representation.NormalizedIntertwining.SpehBlockSplitDescent

/-!
# Normalized operators of three blocks moved past each other

Let `ρ = (ρ₀, ρ₁, ρ₂)` be three irreducible admissible blocks. Moving the last block to the
front is the product of the adjacent swaps `(1 2)` and then `(0 1)`; moving the first block to
the back is the product of `(0 1)` and then `(1 2)`. Each adjacent swap is block diagonal for a
bracketing of the three blocks into two groups, so its normalized operator is holomorphic where
the normalized operator of the swapped pair is (`blockDiagonalHolomorphy`), and the two swaps
compose by the normalized cocycle relation for length-additive products. This is the
three-block computation of Mœglin–Waldspurger (1989), §I.6.3, printed p. 623.
-/

noncomputable section

namespace Langlands.NormalizedIntertwining

open GeneralLinear HarmonicAnalysis Shahidi Parabolic

universe uF uV

section Transport

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p}

variable {ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier}
  {ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ}

/-- Holomorphy of `N(σ, π, s)` is unchanged under heterogeneous equalities of the rank, the
shape, the blocks, the parameter and the permutation. -/
theorem isNormalizedHolomorphicAt_congr {N N' : ℕ} (hN : N = N') {B : BlockShape N}
    {B' : BlockShape N'} (hB : HEq B B')
    {π : Blocks.{uF, max uF uV} F.canonicalTopologicalData B}
    {π' : Blocks.{uF, max uF uV} F.canonicalTopologicalData B'} (hπ : HEq π π')
    {s : Fin B.length → ℂ} {s' : Fin B'.length → ℂ} (hs : HEq s s')
    {σ : Equiv.Perm (Fin B.length)} {σ' : Equiv.Perm (Fin B'.length)} (hσ : HEq σ σ') :
    IsNormalizedHolomorphicAt.{uF, uV} F ψ ν σ π s ↔
      IsNormalizedHolomorphicAt.{uF, uV} F ψ ν σ' π' s' := by
  subst hN
  obtain rfl := eq_of_heq hB
  obtain rfl := eq_of_heq hπ
  obtain rfl := eq_of_heq hs
  obtain rfl := eq_of_heq hσ
  exact Iff.rfl

/-- The normalized operator of the identity permutation is holomorphic everywhere. -/
theorem isNormalizedHolomorphicAt_of_eq_one {N : ℕ} {B : BlockShape N}
    {π : Blocks.{uF, max uF uV} F.canonicalTopologicalData B}
    (hπ : ∀ i, letI := F.canonicalTopologicalData.topology
      Representation.IsIrreducible (π i).representation ∧ (π i).IsAdmissible)
    {τ : Equiv.Perm (Fin B.length)} (hτ : τ = 1) (s : Fin B.length → ℂ) :
    IsNormalizedHolomorphicAt.{uF, uV} F ψ ν τ π s := by
  obtain ⟨P, hP, hreg⟩ := exists_identity_presentation (ψ := ψ) (ν := ν)
    unnormalizedPresentationExistence_proof hπ τ hτ
  exact ⟨P, hP, (hreg s).1⟩

/-- If the lengths of `σ` and `τ` add, holomorphy of `N(σ, π, ·)` at `s` and of
`N(τ, σπ, ·)` at `σs` gives holomorphy of `N(τσ, π, ·)` at `s`. -/
theorem isNormalizedHolomorphicAt_mul_of_length_additive {N : ℕ} {B : BlockShape N}
    {π : Blocks.{uF, max uF uV} F.canonicalTopologicalData B}
    (hπ : ∀ i, letI := F.canonicalTopologicalData.topology
      Representation.IsIrreducible (π i).representation ∧ (π i).IsAdmissible)
    {σ τ : Equiv.Perm (Fin B.length)}
    (hlen : permutationInversionCount B.length (τ * σ) =
      permutationInversionCount B.length τ + permutationInversionCount B.length σ)
    {s : Fin B.length → ℂ} (h₁ : IsNormalizedHolomorphicAt.{uF, uV} F ψ ν σ π s)
    (h₂ : IsNormalizedHolomorphicAt.{uF, uV} F ψ ν (B := permutedShape B σ) τ
      (permutedBlocks σ π) (permutedParameter σ s)) :
    IsNormalizedHolomorphicAt.{uF, uV} F ψ ν (τ * σ) π s := by
  obtain ⟨P₁, hP₁, hs₁⟩ := h₁
  obtain ⟨Q, hQ, hsQ⟩ := h₂
  obtain ⟨P, hP, hs, -⟩ := exists_normalized_compose_of_cocycleAt
    (cocycleAt_of_length_additive integralCocycle hπ hlen) hπ hP₁ hQ hs₁ hsQ
  exact ⟨P, hP, hs⟩

end Transport

/-- The ordered three-block shape `(a, b, c)` of a rank `N` equal to `a + (b + c)`. -/
abbrev threeBlocksOf (a b c : ℕ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) {N : ℕ}
    (h : a + (b + c) = N) : BlockShape N where
  length := 3
  size := ![a, b, c]
  positive := (threeBlocks a b c ha hb hc).positive
  sum_eq := (threeBlocks a b c ha hb hc).sum_eq.trans h

section Fine

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p}
  {ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier}
  {ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ}
  {a b c : ℕ} {ha : 0 < a} {hb : 0 < b} {hc : 0 < c} {N : ℕ} {h : a + (b + c) = N}

local notation "T" => F.canonicalTopologicalData

/-- Exchanging the last two of three blocks: `N((1 2), ρ, w)` is holomorphic where
`N((0 1), (ρ₁, ρ₂), (w₁, w₂))` is. -/
theorem isNormalizedHolomorphicAt_swapLastPair
    (ρ : Blocks.{uF, max uF uV} T (threeBlocksOf a b c ha hb hc h))
    (hρ : ∀ i, letI := F.canonicalTopologicalData.topology
      Representation.IsIrreducible (ρ i).representation ∧ (ρ i).IsAdmissible)
    (J : Blocks.{uF, max uF uV} T (twoBlocks b c hb hc)) (hJ0 : J 0 = ρ 1) (hJ1 : J 1 = ρ 2)
    (w : Fin 3 → ℂ)
    (hJ : IsNormalizedHolomorphicAt.{uF, uV} F ψ ν (Equiv.swap 0 1) J ![w 1, w 2]) :
    IsNormalizedHolomorphicAt.{uF, uV} F ψ ν (Equiv.swap 1 2) ρ w := by
  let R := leftRefinement a b c ha hb hc
  let δ : ∀ g, Blocks.{uF, max uF uV} T (R g) :=
    Fin.cases (motive := fun g => Blocks.{uF, max uF uV} T (R g)) (fun _ => ρ 0)
      (Fin.cases (motive := fun g : Fin 1 => Blocks.{uF, max uF uV} T (R g.succ)) J
        finZeroElim)
  let u : ∀ g, Fin (R g).length → ℂ :=
    Fin.cases (motive := fun g => Fin (R g).length → ℂ) (fun _ => w 0)
      (Fin.cases (motive := fun g : Fin 1 => Fin (R g.succ).length → ℂ) ![w 1, w 2]
        finZeroElim)
  have hδ : ∀ g j, letI := F.canonicalTopologicalData.topology
      Representation.IsIrreducible (δ g j).representation ∧ (δ g j).IsAdmissible := by
    intro g j
    fin_cases g <;> fin_cases j
    · exact hρ 0
    · have := hρ 1
      rw [← hJ0] at this
      exact this
    · have := hρ 2
      rw [← hJ1] at this
      exact this
  have hg : ∀ g, IsNormalizedHolomorphicAt.{uF, uV} F ψ ν
      (lastPairSwapFamily a b c ha hb hc g) (δ g) (u g) := by
    intro g
    fin_cases g
    · exact isNormalizedHolomorphicAt_of_eq_one (fun j => hδ 0 j) rfl _
    · exact hJ
  have hbd := blockDiagonalHolomorphy.{uF, uV} p F ψ ν _ R δ hδ _ u hg
  refine (isNormalizedHolomorphicAt_congr h ?_ ?_ ?_ ?_).mp hbd
  · exact blockShape_heq_of_size h rfl (fun i => by fin_cases i <;> rfl)
  · refine blocks_heq_of_shape_heq T h
      (blockShape_heq_of_size h rfl (fun i => by fin_cases i <;> rfl)) rfl _ _ ?_
    intro i
    fin_cases i
    · exact HEq.rfl
    · exact heq_of_eq hJ0
    · exact heq_of_eq hJ1
  · exact heq_parameter_of_eq rfl _ _ (fun i => by fin_cases i <;> rfl)
  · exact heq_perm_of_val rfl _ _ (fun i => by fin_cases i <;> rfl)

/-- Exchanging the first two of three blocks: `N((0 1), ρ, w)` is holomorphic where
`N((0 1), (ρ₀, ρ₁), (w₀, w₁))` is. -/
theorem isNormalizedHolomorphicAt_swapFirstPair
    (ρ : Blocks.{uF, max uF uV} T (threeBlocksOf a b c ha hb hc h))
    (hρ : ∀ i, letI := F.canonicalTopologicalData.topology
      Representation.IsIrreducible (ρ i).representation ∧ (ρ i).IsAdmissible)
    (J : Blocks.{uF, max uF uV} T (twoBlocks a b ha hb)) (hJ0 : J 0 = ρ 0) (hJ1 : J 1 = ρ 1)
    (w : Fin 3 → ℂ)
    (hJ : IsNormalizedHolomorphicAt.{uF, uV} F ψ ν (Equiv.swap 0 1) J ![w 0, w 1]) :
    IsNormalizedHolomorphicAt.{uF, uV} F ψ ν (Equiv.swap 0 1) ρ w := by
  let R := rightRefinement a b c ha hb hc
  let δ : ∀ g, Blocks.{uF, max uF uV} T (R g) :=
    Fin.cases (motive := fun g => Blocks.{uF, max uF uV} T (R g)) J
      (Fin.cases (motive := fun g : Fin 1 => Blocks.{uF, max uF uV} T (R g.succ))
        (fun _ => ρ 2) finZeroElim)
  let u : ∀ g, Fin (R g).length → ℂ :=
    Fin.cases (motive := fun g => Fin (R g).length → ℂ) ![w 0, w 1]
      (Fin.cases (motive := fun g : Fin 1 => Fin (R g.succ).length → ℂ) (fun _ => w 2)
        finZeroElim)
  have hδ : ∀ g j, letI := F.canonicalTopologicalData.topology
      Representation.IsIrreducible (δ g j).representation ∧ (δ g j).IsAdmissible := by
    intro g j
    fin_cases g <;> fin_cases j
    · have := hρ 0
      rw [← hJ0] at this
      exact this
    · have := hρ 1
      rw [← hJ1] at this
      exact this
    · exact hρ 2
  have hg : ∀ g, IsNormalizedHolomorphicAt.{uF, uV} F ψ ν
      (firstPairSwapFamily a b c ha hb hc g) (δ g) (u g) := by
    intro g
    fin_cases g
    · exact hJ
    · exact isNormalizedHolomorphicAt_of_eq_one (fun j => hδ 1 j) rfl _
  have hbd := blockDiagonalHolomorphy.{uF, uV} p F ψ ν _ R δ hδ _ u hg
  have hN : a + b + c = N := (Nat.add_assoc a b c).trans h
  refine (isNormalizedHolomorphicAt_congr hN ?_ ?_ ?_ ?_).mp hbd
  · exact blockShape_heq_of_size hN rfl (fun i => by fin_cases i <;> rfl)
  · refine blocks_heq_of_shape_heq T hN
      (blockShape_heq_of_size hN rfl (fun i => by fin_cases i <;> rfl)) rfl _ _ ?_
    intro i
    fin_cases i
    · exact heq_of_eq hJ0
    · exact heq_of_eq hJ1
    · exact HEq.rfl
  · exact heq_parameter_of_eq rfl _ _ (fun i => by fin_cases i <;> rfl)
  · exact heq_perm_of_val rfl _ _ (fun i => by fin_cases i <;> rfl)

/-- Moving the last of three blocks to the front, MW §I.6.3, p. 623: if `N((0 1), (ρ₀, ρ₂), ·)`
is holomorphic at `(w₀, w₂)` and `N((0 1), (ρ₁, ρ₂), ·)` at `(w₁, w₂)`, then
`N((0 1)(1 2), ρ, ·)` is holomorphic at `w`. -/
theorem isNormalizedHolomorphicAt_moveLastToFront
    (ρ : Blocks.{uF, max uF uV} T (threeBlocksOf a b c ha hb hc h))
    (hρ : ∀ i, letI := F.canonicalTopologicalData.topology
      Representation.IsIrreducible (ρ i).representation ∧ (ρ i).IsAdmissible)
    (J₁ : Blocks.{uF, max uF uV} T (twoBlocks a c ha hc)) (hJ₁0 : J₁ 0 = ρ 0)
    (hJ₁1 : J₁ 1 = ρ 2)
    (J₂ : Blocks.{uF, max uF uV} T (twoBlocks b c hb hc)) (hJ₂0 : J₂ 0 = ρ 1)
    (hJ₂1 : J₂ 1 = ρ 2) (w : Fin 3 → ℂ)
    (h₁ : IsNormalizedHolomorphicAt.{uF, uV} F ψ ν (Equiv.swap 0 1) J₁ ![w 0, w 2])
    (h₂ : IsNormalizedHolomorphicAt.{uF, uV} F ψ ν (Equiv.swap 0 1) J₂ ![w 1, w 2]) :
    IsNormalizedHolomorphicAt.{uF, uV} F ψ ν (Equiv.swap 0 1 * Equiv.swap 1 2) ρ w := by
  have hstep₁ := isNormalizedHolomorphicAt_swapLastPair ρ hρ J₂ hJ₂0 hJ₂1 w h₂
  have h' : a + (c + b) = N := by omega
  let ρ' : Blocks.{uF, max uF uV} T (threeBlocksOf a c b ha hc hb h') :=
    Fin.cases (motive := fun i => letI := F.canonicalTopologicalData.topology
        SmoothRep.{0, uF, max uF uV} ℂ
          (GeneralLinear ((threeBlocksOf a c b ha hc hb h').size i) F.Carrier))
      (ρ 0) (Fin.cases (ρ 2) (Fin.cases (ρ 1) finZeroElim))
  have hρ' : ∀ i, letI := F.canonicalTopologicalData.topology
      Representation.IsIrreducible (ρ' i).representation ∧ (ρ' i).IsAdmissible := by
    intro i
    fin_cases i
    · exact hρ 0
    · exact hρ 2
    · exact hρ 1
  have hstep₂ := isNormalizedHolomorphicAt_swapFirstPair (ψ := ψ) (ν := ν) ρ' hρ' J₁ hJ₁0 hJ₁1
    ![w 0, w 2, w 1] h₁
  have hstep₂' : IsNormalizedHolomorphicAt.{uF, uV} F ψ ν
      (B := permutedShape (threeBlocksOf a b c ha hb hc h) (Equiv.swap 1 2))
      (Equiv.swap (0 : Fin 3) (1 : Fin 3))
      (permutedBlocks (Equiv.swap 1 2) ρ) (permutedParameter (Equiv.swap 1 2) w) := by
    have hB : HEq (threeBlocksOf a c b ha hc hb h')
        (permutedShape (threeBlocksOf a b c ha hb hc h) (Equiv.swap 1 2)) :=
      blockShape_heq_of_size rfl rfl (fun i => by fin_cases i <;> rfl)
    refine (isNormalizedHolomorphicAt_congr rfl hB ?_ ?_ ?_).mp hstep₂
    · refine blocks_heq_of_shape_heq T rfl hB rfl _ _ ?_
      intro i
      fin_cases i <;> exact HEq.rfl
    · exact heq_parameter_of_eq rfl _ _ (fun i => by fin_cases i <;> rfl)
    · exact heq_perm_of_val rfl _ _ (fun i => by fin_cases i <;> rfl)
  have hlen : permutationInversionCount 3 (Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2) =
      permutationInversionCount 3 (Equiv.swap (0 : Fin 3) 1) +
        permutationInversionCount 3 (Equiv.swap (1 : Fin 3) 2) := by decide
  exact isNormalizedHolomorphicAt_mul_of_length_additive hρ hlen hstep₁ hstep₂'

/-- Moving the first of three blocks to the back, MW §I.6.3, p. 623: if `N((0 1), (ρ₀, ρ₁), ·)`
is holomorphic at `(w₀, w₁)` and `N((0 1), (ρ₀, ρ₂), ·)` at `(w₀, w₂)`, then
`N((1 2)(0 1), ρ, ·)` is holomorphic at `w`. -/
theorem isNormalizedHolomorphicAt_moveFirstToBack
    (ρ : Blocks.{uF, max uF uV} T (threeBlocksOf a b c ha hb hc h))
    (hρ : ∀ i, letI := F.canonicalTopologicalData.topology
      Representation.IsIrreducible (ρ i).representation ∧ (ρ i).IsAdmissible)
    (J₁ : Blocks.{uF, max uF uV} T (twoBlocks a b ha hb)) (hJ₁0 : J₁ 0 = ρ 0)
    (hJ₁1 : J₁ 1 = ρ 1)
    (J₂ : Blocks.{uF, max uF uV} T (twoBlocks a c ha hc)) (hJ₂0 : J₂ 0 = ρ 0)
    (hJ₂1 : J₂ 1 = ρ 2) (w : Fin 3 → ℂ)
    (h₁ : IsNormalizedHolomorphicAt.{uF, uV} F ψ ν (Equiv.swap 0 1) J₁ ![w 0, w 1])
    (h₂ : IsNormalizedHolomorphicAt.{uF, uV} F ψ ν (Equiv.swap 0 1) J₂ ![w 0, w 2]) :
    IsNormalizedHolomorphicAt.{uF, uV} F ψ ν (Equiv.swap 1 2 * Equiv.swap 0 1) ρ w := by
  have hstep₁ := isNormalizedHolomorphicAt_swapFirstPair ρ hρ J₁ hJ₁0 hJ₁1 w h₁
  have h' : b + (a + c) = N := by omega
  let ρ' : Blocks.{uF, max uF uV} T (threeBlocksOf b a c hb ha hc h') :=
    Fin.cases (motive := fun i => letI := F.canonicalTopologicalData.topology
        SmoothRep.{0, uF, max uF uV} ℂ
          (GeneralLinear ((threeBlocksOf b a c hb ha hc h').size i) F.Carrier))
      (ρ 1) (Fin.cases (ρ 0) (Fin.cases (ρ 2) finZeroElim))
  have hρ' : ∀ i, letI := F.canonicalTopologicalData.topology
      Representation.IsIrreducible (ρ' i).representation ∧ (ρ' i).IsAdmissible := by
    intro i
    fin_cases i
    · exact hρ 1
    · exact hρ 0
    · exact hρ 2
  have hstep₂ := isNormalizedHolomorphicAt_swapLastPair (ψ := ψ) (ν := ν) ρ' hρ' J₂ hJ₂0 hJ₂1
    ![w 1, w 0, w 2] h₂
  have hstep₂' : IsNormalizedHolomorphicAt.{uF, uV} F ψ ν
      (B := permutedShape (threeBlocksOf a b c ha hb hc h) (Equiv.swap 0 1))
      (Equiv.swap (1 : Fin 3) (2 : Fin 3))
      (permutedBlocks (Equiv.swap 0 1) ρ) (permutedParameter (Equiv.swap 0 1) w) := by
    have hB : HEq (threeBlocksOf b a c hb ha hc h')
        (permutedShape (threeBlocksOf a b c ha hb hc h) (Equiv.swap 0 1)) :=
      blockShape_heq_of_size rfl rfl (fun i => by fin_cases i <;> rfl)
    refine (isNormalizedHolomorphicAt_congr rfl hB ?_ ?_ ?_).mp hstep₂
    · refine blocks_heq_of_shape_heq T rfl hB rfl _ _ ?_
      intro i
      fin_cases i <;> exact HEq.rfl
    · exact heq_parameter_of_eq rfl _ _ (fun i => by fin_cases i <;> rfl)
    · exact heq_perm_of_val rfl _ _ (fun i => by fin_cases i <;> rfl)
  have hlen : permutationInversionCount 3 (Equiv.swap (1 : Fin 3) 2 * Equiv.swap 0 1) =
      permutationInversionCount 3 (Equiv.swap (1 : Fin 3) 2) +
        permutationInversionCount 3 (Equiv.swap (0 : Fin 3) 1) := by decide
  exact isNormalizedHolomorphicAt_mul_of_length_additive hρ hlen hstep₁ hstep₂'

end Fine

end Langlands.NormalizedIntertwining
