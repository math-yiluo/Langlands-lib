import Langlands.Endoscopy.CoTempered.MixedMiddleFactors
import Langlands.Endoscopy.CoTempered.MiddleUnit
import Langlands.Representation.NormalizedIntertwining.PairFactorExistenceProof

/-! # Inversions of the middle refinement and their scalar products -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered.MiddleInversions
open GeneralLinear Geometric HarmonicAnalysis NormalizedIntertwining _root_.Polynomial MixedOperators
universe u l

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p)
  (ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier)
  (ν : Langlands.LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ)

local notation "T" => F.canonicalTopologicalData

/-- The pair relation in a single inversion, with the dual taken on the second block. -/
def Test {n m : ℕ} (A : letI := F.canonicalTopologicalData.topology; SmoothRep.{0,u,max u l} ℂ (GeneralLinear n F.Carrier))
    (B : letI := F.canonicalTopologicalData.topology; SmoothRep.{0,u,max u l} ℂ (GeneralLinear m F.Carrier))
    (L : ℂ[X]) : Prop :=
  letI := F.canonicalTopologicalData.topology
  letI := F.canonicalTopologicalData.generalLinearTopologicalGroup m
  IsBlockPairLPolynomial.{u,l} F ψ ν A B.contragredient L

private theorem read_flat {N : ℕ} (D : BlockShape N) (S : BlockRefinement D)
    (δ : ∀ i, NormalizedIntertwining.Blocks.{u,max u l} T (S i))
    (i j : (k : Fin (D).length) × Fin (S k).length) (L : ℂ[X])
    (h : Test.{u,l} F ψ ν (Parabolic.flattenedSmoothFamily F T D S δ (D.flattenBlockEquiv S i))
      (Parabolic.flattenedSmoothFamily F T D S δ (D.flattenBlockEquiv S j)) L) :
    Test.{u,l} F ψ ν (δ i.1 i.2) (δ j.1 j.2) L := by
  let f := D.flattenBlockEquiv S
  let test := fun i j : (k : Fin (D).length) × Fin (S k).length =>
    Test.{u,l} F ψ ν (δ i.1 i.2) (δ j.1 j.2) L
  change test (f.symm (f i)) (f.symm (f j)) at h
  rw [f.symm_apply_apply, f.symm_apply_apply] at h
  exact h

variable {N a b r : ℕ} (ha : 0 < a) (hb : 0 < b) (h : a + b = N) (hr : 0 < r) (h₀ : r + r = b)
local notation "D" => BlockShape.reverse (BlockShape.ofPair a b ha hb h)
local notation "S" => middleRefinement ha hb h hr h₀
local notation "f" => BlockShape.flattenBlockEquiv D S
local notation "w" => (Equiv.swap (0 : Fin 2) (1 : Fin 2) : Equiv.Perm (Fin 2))
local notation "i₀" => (0 : Fin 2)
local notation "i₁" => (1 : Fin 2)
local notation "j₀" => (0 : Fin 1)
local notation "τ" => refinedPermutation D S w
local notation "t" => refinedParameter D S (middleShifts ha hb h hr h₀)

private theorem coarse : permutationInversions 2 w = {(0,1)} :=
  permutationInversions_adjacentSwap rfl

private abbrev x (j : Fin 2) := f ⟨i₀,j⟩
private abbrev y := f ⟨i₁,j₀⟩
local notation "x₀" => x ha hb h hr h₀ 0
local notation "x₁" => x ha hb h hr h₀ 1
local notation "y₀" => y ha hb h hr h₀

private theorem first_ne_second : (x₀,y₀) ≠ (x₁,y₀) := by
  intro e
  have he : (⟨i₀,i₀⟩ : (k : Fin (D).length) × Fin (S k).length) = ⟨i₀,i₁⟩ :=
    (f).injective (congrArg Prod.fst e)
  have hv := congrArg (fun z : (k : Fin (D).length) × Fin (S k).length => z.2.val) he
  exact Nat.zero_ne_one hv

private theorem fine : permutationInversions ((D).flatten S).length τ = {(x₀,y₀),(x₁,y₀)} := by
  ext ⟨i,j⟩
  obtain ⟨⟨i,a'⟩,rfl⟩ := (f).surjective i
  obtain ⟨⟨j,b'⟩,rfl⟩ := (f).surjective j
  refine (mem_refinedPermutationInversions_iff D S w ⟨i,a'⟩ ⟨j,b'⟩).trans ?_
  change (i,j) ∈ permutationInversions 2 w ↔ _
  erw [coarse, Finset.mem_singleton, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro he
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    have hb' : b' = j₀ := Subsingleton.elim (α := Fin 1) _ _
    subst b'
    have two (k : Fin 2) : k = 0 ∨ k = 1 := by omega
    rcases two a' with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (he | he)
    · exact Prod.ext (congrArg Sigma.fst ((f).injective (congrArg Prod.fst he)))
        (congrArg Sigma.fst ((f).injective (congrArg Prod.snd he)))
    · exact Prod.ext (congrArg Sigma.fst ((f).injective (congrArg Prod.fst he)))
        (congrArg Sigma.fst ((f).injective (congrArg Prod.snd he)))

private theorem at_block (q : (k : Fin (D).length) × Fin (S k).length) (s : Fin 2 → ℂ) :
    t s (f q) = s q.1 + (middleShifts ha hb h hr h₀ q.1 q.2 : ℂ) := by
  let g := fun q : (k : Fin (D).length) × Fin (S k).length =>
    s q.1 + (middleShifts ha hb h hr h₀ q.1 q.2 : ℂ)
  exact congrArg g ((f).symm_apply_apply q)

private theorem shifts (s : Fin 2 → ℂ) :
    t s x₀ - t s y₀ = -(1/2) + MiddleUnit.diff s ∧
    t s x₁ - t s y₀ = 1/2 + MiddleUnit.diff s := by
  have e₀ : t s x₀ = s 0 + ((-(1/2) : ℝ) : ℂ) := at_block ha hb h hr h₀ ⟨i₀,i₀⟩ s
  have e₁ : t s x₁ = s 0 + ((1/2 : ℝ) : ℂ) := at_block ha hb h hr h₀ ⟨i₀,i₁⟩ s
  have e₂ : t s y₀ = s 1 + ((0 : ℝ) : ℂ) := at_block ha hb h hr h₀ ⟨i₁,j₀⟩ s
  rw [e₀,e₁,e₂]
  unfold MiddleUnit.diff
  push_cast
  constructor <;> ring

/-- Compare the actual normalizers once the pair polynomials have been identified.
Each fine inversion uses the same polynomial, with its own epsilon monomial. -/
theorem unit (ρ : NormalizedIntertwining.Blocks.{u,max u l} T D) (δ : ∀ i, NormalizedIntertwining.Blocks.{u,max u l} T (S i))
    (hρ : ∀ i, letI := F.canonicalTopologicalData.topology
      Representation.IsIrreducible (ρ i).representation ∧ (ρ i).IsAdmissible)
    (P Q : ℂ[X]) (hP : P.eval 0 = 1) (hQ : Q ≠ 0)
    (hshift : ∀ z, Q.eval z = P.eval (MiddleUnit.half T * z))
    (hrec : ∃ (d : ℕ) (k : ℂ), k ≠ 0 ∧ ∀ z : ℂ, z ≠ 0 →
      P.eval z = k * (-z)^d * P.eval z⁻¹)
    (hc : ∀ L, Test.{u,l} F ψ ν (ρ (0 : Fin 2)) (ρ (1 : Fin 2)) L → L = Q)
    (hf : ∀ i : Fin 2, ∀ L, Test.{u,l} F ψ ν (δ i₀ i) (δ i₁ j₀) L → L = P) :
    IsRefinementUnit.{u,l} F ψ ν D S w ρ δ (middleShifts ha hb h hr h₀) 0 := by
  intro L' e' h'
  obtain ⟨L,e,hL⟩ := inversionPairFactorsExistence.{u,l} p F ψ ν N D ρ hρ w
  have hC : L i₀ i₁ = Q := hc _ (hL (i₀,i₁) (by
    change (0,1) ∈ permutationInversions 2 w
    rw [coarse]; exact Finset.mem_singleton_self _)).1
  have hF (i : Fin 2) : L' (x ha hb h hr h₀ i) y₀ = P := by
    apply hf i
    apply read_flat F ψ ν D S δ ⟨i₀,i⟩ ⟨i₁,j₀⟩
    have hm := (mem_refinedPermutationInversions_iff D S w ⟨i₀,i⟩ ⟨i₁,j₀⟩).mpr (by
      change (0,1) ∈ permutationInversions 2 w
      rw [coarse]; exact Finset.mem_singleton_self _)
    exact (h' _ hm).1
  refine ⟨L,e,hL,?_⟩
  refine MiddleUnit.compare T P Q hP hQ hshift hrec (e i₀ i₁) (e' x₀ y₀) (e' x₁ y₀)
    (normalizingNumerator T w L) (normalizingDenominator T w L e)
    (fun s => normalizingNumerator T τ L' (t s))
    (fun s => normalizingDenominator T τ L' e' (t s)) ?_ ?_ ?_ ?_
  · intro s
    erw [normalizingNumerator, coarse, Finset.prod_singleton]
    simp only [hC, add_sub_assoc]
  · intro s
    erw [normalizingDenominator, coarse, Finset.prod_singleton]
    simp only [hC]
  · intro s
    obtain ⟨d₀,d₁⟩ := shifts ha hb h hr h₀ s
    rw [normalizingNumerator, fine, Finset.prod_pair (first_ne_second ha hb h hr h₀)]
    simp only [hF, add_sub_assoc, d₀, d₁]
    rw [show (1 : ℂ) + (-(1/2) + MiddleUnit.diff s) = 1/2 + MiddleUnit.diff s by ring,
      show (1 : ℂ) + (1/2 + MiddleUnit.diff s) = 3/2 + MiddleUnit.diff s by ring]
  · intro s
    obtain ⟨d₀,d₁⟩ := shifts ha hb h hr h₀ s
    rw [normalizingDenominator, fine, Finset.prod_pair (first_ne_second ha hb h hr h₀)]
    simp only [hF, d₀, d₁]

end Langlands.Endoscopy.CoTempered.MiddleInversions
