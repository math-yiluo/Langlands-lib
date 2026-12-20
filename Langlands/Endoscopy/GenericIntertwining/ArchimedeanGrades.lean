import Langlands.Endoscopy.GenericIntertwining.ArchimedeanProduct
import Langlands.Endoscopy.GenericIntertwining.ClassicalMaximal
import Langlands.LocalFactor.ArchimedeanPairFactor

/-! # Archimedean blocks for a tempered adjoint grade -/

noncomputable section

namespace Langlands.Endoscopy.GenericIntertwining.ArchimedeanFactors

open Langlands.LocalFactor.Archimedean

/-- A complex Weil model with purely imaginary radial exponents. -/
structure ComplexBlocks where
  blocks : List ComplexCharacterData
  unitary : ∀ d ∈ blocks, d.exponent.re = 0

def exponent : RealBlock → ℂ
  | .character d => d.exponent
  | .induced d => d.exponent

/-- A real Weil model, including blocks induced from complex characters. -/
structure RealBlocks where
  blocks : List RealBlock
  unitary : ∀ d ∈ blocks, (exponent d).re = 0

namespace ComplexBlocks

variable (X Y : ComplexBlocks)

def dual : ComplexBlocks where
  blocks := X.blocks.map ComplexCharacterData.inverse
  unitary d hd := by
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hd
    change (-e.exponent).re = 0
    rw [Complex.neg_re, X.unitary e he, neg_zero]

def conjugate : ComplexBlocks where
  blocks := X.blocks.map ComplexCharacterData.conj
  unitary d hd := by
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hd
    exact X.unitary e he

def pair : ComplexBlocks where
  blocks := complexPairBlocks X.blocks Y.blocks
  unitary d hd := by
    obtain ⟨e, he, hmem⟩ := List.mem_flatMap.mp hd
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hmem
    change (e.exponent + f.exponent).re = 0
    rw [Complex.add_re, X.unitary e he, Y.unitary f hf, add_zero]

def induced : RealBlocks where
  blocks := X.blocks.map RealBlock.induced
  unitary d hd := by
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hd
    exact X.unitary e he

theorem regular {s : ℂ} (hs : 0 < s.re) : (complexLFactor X.blocks).denominator s ≠ 0 := by
  rw [complexLFactor_regular_iff]
  intro d hd n h
  have q := congrArg Complex.re h
  simp [X.unitary d hd] at q
  linarith [Nat.cast_nonneg (α := ℝ) n, abs_nonneg (d.weight : ℝ)]

def factor : RegularL := ⟨complexLFactor X.blocks, X.regular (by simp)⟩

def grade (a : ℂˣ) (c : NNReal) (hc : 0 < c) : GradedFactor where
  L := X.factor
  dual := X.dual.factor
  eps := ⟨complexEpsilon X.blocks a c hc, differentiable_complexEpsilon _ _ _ _⟩

theorem dual_dual : X.dual.dual = X := by
  cases X
  simp [dual, Function.comp_def]

end ComplexBlocks

namespace RealBlocks

variable (X Y : RealBlocks)

def dual : RealBlocks where
  blocks := X.blocks.map dualRealBlock
  unitary d hd := by
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hd
    have h : exponent (dualRealBlock e) = -exponent e := by cases e <;> rfl
    rw [h, Complex.neg_re, X.unitary e he, neg_zero]

private theorem tensor_exponent {d e f : RealBlock} (h : f ∈ d.tensor e) :
    exponent f = exponent d + exponent e := by
  cases d <;> cases e <;> simp only [RealBlock.tensor, List.mem_cons, List.not_mem_nil,
    or_false] at h
  · subst f; rfl
  · subst f; exact add_comm _ _
  · subst f; rfl
  · rcases h with rfl | rfl <;> rfl

def pair : RealBlocks where
  blocks := realPairBlocks X.blocks Y.blocks
  unitary d hd := by
    obtain ⟨e, he, hmem⟩ := List.mem_flatMap.mp hd
    obtain ⟨f, hf, hd⟩ := List.mem_flatMap.mp hmem
    rw [tensor_exponent hd, Complex.add_re, X.unitary e he, Y.unitary f hf, add_zero]

theorem regular {s : ℂ} (hs : 0 < s.re) : (realLFactor X.blocks).denominator s ≠ 0 := by
  rw [realLFactor_regular_iff]
  constructor
  · intro d hd n h
    have hu : d.exponent.re = 0 := X.unitary _ hd
    have q := congrArg Complex.re h
    simp [hu] at q
    linarith [Nat.cast_nonneg (α := ℝ) n, Nat.cast_nonneg (α := ℝ) d.parity.val]
  · intro d hd n h
    have hu : d.exponent.re = 0 := X.unitary _ hd
    have q := congrArg Complex.re h
    simp [hu] at q
    linarith [Nat.cast_nonneg (α := ℝ) n, abs_nonneg (d.weight : ℝ)]

def factor : RegularL := ⟨realLFactor X.blocks, X.regular (by simp)⟩

def grade (a : ℝˣ) (c : NNReal) (hc : 0 < c) : GradedFactor where
  L := X.factor
  dual := X.dual.factor
  eps := ⟨realEpsilon X.blocks a c hc, differentiable_realEpsilon _ _ _ _⟩

theorem dual_dual : X.dual.dual = X := by
  have h : dualRealBlock ∘ dualRealBlock = id := by
    funext d
    cases d <;> simp [dualRealBlock]
  cases X
  simp [dual, h]

end RealBlocks
end Langlands.Endoscopy.GenericIntertwining.ArchimedeanFactors
