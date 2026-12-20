import Langlands.LinearAlgebra.GMFamiliesRoots

/-! # Combinatorial functions on the affine height space -/

noncomputable section
open Classical
open scoped RealInnerProductSpace

namespace Langlands.Stabilization.Local.Chamber

open GMFamily

universe u v w

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {R S : Finset E} {a : Submodule ℝ E}

/-- Open chamber in the height space. Affine coordinates enter through differences. -/
def Positive (P : parabolics R a) (x : a) : Prop :=
  ∀ r ∈ P.val, 0 < ⟪r, (x : E)⟫

/-- Positive chamber in the dual for the chosen coroot representatives. -/
def DualPositive (coroot : E → a) (P : parabolics R a) (ν : a →ₗ[ℝ] ℝ) : Prop :=
  ∀ r ∈ P.val, 0 < ν (coroot r)

/-- The functions are bounded between zero and one, supported in translated
positive chambers, and form a partition of unity. -/
structure IsPartition (ω : parabolics R a → a → ℝ) : Prop where
  bounds : ∀ P x, ω P x ∈ Set.Icc (0 : ℝ) 1
  support : ∀ P, ∃ y : a, ∀ x, ω P x ≠ 0 → Positive P (x - y)
  total : ∀ x, ∑ P, ω P x = 1

/-- Chambers whose closed cones contain `x`. -/
def incident (R : Finset E) (a : Submodule ℝ E) (x : a) : Finset (parabolics R a) :=
  Finset.univ.filter fun P => ∀ r ∈ P.val, 0 ≤ ⟪r, (x : E)⟫

/-- Divide the mass equally on every wall, including the common vertex. -/
def equalShare (R : Finset E) (a : Submodule ℝ E) (P : parabolics R a) (x : a) : ℝ :=
  if P ∈ incident R a x then ((incident R a x).card : ℝ)⁻¹ else 0

/-- Intersection of parabolic spaces at the level of their positive root sets. -/
def restrictChamber (h : S ⊆ R) (P : parabolics R a) : parabolics S a := by
  refine ⟨P.val ∩ S, ?_⟩
  obtain ⟨p, hp, hP⟩ := mem_parabolics_iff.mp P.property
  refine mem_parabolics_iff.mpr ⟨p, ⟨hp.1, fun r hr => hp.2 r (h hr)⟩, ?_⟩
  ext r
  rw [hP, Finset.mem_inter, mem_posSet, mem_posSet]
  exact ⟨fun t => ⟨t.2, t.1.2⟩, fun t => ⟨⟨h t.1, t.2⟩, t.1⟩⟩

/-- Sum over all chambers with the prescribed intersection. -/
def restrictWeights (h : S ⊆ R) (ω : parabolics R a → a → ℝ)
    (Q : parabolics S a) (x : a) : ℝ :=
  ∑ P, if restrictChamber h P = Q then ω P x else 0

/-- Average for a finite group acting on both indices and affine points. -/
def average (W : Type v) [Group W] [Fintype W] [MulAction W (parabolics R a)]
    [MulAction W a] (ω : parabolics R a → a → ℝ) (P : parabolics R a) (x : a) : ℝ :=
  (Fintype.card W : ℝ)⁻¹ * ∑ w : W, ω (w • P) (w • x)

/-- Equivariance on one conjugacy class representative. -/
def Equivariant (W : Type v) [Group W] [MulAction W (parabolics R a)] [MulAction W a]
    (ω : parabolics R a → a → ℝ) : Prop := ∀ (w : W) P x, ω (w • P) (w • x) = ω P x

/-- Existence, support including the closure, and the region of value one. -/
def PartitionStatement : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (R : Finset E) (a : Submodule ℝ E),
    (∀ r ∈ R, -r ∈ R) →
    IsPartition (equalShare R a) ∧
    ∀ ω : parabolics R a → a → ℝ, IsPartition ω →
      (∀ P, ∃ y : a, ∀ x ∈ tsupport (ω P), Positive P (x - y)) ∧
      (∀ P, ∃ y : a, ∀ x : a, Positive P (x - y) → ω P x = 1)

/-- The averaging formula and the restriction to a smaller ambient group. -/
def SymmetryStatement : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {R : Finset E} {a : Submodule ℝ E}
    (ω : parabolics R a → a → ℝ), IsPartition ω →
    (∀ (W : Type v) [Group W] [Fintype W] [MulAction W (parabolics R a)] [MulAction W a],
      (∀ (w : W) (P : parabolics R a) (x y : a), Positive (w • P) (w • x - w • y) ↔ Positive P (x - y)) →
      IsPartition (average W ω) ∧ Equivariant W (average W ω)) ∧
    (∀ {S : Finset E} (h : S ⊆ R), IsPartition (restrictWeights h ω) ∧
      ∀ (W : Type v) [Group W] [MulAction W (parabolics R a)] [MulAction W a]
        [MulAction W (parabolics S a)],
        (∀ (w : W) (P : parabolics R a), restrictChamber h (w • P) = w • restrictChamber h P) →
        Equivariant W ω → Equivariant W (restrictWeights h ω))

/-- Carry the functions to another representative by inverse substitution. -/
def transport {E' : Type w} [NormedAddCommGroup E'] [InnerProductSpace ℝ E']
    [FiniteDimensional ℝ E'] {S : Finset E'} {b : Submodule ℝ E'}
    (e : parabolics R a ≃ parabolics S b) (t : a ≃ b) (ω : parabolics R a → a → ℝ)
    (Q : parabolics S b) (y : b) : ℝ := ω (e.symm Q) (t.symm y)

/-- Transport by conjugation and independence when the two identifications
on the source differ by a common element of the normalizer quotient. -/
def TransportStatement : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {R : Finset E} {a : Submodule ℝ E}
    {E' : Type w} [NormedAddCommGroup E'] [InnerProductSpace ℝ E']
    [FiniteDimensional ℝ E'] {S : Finset E'} {b : Submodule ℝ E'}
    (e : parabolics R a ≃ parabolics S b) (t : a ≃ b) (ω : parabolics R a → a → ℝ),
    IsPartition ω →
    (∀ (P : parabolics R a) (x y : a), Positive (e P) (t x - t y) ↔ Positive P (x - y)) →
    IsPartition (transport e t ω) ∧ (∀ P x, transport e t ω (e P) (t x) = ω P x) ∧
    ∀ (W : Type v) [Group W] [MulAction W (parabolics R a)] [MulAction W a],
      Equivariant W ω → ∀ (e' : parabolics R a ≃ parabolics S b) (t' : a ≃ b) (w : W),
      (∀ P, e'.symm P = w • e.symm P) → (∀ x, t'.symm x = w • t.symm x) →
      transport e' t' ω = transport e t ω

/-- Chamber functions and their functoriality in VIII.1.1. -/
def ChamberCutoffStatement : Prop :=
  PartitionStatement.{u} ∧ SymmetryStatement.{u,v} ∧ TransportStatement.{u,v,w}

end Langlands.Stabilization.Local.Chamber
