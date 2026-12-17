import Langlands.Endoscopy.TwistedAubert.GLChain
import Langlands.GroupScheme.Rational.ArthurRelativeCombinatorics
import Langlands.Global.GeneralLinearStandardParabolicFamily

/-! # The pinned GL involution on the parameters of Arthur truncation -/

noncomputable section

open CategoryTheory AlgebraicGeometry TensorProduct
open scoped Classical

namespace Langlands.Endoscopy.Truncation

open GroupScheme GroupScheme.GeneralLinear GroupScheme.RealTorusSpace
open TwistedAubert Aubert.ActualCutComplex Aubert.General.RationalPointFamily.GL

universe u

variable (F : Type u) [Field F] (n : ℕ)

local notation "𝔻" => splitTorus.commGroupScheme (Spec (CommRingCat.of F)) (ULift (Fin n))
local notation "iD" => diagonalTorus (Fin n) (CommRingCat.of F)
local notation "ν" => upperCocharacter F n

/-- Negated reversal on characters of the diagonal torus. -/
def reverseCharacter : characterLattice 𝔻 ≃ₗ[ℤ] characterLattice 𝔻 :=
  (permutationAction (Fin n) F Fin.revPerm).trans (LinearEquiv.neg ℤ)

/-- Negative of the longest permutation on the real cocharacter space. -/
def reverseParameter : V 𝔻 ≃ₗ[ℝ] V 𝔻 :=
  (relativeWeylRealAction iD (QuotientGroup.mk (permNormalizer F Fin.revPerm))).trans
    (LinearEquiv.neg ℝ)

@[simp] theorem reverseCharacter_coord (χ : characterLattice 𝔻) (j : Fin n) :
    characterCoordEquiv (Fin n) F (reverseCharacter F n χ) j =
      -characterCoordEquiv (Fin n) F χ j.rev := by
  change characterCoordEquiv (Fin n) F (-(permutationAction (Fin n) F Fin.revPerm χ)) j = _
  rw [map_neg, Pi.neg_apply, characterCoordEquiv_permutationAction]
  rfl

@[simp] theorem reverseCharacter_twice (χ : characterLattice 𝔻) :
    reverseCharacter F n (reverseCharacter F n χ) = χ := by
  apply (characterCoordEquiv (Fin n) F).injective
  funext j
  simp

@[simp] theorem eval_reverseParameter (χ : characterLattice 𝔻) (v : V 𝔻) :
    eval 𝔻 (reverseCharacter F n χ) (reverseParameter F n v) = eval 𝔻 χ v := by
  have h := GroupScheme.pair_relativeWeyl iD (QuotientGroup.mk (permNormalizer F Fin.revPerm))
    ((1 : ℝ) ⊗ₜ[ℤ] χ) v
  rw [relativeWeylFullRealAction_tmul, relativeWeylLatticeAction_mk, weylAction_permNormalizer] at h
  simp only [eval_eq_pair, reverseCharacter, reverseParameter, LinearEquiv.trans_apply,
    LinearEquiv.neg_apply, TensorProduct.tmul_neg, map_neg, LinearMap.neg_apply, neg_neg]
  exact h

variable {n}

@[simp] theorem reverseCharacter_simpleRootCharacter (a : Fin (n - 1)) :
    reverseCharacter F n (simpleRootCharacter F a) = simpleRootCharacter F a.rev := by
  have h₁ : (adjacentRootPair a.rev).val.1 = (adjacentRootPair a).val.2.rev := by
    apply Fin.ext
    simp only [adjacentRootPair, Fin.val_rev]
    omega
  have h₂ : (adjacentRootPair a.rev).val.2 = (adjacentRootPair a).val.1.rev := by
    apply Fin.ext
    simp only [adjacentRootPair, Fin.val_rev]
    omega
  apply (characterCoordEquiv (Fin n) F).injective
  funext j
  rw [reverseCharacter_coord, characterCoordEquiv_simpleRootCharacter,
    characterCoordEquiv_simpleRootCharacter]
  have he (x : Fin n) : j.rev = x ↔ j = x.rev := by
    constructor
    · rintro rfl
      simp
    · rintro rfl
      simp
  simp only [rootCoord, h₁, h₂, Pi.sub_apply, Pi.single_apply, he, neg_sub]

/-- A standard parabolic indexed by block cuts goes to the one with reversed cuts. -/
theorem reverseCharacter_blockSimpleRoots (s : Cuts n) :
    reverseCharacter F n '' blockSimpleRoots F (shape s) =
      blockSimpleRoots F (shape (reflect s)) := by
  unfold blockSimpleRoots
  rw [Set.image_image]
  have hm (a : Fin (n - 1)) : a.rev ∈ (shape (reflect s)).uncuts ↔ a ∈ (shape s).uncuts := by
    simp only [Langlands.GeneralLinear.BlockShape.mem_uncuts_iff, shape,
      Langlands.GeneralLinear.BlockShape.cuts_cutEquiv_symm, reflect]
    change (roots n).toEmbedding a ∉ s.map (roots n).toEmbedding ↔ _
    rw [Finset.mem_map']
  ext χ
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact ⟨a.rev, (hm a).mpr ha, (reverseCharacter_simpleRootCharacter F a).symm⟩
  · rintro ⟨a, ha, rfl⟩
    refine ⟨a.rev, (hm a.rev).mp (by simpa using ha), ?_⟩
    simp

variable (n) in
theorem reverseCharacter_simpleRelativeRoots :
    reverseCharacter F n '' simpleRelativeRoots iD ν = simpleRelativeRoots iD ν := by
  rw [Global.GeneralLinearStandardFamily.simpleRelativeRoots_eq]
  ext χ
  constructor
  · rintro ⟨_, ⟨a, rfl⟩, rfl⟩
    exact ⟨a.rev, (reverseCharacter_simpleRootCharacter F a).symm⟩
  · rintro ⟨a, rfl⟩
    exact ⟨_, ⟨a.rev, rfl⟩, by simp⟩

variable (n)

/-- Equality on the integral characters determines a real parameter. -/
theorem parameter_ext {x y : V 𝔻} (h : ∀ χ : characterLattice 𝔻, eval 𝔻 χ x = eval 𝔻 χ y) :
    x = y := by
  have := split_isPerfPair (k := F) (ULift.{u} (Fin n))
  apply (LinearMap.IsPerfPair.bijective_right (pair 𝔻)).injective
  apply LinearMap.ext
  intro z
  change pair 𝔻 z x = pair 𝔻 z y
  induction z using TensorProduct.inductionOn with
  | tmul r χ =>
    have he := h χ
    rw [eval_eq_pair] at he
    rw [show r ⊗ₜ[ℤ] χ = r • ((1 : ℝ) ⊗ₜ[ℤ] χ) by rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one],
      map_smul, LinearMap.smul_apply, LinearMap.smul_apply, he]
  | add a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]

@[simp] theorem reverseParameter_twice (v : V 𝔻) :
    reverseParameter F n (reverseParameter F n v) = v := by
  apply parameter_ext
  intro χ
  have h := eval_reverseParameter F n (reverseCharacter F n χ) (reverseParameter F n v)
  rwa [reverseCharacter_twice, eval_reverseParameter] at h

open ArthurRelative

/-- The fundamental weights and the hatted cones of Arthur for every pair of
standard parabolics, under signed reversal of the parameter. -/
def PinnedConeStatement : Prop :=
  ∀ (F : Type u) [Field F] (n : ℕ) (D : RelativeRootReflectionData
    (diagonalTorus (Fin n) (CommRingCat.of F))),
  let i := diagonalTorus (Fin n) (CommRingCat.of F)
  let ν₀ := upperCocharacter F n
  let hG := isConnectedReductive_generalLinear F (Fin n)
  let hi := isMaximalSplitTorus_diagonalTorus (n := Fin n) F
  let θ := reverseCharacter F n
  let σ := reverseParameter F n
  ∀ (J : Set (characterLattice (splitTorus.commGroupScheme
      (Spec (CommRingCat.of F)) (ULift (Fin n))))), J ⊆ simpleRelativeRoots i ν₀ →
    (∀ α ∈ J, ∀ H, weight hG hi ν₀ D (θ '' J) (θ α) (σ H) = weight hG hi ν₀ D J α H) ∧
    (∀ I ⊆ J, ∀ H T, tauHat hG hi ν₀ D (θ '' I) (θ '' J) (σ H - σ T) =
      tauHat hG hi ν₀ D I J (H - T))

end Langlands.Endoscopy.Truncation
