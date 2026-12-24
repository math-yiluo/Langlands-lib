import Langlands.Endoscopy.CoTempered.OrderedDiagonalBlocks
import Langlands.GroupScheme.Rational.SubgroupRelativeRootComparison
import Langlands.GroupScheme.Rational.SplitTorusRootNegationProof

/-! # Defining cocharacters and order tests for rational flags -/

noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory MeasureTheory.Measure
open scoped CategoryTheory.MonObj NNReal
open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology
open Langlands.HarishChandraSchwartz Langlands.HarishChandraSchwartz.RationalSemistandard
namespace Langlands.Endoscopy.CoTempered.MainDiagram.Mixed
open BlockOrders Plancherel TensorProduct

universe u
set_option quotPrecheck false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency.types false

variable {F : Type u} [Field F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [Smooth G.X.hom]
  {A : CommGroupScheme (Spec (CommRingCat.of F))}
  {M P P' : GroupScheme (Spec (CommRingCat.of F))}
  {p : P ⟶ G} {l : M ⟶ P} {p' : P' ⟶ G} {l' : M ⟶ P'}
  {a : A.toGrp ⟶ M}
  (r : ParabolicRootPresentation p l a) (r' : ParabolicRootPresentation p' l' a)
  (hG : IsConnectedReductive G)

namespace FlagOrder

variable (ζ : cocharacterLattice A)
  (realizes : SubgroupFunctor.range p =
    Dynamic.parabolic (CommGroupScheme.groupHom ζ ≫ a ≫ l ≫ p))

include realizes in
private theorem nonnegative (α : characterLattice A) (hα : α ∈ relativeRoots (a ≫ l ≫ p)) :
    0 ≤ latticePairing A α r.splitComponentCocharacter ↔ 0 ≤ latticePairing A α ζ := by
  have eq := congrArg (RelativeRoot.subgroupRelativeRoots (a ≫ l ≫ p))
    (r.parabolic_eq_splitComponentCocharacter.symm.trans realizes)
  rw [RelativeRoot.subgroupRelativeRoots_dynamicParabolic
        r.isCompatible.splitComponent.1.isSplitSubtorus.1,
      RelativeRoot.subgroupRelativeRoots_dynamicParabolic
        r.isCompatible.splitComponent.1.isSplitSubtorus.1] at eq
  simpa only [Set.mem_ofPred_eq, hα, true_and] using Set.ext_iff.mp eq α

include realizes in
theorem negative (α : characterLattice A) (hα : α ∈ relativeRoots (a ≫ l ≫ p)) :
    latticePairing A α r.splitComponentCocharacter < 0 ↔ latticePairing A α ζ < 0 := by
  rw [← not_le, ← not_le, nonnegative r ζ realizes α hα]

include hG realizes in
theorem positive (α : characterLattice A) (hα : α ∈ relativeRoots (a ≫ l ≫ p)) :
    0 < latticePairing A α r.splitComponentCocharacter ↔ 0 < latticePairing A α ζ := by
  have hs := r.isCompatible.splitComponent.1.isSplitSubtorus
  have hi : IsSplitSubtorus (a ≫ l ≫ p) :=
    ⟨hs.1, hs.2.comp (r.isCompatible.levi.isClosedSubgroup.comp r.isCompatible.parabolic.isClosedSubgroup)⟩
  have hn := negative r ζ realizes (-α) (neg_mem_relativeRoots_of_isSplitSubtorus hG hi α hα)
  simpa only [map_neg, LinearMap.neg_apply, neg_lt_zero] using hn

end FlagOrder

variable {b : ℕ+} {k N : ℕ} (s t : Fin N → ℤ)
  (f : A ⟶ splitTorus.commGroupScheme (Spec (CommRingCat.of F)) (ULift.{u} (Fin N)))

/-- A displayed cocharacter and a compatible ordering of the matrix
weights. Only the relative order of distinct weights matters. -/
structure FlagOrder (p : P ⟶ G) (l : M ⟶ P) (a : A.toGrp ⟶ M)
    (f : A ⟶ splitTorus.commGroupScheme (Spec (CommRingCat.of F)) (ULift.{u} (Fin N)))
    (s : Fin N → ℤ) where
  ζ : cocharacterLattice A
  realizes : SubgroupFunctor.range p = Dynamic.parabolic (CommGroupScheme.groupHom ζ ≫ a ≫ l ≫ p)
  order : ∀ i j, latticePairing A (matrixWeight f j) ζ < latticePairing A (matrixWeight f i) ζ →
    s i < s j

/-- Exact negative ranks are one possible choice of defining weights.
They may also be shifted or multiplied by a common positive integer. -/
def FlagOrder.ofAffine (ζ : cocharacterLattice A)
    (realizes : SubgroupFunctor.range p = Dynamic.parabolic (CommGroupScheme.groupHom ζ ≫ a ≫ l ≫ p))
    (u d : ℤ) (hd : 0 < d)
    (pair : ∀ i, latticePairing A (matrixWeight f i) ζ = u - d * s i) : FlagOrder p l a f s :=
  ⟨ζ, realizes, fun i j h => by
    rw [pair, pair, sub_lt_sub_iff_left] at h
    exact (mul_lt_mul_iff_right₀ hd).mp h⟩

/-- The exact weight computation for the chosen cocharacter is a
special case requiring no separate parabolic comparison. -/
def FlagOrder.chosen
    (pair : ∀ i, latticePairing A (matrixWeight f i) r.splitComponentCocharacter = -s i) :
    FlagOrder p l a f s :=
  FlagOrder.ofAffine s f r.splitComponentCocharacter r.parabolic_eq_splitComponentCocharacter
    0 1 zero_lt_one (by simpa only [one_mul, zero_sub] using pair)

variable [Mono r.data.i.hom.hom.left]
  [Mono (CommGroupScheme.groupHom r.data.f).hom.hom.left] [Fintype (relativeWeylGroup r.data.i)]
  {labels : Fin N → Coordinate b k} {δ : Index b k → rationalCharacters M}
  {ρ : MatrixRepresentation G (Fin N)}

local notation "B₀" => weylInducedCharacterForm r.isCompatible.splitComponent.1.isSplitSubtorus.1
  r.isCompatible.maximalSplit.isSplitSubtorus.1 r.data.f r.data.i

/-- Construct diagonal data using any displayed defining cocharacters.
The root-sign tests are transferred to the choices in the presentations. -/
def OrderedDiagonalBlocks.ofOrders
    (diag : (a ≫ l ≫ p) ≫ ρ = CommGroupScheme.groupHom f ≫
      GeneralLinear.diagonalTorus (Fin N) (CommRingCat.of F))
    (first : FlagOrder p l a f s) (second : FlagOrder p' l' a f t)
    (y : Fin N → cocharacterLattice A) (m : Fin N → ℤ) (nonzero : ∀ i, m i ≠ 0)
    (pair : ∀ i j, latticePairing A (rationalCharacters.equivCharacterLattice A
      (characterRestrict a (δ j))) (y i) = m i * Valuations.coefficient (labels i) j)
    (dual : ∃ c : ℝ, 0 < c ∧ ∀ i, ∀ ξ : characterLattice A,
      (m i : ℝ) * B₀ ((1 : ℝ) ⊗ₜ[ℤ] ξ) ((1 : ℝ) ⊗ₜ[ℤ] matrixWeight f i) =
        c * (latticePairing A ξ (y i) : ℝ)) : OrderedDiagonalBlocks r r' labels δ s t ρ where
  f := f
  diag := diag
  first i j hα h := by
    have h' := (FlagOrder.positive r hG first.ζ first.realizes _ hα).mp h
    rw [map_sub, LinearMap.sub_apply, sub_pos] at h'
    exact first.order i j h'
  second i j hα h := by
    have h' := (FlagOrder.negative r' second.ζ second.realizes _ hα).mp h
    rw [map_sub, LinearMap.sub_apply, sub_neg] at h'
    exact second.order j i h'
  y := y
  m := m
  nonzero := nonzero
  pair := pair
  dual := dual

end Langlands.Endoscopy.CoTempered.MainDiagram.Mixed
