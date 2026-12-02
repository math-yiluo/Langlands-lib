import Langlands.Geometry.Building.KPUnramifiedMoyPrasadQuotientStatements
import Langlands.Geometry.Building.IntegerValuationChamberBounded
import Langlands.GroupScheme.Rational.RootRayFromFactorPairs
import Langlands.GroupScheme.Absolute.RegularCocharacterWeights
import Mathlib.Order.CompactlyGenerated.Basic

/-! # The root-block summands of the generic Lie lattice -/

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj NNReal
open Langlands.GroupScheme Langlands.GroupScheme.RelativeRoot
open Langlands.LocalGalois.Separable

namespace Langlands.Geometry.Building

section Weights

variable {k : Type u} [Field k] {S : CommGroupScheme (Spec (CommRingCat.of k))}
    {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
    (i : S.toGrp ⟶ G)

/-- The sum of the weight spaces outside the positive integral ray of the character `a`. -/
def otherRayWeightSum (a : characterLattice S) : Submodule k (Additive (lieKernel G k)) :=
  ⨆ (χ : characterLattice S) (_ : χ ∉ (cyclicTail a 1 : Set (characterLattice S))), weightSpace i χ

private theorem positiveWeightSpan_le_otherRayWeightSum {a b : characterLattice S}
    (h : Disjoint (cyclicTail b 1 : Set (characterLattice S)) (cyclicTail a 1 : Set (characterLattice S))) :
    positiveWeightSpan i b ≤ otherRayWeightSum i a := by
  refine iSup_le fun n => ?_
  exact le_iSup₂_of_le (n.val • b) (Set.disjoint_left.mp h ⟨n.val, n.property, n.property, rfl⟩)
    le_rfl

variable [Smooth G.X.hom]

/-- The weight spaces on a positive ray are disjoint from the weight sum outside that ray. -/
theorem disjoint_positiveWeightSpan_otherRayWeightSum (hS : IsSplitTorus S.toGrp)
    (a : characterLattice S) : Disjoint (positiveWeightSpan i a) (otherRayWeightSum i a) := by
  classical
  let A := (cyclicTail a 1 : Set (characterLattice S))
  have hle : positiveWeightSpan i a ≤ ⨆ χ ∈ A, weightSpace i χ := by
    refine iSup_le fun n => ?_
    exact le_iSup₂_of_le (n.val • a) (show n.val • a ∈ A from
      ⟨n.val, n.property, n.property, rfl⟩) le_rfl
  have h := (isInternal_weightSpace_of_isSplitTorus k G S hS i).submodule_iSupIndep
  exact (h.disjoint_biSup_biSup (s := A) (t := Aᶜ) disjoint_compl_right).mono_left hle

end Weights

namespace MaximalUnramified.BuildingData

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]

local notation "K" => inertiaFixedField F
local notation "𝒪" => fixedFieldIntegers F

attribute [local instance high] GenericLie.instIsScalarTower

/-- The root-block set is already a subgroup if it is the image of the points of a model. -/
theorem mem_rootBlockSubgroup_iff_of_points
    {H : GroupScheme (Spec (CommRingCat.of K))} [IsAffineHom H.X.hom]
    (B : BuildingData F H) (x : B.Apartment) (t : ℝ≥0) (a : relativeRoots B.i)
    (P : Subgroup (rationalPoints H))
    (hP : (P : Set (rationalPoints H)) = B.apartment.filtrationBlock x (fun _ => (t : ℝ)) a.val)
    (g : rationalPoints H) :
    g ∈ rootBlockSubgroup (F := F) (H := H) B x t a ↔
      g ∈ B.apartment.filtrationBlock x (fun _ => (t : ℝ)) a.val := by
  change g ∈ Subgroup.closure (B.apartment.filtrationBlock x (fun _ => (t : ℝ)) a.val) ↔ _
  rw [← hP, Subgroup.closure_eq]
  rfl

/-- Given a Lie lattice sum over the indivisible root blocks and a summand of weight zero,
its intersection with one root block is exactly its summand at that block. -/
theorem inf_rootLieSpace_eq_of_iSup
    {H : GroupScheme (Spec (CommRingCat.of K))} [IsAffineHom H.X.hom]
    (B : BuildingData F H) {L L₀ : Submodule 𝒪 (GenericLie 𝒪 H)}
    (D : B.IndivisibleRoot → Submodule 𝒪 (GenericLie 𝒪 H))
    (h₀ : L₀ ≤ zeroWeightLieSpace (F := F) (H := H) B)
    (hD : ∀ a, D a ≤ rootLieSpace (F := F) (H := H) B a.1)
    (hL : L = L₀ ⊔ ⨆ a, D a) (a : B.IndivisibleRoot) :
    L ⊓ rootLieSpace (F := F) (H := H) B a.1 = D a := by
  have : Smooth H.X.hom := B.isConnectedReductive.smooth
  let hS := B.isMaximalSplitTorus.1.1
  let e := GenericLie.equiv 𝒪 H
  let P := ((otherRayWeightSum B.i a.1.val).comap e.toLinearMap).restrictScalars 𝒪
  let W := L₀ ⊔ ⨆ (b : B.IndivisibleRoot) (_ : b ≠ a), D b
  have hsum : L = D a ⊔ W := by
    rw [hL, iSup_split_single D a, sup_left_comm]
  have hWP : W ≤ P := by
    refine sup_le ?_ (iSup₂_le fun b hb => (hD b).trans ?_)
    · intro X hX
      have hzero : (0 : characterLattice B.S) ∉ (cyclicTail a.1.val 1 : Set (characterLattice B.S)) := by
        rintro ⟨n, -, hn, heq⟩
        exact (hS.nsmul_ne_zero a.1.property.1 hn.ne') heq
      exact (le_iSup₂_of_le (0 : characterLattice B.S) hzero le_rfl :
        weightSpace B.i 0 ≤ otherRayWeightSum B.i a.1.val)
          (show e X ∈ weightSpace B.i 0 from h₀ hX)
    · intro X hX
      have hne : b.1.val ≠ a.1.val := fun h => hb (Subtype.ext (Subtype.ext h))
      exact positiveWeightSpan_le_otherRayWeightSum B.i
        (B.hasOppositeFactorPairs.disjoint_cyclicTail_indivisibleRoots B.i hS
          b.property a.property hne) (show e X ∈ positiveWeightSpan B.i b.1.val from hX)
  have hdis := disjoint_positiveWeightSpan_otherRayWeightSum B.i hS a.1.val
  refine le_antisymm ?_ (le_inf (hsum ▸ le_sup_left) (hD a))
  rintro X ⟨hX, hXroot⟩
  rw [hsum] at hX
  obtain ⟨Y, hY, Z, hZ, rfl⟩ := Submodule.mem_sup.mp hX
  have hZroot := (rootLieSpace (F := F) (H := H) B a.1).sub_mem hXroot (hD a hY)
  rw [add_sub_cancel_left] at hZroot
  have hzero := (Submodule.disjoint_def (R := CommRingCat.of K)
    (M := Additive (lieKernel H (CommRingCat.of K)))).mp hdis (e Z)
    (show e Z ∈ positiveWeightSpan B.i a.1.val from hZroot)
    (show e Z ∈ otherRayWeightSum B.i a.1.val from hWP hZ)
  rw [e.map_eq_zero_iff.mp hzero, add_zero]
  exact hY

end MaximalUnramified.BuildingData

end Langlands.Geometry.Building
