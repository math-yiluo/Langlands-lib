import Langlands.Representation.Aubert.General.GLBinaryPoints
import Langlands.GroupScheme.Rational.RelativeTitsNondegeneracy
import Langlands.Group.GL.OppositeBlocks

/-! # Rational opposite parabolics in lower block coordinates -/

noncomputable section
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency.types false
universe u
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Aubert.General.RationalPointFamily.GL
open GroupScheme Langlands.AlgebraicGeometry.PointTopology
open Langlands.GeneralLinear (BlockShape)
open GroupScheme.GeneralLinear

variable (k : Type u) [Field k] {n : ℕ} (B : BlockShape n)

private theorem negative_weights (w : Fin n → ℤ)
    (hw : ∀ x y, w x < w y ↔ blockShapeWeight B x < blockShapeWeight B y)
    (g : Langlands.GeneralLinear n k) :
    (g ∈ blockParabolicSubgroup k (-w) ↔ g ∈ B.oppositeParabolic k) ∧
    (g ∈ blockUnipotentSubgroup k (-w) ↔ g ∈ B.oppositeUnipotentSubgroup k) := by
  have lt {i j : Fin B.length} (a : Fin (B.size i)) (b : Fin (B.size j)) :
      (-w) (B.index i a) < (-w) (B.index j b) ↔ i < j := by
    rw [Pi.neg_apply, Pi.neg_apply, neg_lt_neg_iff, hw, blockShapeWeight_lt_iff]
  have le {i j : Fin B.length} (a : Fin (B.size i)) (b : Fin (B.size j)) :
      (-w) (B.index i a) ≤ (-w) (B.index j b) ↔ i ≤ j := by
    rw [← not_lt, lt, not_lt]
  have hp : g ∈ blockParabolicSubgroup k (-w) ↔ g ∈ B.oppositeParabolic k := by
    rw [mem_blockParabolicSubgroup, B.mem_oppositeParabolic_iff]
    constructor
    · exact fun h i j a b hij => h _ _ ((lt a b).mpr hij)
    · intro h x y
      obtain ⟨⟨i, a⟩, rfl⟩ := B.indexEquiv.surjective x
      obtain ⟨⟨j, b⟩, rfl⟩ := B.indexEquiv.surjective y
      exact fun hxy => h i j a b ((lt a b).mp hxy)
  refine ⟨hp, ?_⟩
  rw [mem_blockUnipotentSubgroup, B.mem_oppositeUnipotentSubgroup_iff]
  constructor
  · intro h
    refine ⟨hp.mp ?_, ?_⟩
    · rw [mem_blockParabolicSubgroup]
      intro x y hxy
      rw [h x y hxy.le, Matrix.one_apply_ne (ne_of_apply_ne _ hxy.ne)]
    · intro i a b
      simpa only [Matrix.one_apply, EmbeddingLike.apply_eq_iff_eq] using
        h _ _ ((le a b).mpr le_rfl)
  · rintro ⟨h, hd⟩ x y
    obtain ⟨⟨i, a⟩, rfl⟩ := B.indexEquiv.surjective x
    obtain ⟨⟨j, b⟩, rfl⟩ := B.indexEquiv.surjective y
    intro hxy
    change g (B.index i a) (B.index j b) = (1 : Matrix (Fin n) (Fin n) k) (B.index i a) (B.index j b)
    rcases ((le a b).mp hxy).lt_or_eq with hij | rfl
    · have hlt := (lt a b).mpr hij
      rw [Matrix.one_apply_ne (ne_of_apply_ne _ hlt.ne)]
      exact (B.mem_oppositeParabolic_iff k g).mp h i j a b hij
    · simpa only [Matrix.one_apply, EmbeddingLike.apply_eq_iff_eq] using hd i a b

local notation "diagT" => diagonalTorus (Fin n) (CommRingCat.of k)
local notation "ν" => upperCocharacter k n
local notation "hν" => upperCocharacter_strictAnti k n
local notation "K" => blockRootSubsetEquiv k ν hν B
local notation "θ" => rationalPointsContinuousMulEquiv n k

variable [TopologicalSpace k] [IsTopologicalRing k]
variable (ζ : cocharacterLattice (splitTorus.commGroupScheme
  (Spec (CommRingCat.of k)) (ULift (Fin n))))

/-- Every cocharacter defining the standard face yields the same lower
matrix parabolic and unipotent radical after inversion. -/
theorem opposite_mem (hζ : IsStandardCocharacter diagT ν (rootSet diagT ν K) ζ)
    (x : RationalPoint k (groupScheme (Fin n) (CommRingCat.of k)).X) :
    (x ∈ oppositeParabolic diagT ζ ↔ θ x ∈ B.oppositeParabolic k) ∧
    (x ∈ oppositeUnipotent diagT ζ ↔ θ x ∈ B.oppositeUnipotentSubgroup k) := by
  rw [rootSet_blockRootSubsetEquiv] at hζ
  have hinv : Dynamic.inverseCocharacter (CommGroupScheme.groupHom ζ ≫ diagT) =
      CommGroupScheme.groupHom (-ζ) ≫ diagT :=
    (groupHom_neg_comp_eq_oppositeCocharacter diagT ζ).symm
  rw [oppositeParabolic, oppositeUnipotent, hinv, cocharacter_comp_diagonalTorus_eq,
    map_neg, parabolic_diagonalCocharacter, unipotent_diagonalCocharacter]
  let w := cocharacterCoordEquiv (Fin n) k ζ
  have h := negative_weights k B w (standardCocharacter_weight_lt_iff k ν hν B ζ hζ) (θ x)
  let φ := globalSectionsEquiv (CommRingCat.of k)
  let g := pointsEquiv (Fin n) (CommRingCat.of k) (Over.mk (𝟙 _)) x
  exact ⟨(glRingEquiv_mem_blockParabolicSubgroup_iff (-w) φ (g := g)).symm.trans h.1,
    (glRingEquiv_mem_blockUnipotentSubgroup_iff (-w) φ (g := g)).symm.trans h.2⟩

/-- The ambient matrix chart restricted to the opposite parabolic. -/
def oppositeBlocks (hζ : IsStandardCocharacter diagT ν (rootSet diagT ν K) ζ) :
    oppositeParabolic diagT ζ ≃ₜ* B.oppositeParabolic k :=
  GroupTransport.subgroupEquiv θ (fun x => (opposite_mem k B ζ hζ x).1)

end Langlands.Aubert.General.RationalPointFamily.GL
