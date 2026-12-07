import Langlands.Global.AdelicStandardParabolicFamilyConstruction
import Langlands.Representation.Aubert.General.GeneralLinearRationalIndexing
import Langlands.GroupScheme.Rational.GeneralLinearProof
import Langlands.Global.AdelicGroupPointTopology
import Langlands.Global.AdelicGroupNormOneFunctorial
import Langlands.Global.AdelicSubgroupQuotient
import Langlands.GroupScheme.GeneralLinearBlockLeviProjection
import Langlands.Global.RankinSelberg.ProjectionExpansion

/-! # The standard parabolic family of `GL_n`

The general `StandardParabolicFamily` for `GL_n` over a number field, built from the diagonal
torus and a decreasing generic cocharacter. The standard parabolic, Levi and unipotent
subgroups of a block shape `B` are identified with the block matrix subgroups `B.parabolic`,
`B.leviSubgroup` and `B.unipotentSubgroup`: on points over every `F`-algebra, on adelic
points, and on rational points, where the coset spaces `P(F) \ GL_n(F)` are compared. -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Global.GeneralLinearStandardFamily

open Langlands.GroupScheme
open Langlands.GeneralLinear (BlockShape)

variable (F : Type u) [Field F] [NumberField F] (n : ℕ)

local notation "GLG" => GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of F)

private local instance standardFamilyIsAffine (F : Type u) [Field F] (n : ℕ) :
    IsAffine (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of F)).X.left :=
  GroupScheme.GeneralLinear.isAffine_groupScheme (Fin n) (CommRingCat.of F)

private local instance standardFamilyLocallyOfFiniteType (F : Type u) [Field F] (n : ℕ) :
    LocallyOfFiniteType (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of F)).X.hom :=
  have := IsConnectedReductive.smooth (isConnectedReductive_generalLinear F (Fin n))
  inferInstance

/-- The standard parabolic family of `GL_n` for the diagonal torus and the upper triangular
minimal parabolic, selected by the decreasing cocharacter `t ↦ diag(1, t⁻¹, …, t^{-(n-1)})`. -/
def family : StandardParabolicFamily F GLG :=
  StandardParabolicFamily.ofMaximalSplitTorus (isConnectedReductive_generalLinear F (Fin n))
    (GroupScheme.GeneralLinear.diagonalTorus (Fin n) (CommRingCat.of F))
    (GroupScheme.GeneralLinear.isMaximalSplitTorus_diagonalTorus F)
    (Aubert.General.RationalPointFamily.GL.upperCocharacter F n)
    (Aubert.General.RationalPointFamily.GL.upperCocharacter_generic F n)

omit [NumberField F] in
theorem simpleRelativeRoots_eq :
    simpleRelativeRoots (GroupScheme.GeneralLinear.diagonalTorus (Fin n) (CommRingCat.of F))
        (Aubert.General.RationalPointFamily.GL.upperCocharacter F n) =
      Set.range (GroupScheme.GeneralLinear.simpleRootCharacter F (N := n)) :=
  GroupScheme.GeneralLinear.simpleRelativeRoots_diagonalTorus F _
    (Aubert.General.RationalPointFamily.GL.upperCocharacter_strictAnti F n)

/-- The standard index of a block shape: the adjacent simple roots inside its blocks. -/
def blockIndex (B : BlockShape n) : StandardIndex F GLG (family F n).i (family F n).ν :=
  ⟨GroupScheme.GeneralLinear.blockSimpleRoots F B, by
    change _ ⊆ simpleRelativeRoots
      (GroupScheme.GeneralLinear.diagonalTorus (Fin n) (CommRingCat.of F))
      (Aubert.General.RationalPointFamily.GL.upperCocharacter F n)
    rw [simpleRelativeRoots_eq]
    exact GroupScheme.GeneralLinear.blockSimpleRoots_subset_range F B⟩

omit [NumberField F] in
theorem blockStructure (B : BlockShape n) :
    let i := GroupScheme.GeneralLinear.diagonalTorus (Fin n) (CommRingCat.of F)
    let ν := Aubert.General.RationalPointFamily.GL.upperCocharacter F n
    let J := GroupScheme.GeneralLinear.blockSimpleRoots F B
    standardParabolic i ν J = GroupScheme.GeneralLinear.blockShapeParabolic B (CommRingCat.of F) ∧
    standardLevi i ν J = GroupScheme.GeneralLinear.blockShapeLevi B (CommRingCat.of F) ∧
    standardUnipotent i ν J =
      GroupScheme.GeneralLinear.blockShapeUnipotent B (CommRingCat.of F) := by
  have h := ((generalLinearStandardParabolic F n
    (Aubert.General.RationalPointFamily.GL.upperCocharacter F n)
    (Aubert.General.RationalPointFamily.GL.upperCocharacter_generic F n)
    (Aubert.General.RationalPointFamily.GL.upperCocharacter_strictAnti F n)).2.1 B)
  exact ⟨h.1, h.2.1, h.2.2.1⟩

omit [NumberField F] in
/-- The standard parabolic of the block index is the block upper triangular subgroup functor. -/
theorem range_p_blockIndex (B : BlockShape n) :
    SubgroupFunctor.range ((family F n).p (blockIndex F n B)) =
      GroupScheme.GeneralLinear.blockShapeParabolic B (CommRingCat.of F) :=
  (Aubert.General.RepresentedParabolic.ParabolicDatum.range_standard_p _ _
    (isConnectedReductive_generalLinear F (Fin n))
    (GroupScheme.GeneralLinear.isMaximalSplitTorus_diagonalTorus F)
    (Aubert.General.RationalPointFamily.GL.upperCocharacter_generic F n) _
    (blockIndex F n B).property).trans (blockStructure F n B).1

omit [NumberField F] in
/-- The standard Levi of the block index is the block diagonal subgroup functor. -/
theorem range_l_comp_p_blockIndex (B : BlockShape n) :
    SubgroupFunctor.range ((family F n).l (blockIndex F n B) ≫ (family F n).p (blockIndex F n B)) =
      GroupScheme.GeneralLinear.blockShapeLevi B (CommRingCat.of F) :=
  (Aubert.General.RepresentedParabolic.ParabolicDatum.range_standard_l_comp_p _ _
    (isConnectedReductive_generalLinear F (Fin n))
    (GroupScheme.GeneralLinear.isMaximalSplitTorus_diagonalTorus F)
    (Aubert.General.RationalPointFamily.GL.upperCocharacter_generic F n) _
    (blockIndex F n B).property).trans (blockStructure F n B).2.1

omit [NumberField F] in
/-- The unipotent radical of the block index is the block upper unipotent subgroup functor. -/
theorem range_iU_comp_p_blockIndex (B : BlockShape n) :
    SubgroupFunctor.range ((family F n).iU (blockIndex F n B) ≫ (family F n).p (blockIndex F n B)) =
      GroupScheme.GeneralLinear.blockShapeUnipotent B (CommRingCat.of F) :=
  (Aubert.General.RepresentedParabolic.ParabolicDatum.range_standard_r_comp_p _ _
    (isConnectedReductive_generalLinear F (Fin n))
    (GroupScheme.GeneralLinear.isMaximalSplitTorus_diagonalTorus F)
    (Aubert.General.RationalPointFamily.GL.upperCocharacter_generic F n) _
    (blockIndex F n B).property).trans (blockStructure F n B).2.2

section Points

variable {F n}

omit [NumberField F] in
/-- A point of `GL_n` over an `F`-algebra `S` lies in the standard parabolic of the block index
exactly when its matrix lies in the block upper triangular subgroup of `GL_n(S)`. -/
theorem mem_range_p_blockIndex_iff (B : BlockShape n) (S : CommAlgCat (CommRingCat.of F))
    (x : (GLG).affinePoints S) :
    x ∈ (SubgroupFunctor.range ((family F n).p (blockIndex F n B))).carrier
        ((algSpec (CommRingCat.of F)).obj (Opposite.op S)) ↔
      GroupScheme.GeneralLinear.affinePointsEquiv (Fin n) (CommRingCat.of F) S x ∈
        B.parabolic S := by
  rw [range_p_blockIndex]
  unfold GroupScheme.GeneralLinear.blockShapeParabolic
  rw [GroupScheme.GeneralLinear.mem_ofMatrixSubgroups_affinePoints_iff]
  intro A A' f g hg
  rw [← GroupScheme.GeneralLinear.blockParabolicSubgroup_blockShapeWeight] at hg ⊢
  exact GroupScheme.GeneralLinear.map_mem_blockParabolicSubgroup _ f.hom hg

omit [NumberField F] in
/-- A point of `GL_n` over an `F`-algebra `S` lies in the standard Levi of the block index
exactly when its matrix is block diagonal. -/
theorem mem_range_l_comp_p_blockIndex_iff (B : BlockShape n) (S : CommAlgCat (CommRingCat.of F))
    (x : (GLG).affinePoints S) :
    x ∈ (SubgroupFunctor.range
        ((family F n).l (blockIndex F n B) ≫ (family F n).p (blockIndex F n B))).carrier
        ((algSpec (CommRingCat.of F)).obj (Opposite.op S)) ↔
      GroupScheme.GeneralLinear.affinePointsEquiv (Fin n) (CommRingCat.of F) S x ∈
        B.leviSubgroup S := by
  rw [range_l_comp_p_blockIndex]
  unfold GroupScheme.GeneralLinear.blockShapeLevi
  rw [GroupScheme.GeneralLinear.mem_ofMatrixSubgroups_affinePoints_iff]
  intro A A' f g hg
  rw [← GroupScheme.GeneralLinear.blockLeviSubgroup_blockShapeWeight] at hg ⊢
  exact GroupScheme.GeneralLinear.map_mem_blockLeviSubgroup _ f.hom hg

omit [NumberField F] in
/-- A point of `GL_n` over an `F`-algebra `S` lies in the unipotent radical of the standard
parabolic of the block index exactly when its matrix is block upper unipotent. -/
theorem mem_range_iU_comp_p_blockIndex_iff (B : BlockShape n)
    (S : CommAlgCat (CommRingCat.of F)) (x : (GLG).affinePoints S) :
    x ∈ (SubgroupFunctor.range
        ((family F n).iU (blockIndex F n B) ≫ (family F n).p (blockIndex F n B))).carrier
        ((algSpec (CommRingCat.of F)).obj (Opposite.op S)) ↔
      GroupScheme.GeneralLinear.affinePointsEquiv (Fin n) (CommRingCat.of F) S x ∈
        B.unipotentSubgroup S := by
  rw [range_iU_comp_p_blockIndex]
  unfold GroupScheme.GeneralLinear.blockShapeUnipotent
  rw [GroupScheme.GeneralLinear.mem_ofMatrixSubgroups_affinePoints_iff]
  intro A A' f g hg
  rw [← GroupScheme.GeneralLinear.blockUnipotentSubgroup_blockShapeWeight] at hg ⊢
  exact GroupScheme.GeneralLinear.map_mem_blockUnipotentSubgroup _ f.hom hg

end Points

section Adelic

variable {F n}

/-- The adelic points of the standard parabolic of the block index are the block upper
triangular matrices of `GL_n(𝔸)`. -/
theorem mem_range_map_p_blockIndex_iff (B : BlockShape n) (x : AdelicGroupPoints F GLG) :
    x ∈ (AdelicGroupPoints.map F _ GLG ((family F n).p (blockIndex F n B))).toMonoidHom.range ↔
      GeneralLinearGroupPoints.adelicHomeomorph F n x ∈ B.parabolic (Adeles F) :=
  mem_range_p_blockIndex_iff B _ x

/-- The adelic points of the standard Levi of the block index are the block diagonal matrices
of `GL_n(𝔸)`. -/
theorem mem_range_map_l_comp_p_blockIndex_iff (B : BlockShape n) (x : AdelicGroupPoints F GLG) :
    x ∈ (AdelicGroupPoints.map F _ GLG
        ((family F n).l (blockIndex F n B) ≫ (family F n).p (blockIndex F n B))).toMonoidHom.range ↔
      GeneralLinearGroupPoints.adelicHomeomorph F n x ∈ B.leviSubgroup (Adeles F) :=
  mem_range_l_comp_p_blockIndex_iff B _ x

/-- The adelic points of the unipotent radical of the block index are the block upper unipotent
matrices of `GL_n(𝔸)`. -/
theorem mem_adelicPoints_unipotent_blockIndex_iff (B : BlockShape n)
    (x : AdelicGroupPoints F GLG) :
    x ∈ AdelicSubgroupPoints.adelicPoints F GLG (SubgroupFunctor.range
        ((family F n).iU (blockIndex F n B) ≫ (family F n).p (blockIndex F n B))) ↔
      GeneralLinearGroupPoints.adelicHomeomorph F n x ∈ B.unipotentSubgroup (Adeles F) :=
  mem_range_iU_comp_p_blockIndex_iff B _ x

end Adelic

section Rational

variable {F n}

/-- The rational points of the standard parabolic of the block index, inside the rational points
of `GL_n`, are the block upper triangular rational matrices. -/
theorem mem_parabolicRationalSubgroup_blockIndex_iff (B : BlockShape n)
    (c : AdelicGroupPoints.rationalSubgroup F GLG) :
    c ∈ AdelicGroupPoints.parabolicRationalSubgroup F ((family F n).p (blockIndex F n B)) ↔
      RankinSelbergGlobal.Unfolding.rationalSubgroupEquiv F n c ∈ B.parabolic F := by
  obtain ⟨q, hq⟩ := c.property
  have hc : RankinSelbergGlobal.Unfolding.rationalSubgroupEquiv F n c = GeneralLinearGroupPoints.rationalEquiv F n q := by
    apply AdelicGL.rational_injective F n
    rw [RankinSelbergGlobal.Unfolding.adelicEquiv_rationalSubgroupEquiv F n, ← hq]
    exact GeneralLinearGroupPoints.adelicEquiv_rational F n q
  rw [hc]
  change _ ↔ GroupScheme.GeneralLinear.affinePointsEquiv (Fin n) (CommRingCat.of F)
    (CommAlgCat.of F F) q ∈ B.parabolic F
  rw [← mem_range_p_blockIndex_iff B (CommAlgCat.of F F) q,
    AdelicGroupPoints.parabolicRationalSubgroup, Subgroup.mem_subgroupOf]
  constructor
  · rintro ⟨_, ⟨y, rfl⟩, hy⟩
    have hnat := (DFunLike.congr_fun (AdelicGroupPoints.rational_naturality F _
      ((family F n).p (blockIndex F n B))) y).symm
    change AdelicGroupPoints.map F _ GLG ((family F n).p (blockIndex F n B))
      (AdelicGroupPoints.rational F _ y) = AdelicGroupPoints.rational F GLG
        (GroupScheme.affinePointsTarget _ ((family F n).p (blockIndex F n B))
          (CommAlgCat.of F F) y) at hnat
    change AdelicGroupPoints.map F _ GLG ((family F n).p (blockIndex F n B))
      (AdelicGroupPoints.rational F _ y) = c.val at hy
    rw [hy, ← hq] at hnat
    exact ⟨y, (AdelicGroupPoints.rational_injective F GLG hnat).symm⟩
  · rintro ⟨y, hy⟩
    refine ⟨AdelicGroupPoints.rational F _ y, ⟨y, rfl⟩, ?_⟩
    have hnat := (DFunLike.congr_fun (AdelicGroupPoints.rational_naturality F _
      ((family F n).p (blockIndex F n B))) y).symm
    change AdelicGroupPoints.map F _ GLG ((family F n).p (blockIndex F n B))
      (AdelicGroupPoints.rational F _ y) = AdelicGroupPoints.rational F GLG
        (GroupScheme.affinePointsTarget _ ((family F n).p (blockIndex F n B))
          (CommAlgCat.of F F) y) at hnat
    change AdelicGroupPoints.map F _ GLG ((family F n).p (blockIndex F n B))
      (AdelicGroupPoints.rational F _ y) = c.val
    rw [hnat, ← hq]
    exact congrArg (AdelicGroupPoints.rational F GLG) hy

/-- The coset space `P(F) \ GL_n(F)` of the standard parabolic of the block index is the coset
space of the block upper triangular rational matrices. -/
def parabolicCosetsEquiv (B : BlockShape n) :
    AdelicGroupPoints.ParabolicRationalCosets F ((family F n).p (blockIndex F n B)) ≃
      Quotient (QuotientGroup.rightRel (B.parabolic F)) :=
  Quotient.congr (RankinSelbergGlobal.Unfolding.rationalSubgroupEquiv F n).toEquiv fun a b => by
    rw [QuotientGroup.rightRel_apply, QuotientGroup.rightRel_apply,
      mem_parabolicRationalSubgroup_blockIndex_iff B]
    simp only [MulEquiv.toEquiv_eq_coe, MulEquiv.coe_toEquiv, map_mul, map_inv]

end Rational

end Langlands.Global.GeneralLinearStandardFamily
