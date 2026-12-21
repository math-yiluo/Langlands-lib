import Langlands.Endoscopy.Classical.SplitBCBlockFormProof
import Langlands.Endoscopy.Classical.SplitBCJacquetCell
import Langlands.Endoscopy.CoTempered.RationalRealization
import Langlands.GroupScheme.SymplecticMatrix.Roots
import Langlands.GroupScheme.OrthogonalMatrix.TypeD
import Langlands.GroupScheme.Torus.MaximalSplitComparison
import Langlands.GroupScheme.Dynamic.UnitriangularEmbedding
import Langlands.GroupScheme.Rational.UnipotentCompactProP
import Langlands.GroupScheme.HomImageEmbedding
import Langlands.GroupScheme.Reductive.GeneralLinear

/-! # The rational symplectic chart in antidiagonal coordinates -/

noncomputable section
set_option maxHeartbeats 1200000
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical

namespace Langlands.Endoscopy.SplitBC.Symplectic
open GroupScheme SymplecticMatrix Langlands.Endoscopy.Classification
open Langlands.AlgebraicGeometry.PointTopology

universe u
variable (F : Type u) [Field F] (n : ℕ)

local notation "R" => CommRingCat.of F
local notation "𝕋" => splitTorus.commGroupScheme (Spec R) (ULift (Fin n))
local notation "𝔾" => SymplecticMatrix.groupScheme (Fin n) R
local notation "D" => SymplecticMatrix.diagonalTorus (Fin n) R
local notation "A" => GroupScheme.GeneralLinear.groupScheme (Fin (2 * n)) R

/-- A cocharacter recorded by its weights on the first half of the hyperbolic basis. -/
def weights (d : Fin n → ℤ) : cocharacterLattice 𝕋 :=
  (GroupScheme.GeneralLinear.cocharacterCoordEquiv (Fin n) F).symm d

theorem generic : IsGenericCocharacter D (weights F n (fun i => (n : ℤ) - i.val)) := by
  intro α hα
  obtain ⟨x, y, h⟩ := exists_coord_of_mem_roots hα
  have hxy : x ≠ y := by
    rintro rfl
    apply hα.1
    apply (GroupScheme.GeneralLinear.characterCoordEquiv (Fin n) F).injective
    rw [h, sub_self, map_zero]
  simp only [GroupScheme.GeneralLinear.latticePairing_coord, weights,
    LinearEquiv.apply_symm_apply, h, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib,
    OrthogonalMatrix.sum_weightCoord_mul]
  rcases x with i | i <;> rcases y with j | j <;>
    simp [OrthogonalMatrix.sgn, OrthogonalMatrix.index] at hxy ⊢ <;> omega

/-- The hyperbolic diagonal torus with exponents `n,...,1,-n,...,-1` in block order. -/
def chart : LocalGroup.RationalChart F where
  G := 𝔾
  reductive := isConnectedReductive (Fin n) F
  T := 𝕋
  i := D
  maximal := (isMaximalTorus_diagonalTorus (Fin n) F).isMaximalSplitTorus
    (isSplitTorus_diagonalTorus (Fin n) F)
  ν := weights F n (fun i => (n : ℤ) - i.val)
  generic := generic F n

/-- Change from the two-block basis of the scheme to the antidiagonal basis. -/
def order : Fin n ⊕ Fin n ≃ Fin (2 * n) :=
  Equiv.ofBijective (blockIndex .sp n) (blockIndex_sp_bijective n)

/-- The defining representation in the antidiagonal basis. -/
def embedding : 𝔾 ⟶ A :=
  inclusion (Fin n) R ≫ (GroupScheme.GeneralLinear.reindexIso (order n) R).hom

theorem closed : IsClosedSubgroup (embedding F n) := by
  let := (isConnectedReductive (Fin n) F).smooth
  let := (isConnectedReductive (Fin n) F).connectedSpace
  let := (isConnectedReductive_generalLinear F (Fin (2 * n))).smooth
  have : Mono (embedding F n).hom.hom := by
    change Mono ((inclusion (Fin n) R).hom.hom ≫
      (GroupScheme.GeneralLinear.reindexIso (order n) R).hom.hom.hom)
    infer_instance
  exact HomImage.isClosedSubgroup_of_mono _

local notation "test" => Over.mk (𝟙 (Spec R))
local notation "gl" => GroupScheme.GeneralLinear.rationalPointsEquiv (2 * n) R

/-- Reading the defining representation on the hyperbolic index pairs gives back
exactly the symplectic matrix over the base field. -/
theorem submatrix_embedding (x : test ⟶ (𝔾).X) :
    (gl (x ≫ (embedding F n).hom.hom)).val.submatrix (order n) (order n) =
      (pointsEquiv (Fin n) R test x).val.map
        (GroupScheme.GeneralLinear.globalSectionsEquiv R) := by
  change (GroupScheme.GeneralLinear.glRingEquiv (GroupScheme.GeneralLinear.globalSectionsEquiv R)
    (GroupScheme.GeneralLinear.pointsEquiv (Fin (2 * n)) R test
    (x ≫ (inclusion (Fin n) R).hom.hom ≫
      (GroupScheme.GeneralLinear.reindexIso (order n) R).hom.hom.hom))).val.submatrix _ _ = _
  rw [← Category.assoc, GroupScheme.GeneralLinear.pointsEquiv_reindexIso, pointsEquiv_inclusion]
  ext i j
  change (GroupScheme.GeneralLinear.globalSectionsEquiv R)
    ((pointsEquiv (Fin n) R test x).val ((order n).symm (order n i))
      ((order n).symm (order n j))) = _
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  rfl

variable [CharZero F]

theorem mem_range (x : test ⟶ (A).X) :
    x ∈ (SubgroupFunctor.range (embedding F n)).carrier test ↔
      gl x ∈ points .sp n F := by
  rw [SubgroupFunctor.mem_range, (blockForm F n).2.2.2.2]
  let e := GroupScheme.GeneralLinear.globalSectionsEquiv R
  change _ ↔ (gl x).val.submatrix (order n) (order n) ∈ _
  constructor
  · rintro ⟨y, rfl⟩
    rw [submatrix_embedding]
    exact SymplecticGroup.map_mem (pointsEquiv (Fin n) R test y).property e.toRingHom
  · intro h
    let z := SymplecticMatrix.map (Fin n) e.symm.toRingHom ⟨_, h⟩
    refine ⟨(pointsEquiv (Fin n) R test).symm z, ?_⟩
    apply (gl).injective
    apply Units.ext
    apply Matrix.submatrix_injective (order n).surjective (order n).surjective
    dsimp only
    rw [submatrix_embedding, MulEquiv.apply_symm_apply]
    ext i j
    exact e.apply_symm_apply _

variable [TopologicalSpace F] [IsTopologicalRing F]

/-- The rational points with their evaluation topology in the concrete matrix topology. -/
def equiv :
    letI := rationalPointTopology F (𝔾).X
    RationalPoint F (𝔾).X ≃ₜ* points .sp n F := by
  letI : IsAffine (A).X.left := GroupScheme.GeneralLinear.isAffine_groupScheme _ _
  letI := rationalPointTopology F (A).X
  letI := rationalPointTopology F (𝔾).X
  exact (rationalPointSubgroupHomeomorph F (SubgroupFunctor.range (embedding F n))
    (embedding F n) ⟨(closed F n).mono_overHom, rfl⟩ (closed F n)).trans
      (Aubert.General.GroupTransport.subgroupEquiv
        (GroupScheme.GeneralLinear.rationalPointsMatrixHomeomorph (F := F) (2 * n))
        (mem_range F n))

theorem equiv_val (x : test ⟶ (𝔾).X) :
    (equiv F n x).val = gl (x ≫ (embedding F n).hom.hom) := rfl

open scoped Langlands.PadicField.CanonicalLocalField

/-- The connected realization of the p-adic group in every symplectic rank. -/
def realization {p : ℕ} [Fact p.Prime] (K : PadicField.{u} p) (m : ℕ) :
    CoTempered.RationalRealization K.Carrier (points .sp m K.Carrier) := by
  letI := padic_charZero K
  exact ⟨chart K.Carrier m, equiv K.Carrier m⟩

end Langlands.Endoscopy.SplitBC.Symplectic
