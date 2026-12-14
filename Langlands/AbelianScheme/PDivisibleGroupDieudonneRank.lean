import Langlands.AbelianScheme.PDivisibleGroup
import Langlands.AbelianScheme.FieldMultiplicationIsogenyProof
import Mathlib.LinearAlgebra.Dimension.Constructions
import Langlands.AlgebraicGeometry.Picard.PolarizedFiniteFlatRankProof
import Langlands.Geometry.FormalGroup.PDivisibleGroupTateGeometricRank
import Langlands.Geometry.FormalGroup.DieudonneIsocrystal
import Langlands.Geometry.FormalGroup.DieudonneStatement
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # Height and Dieudonné rank of an abelian scheme over an algebraically closed field -/

noncomputable section

universe u
open CategoryTheory AlgebraicGeometry
open scoped TensorProduct CategoryTheory.MonObj

namespace Langlands.AbelianScheme
open Langlands.AlgebraicGeometry.Picard GroupScheme

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000

variable {k : Type u} [Field k] [IsAlgClosed k]
    (B : AbelianScheme (Spec (CommRingCat.of k))) (p : ℕ) [Fact p.Prime]
    {g : ℕ} (hg : B.HasRelativeDimension g)

include hg in
/-- The height of the actual tower of kernels is twice the relative dimension. -/
theorem pDivisibleGroup_hasHeight : (B.pDivisibleGroup p).HasHeight (2 * g) := by
  obtain ⟨H, hH, hs⟩ := fieldSymmetricAmpleExistence k B.toGrp B.smooth B.proper
    B.geometricallyConnected
  intro n x
  have hn := pow_pos (Fact.out : p.Prime).pos n
  have hi := fieldMultiplicationIsogeny k B.toGrp B.smooth B.proper B.geometricallyConnected
    (p ^ n) hn
  let f := GroupScheme.multiplication B.toGrp ((p ^ n : ℕ) : ℤ)
  have : IsFinite f.hom.hom.left := hi.1
  have : Flat f.hom.hom.left := hi.2.1
  have hp := fieldSymmetricMultiplicationPullback k B.toGrp B.smooth B.proper
    B.geometricallyConnected H hs (p ^ n) hn
  rw [← PDivisibleGroup.finiteLevel_finrank_eq_levelRank]
  refine (Scheme.Hom.finrank_of_isPullback _ _ f.hom.hom.left _
    (GroupScheme.torsion_isPullback_scheme B.toGrp ((p ^ n : ℕ) : ℤ)) x).trans ?_
  rw [polarizedFiniteFlatRank k B.X g hg B.proper B.geometricallyConnected
    f.hom.hom hi.1 hi.2.1 H hH _ (Nat.mul_pos hn hn) hp]
  rw [← pow_two, ← pow_mul, ← pow_mul]

variable [CharP k p] [PerfectRing k p] (D : DieudonneRealization p k)
local notation "W" => WittVector p k
local notation "L" => FractionRing (WittVector p k)
local notation "M" => D.obj (B.pDivisibleGroup p)

/-- Choose coordinates on the integral realization indexed by twice the dimension. -/
def dieudonneBasis (h : B.HasRelativeDimension g) : Module.Basis (Fin (2 * g)) W (M).X :=
  Module.finBasisOfFinrankEq _ _ (D.finrank_eq_height _ _ (B.pDivisibleGroup_hasHeight p h))

include hg in
theorem dieudonneDual_finrank : Module.finrank L (Module.Dual L (M).RationalSpace) = 2 * g := by
  rw [Subspace.dual_finrank_eq]
  exact (Module.finrank_baseChange (R := L) (S := W) (M' := (M).X)).trans
    (D.finrank_eq_height _ _ (B.pDivisibleGroup_hasHeight p hg))

end Langlands.AbelianScheme
