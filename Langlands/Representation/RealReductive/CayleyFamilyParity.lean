import Langlands.Representation.RealReductive.CayleyCorootFamily
import Langlands.Representation.RealReductive.CayleyWallConstituent

/-! # Parity on the component constituents of a coroot family -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Langlands.Archimedean Langlands.LinearLieGroup
open scoped Classical Langlands.RealReductive
namespace Langlands.RealReductive.RealReductiveGroup
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
attribute [local instance] connectedComponentNormal
open private central_action_of_eigenvector from
  Langlands.Representation.RealReductive.CayleyWallConstituent
universe u v w k
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G}
set_option maxHeartbeats 2500000

namespace RealCartanRootTriple
variable {h : LieSubalgebra ℝ R.lieAlgebra} {α : h →ₗ[ℝ] ℂ} (C : R.RealCartanRootTriple h α)
  (P : ParabolicPair R) (hP : P.splitPart = (h.toSubmodule ⊓ R.pSpace).map R.lieAlgebra.toSubmodule.subtype)

include hP in
theorem corootSign_central {c : P.zeroLeviSubgroup} (hc : (c : G) = C.corootSign) :
    c ∈ Subgroup.center P.zeroLeviSubgroup := by
  apply Subgroup.mem_center_iff.mpr
  intro m
  apply Subtype.ext
  rw [Subgroup.coe_mul, Subgroup.coe_mul, hc]
  apply C.commute_corootSign_of_adjoint
  apply Subtype.ext
  rw [R.coe_adjoint_apply, ← R.ad_apply]
  exact P.mem_leviSubgroup.mp (P.zeroLeviSubgroup_le_leviSubgroup m.property)
    _ (C.corootInSplitPart P hP).property

include hP in
/-- The eigenvalue on a single vector determines the action on the whole coefficient. -/
theorem scalar_of_corootParity (σ : HilbertRepresentation.{v,w} P.zeroLeviSubgroup)
    (hi : σ.IsIrreducible) (hu : σ.IsUnitary) (hv : C.HasCorootParityVector P σ)
    {c : P.zeroLeviSubgroup} (hc : (c : G) = C.corootSign) (z : σ.Space) :
    σ.action c z = C.corootParitySign • z := by
  obtain ⟨d,hd,he⟩ := hv
  rw [show c = d from Subtype.ext (hc.trans hd.symm)]
  exact central_action_of_eigenvector σ hi hu (C.corootSign_central P hP hd) he z
end RealCartanRootTriple

namespace CorootFamily
variable {n : ℕ} (F : R.CorootFamily n) (P : ParabolicPair R)
  (σ : HilbertRepresentation.{v,w} P.zeroLeviSubgroup)

/-- Every coroot sign acts on some nonzero vector in the inducing coefficient
by its parity scalar. -/
def HasParity : Prop := ∀ i, (F.C i).HasCorootParityVector P σ

variable (F : R.CorootFamily (n+1))
  (hP : P.splitPart = (F.h.toSubmodule ⊓ R.pSpace).map R.lieAlgebra.toSubmodule.subtype)
  (Q : ParabolicPair R) (hle : Q.splitPart ≤ P.splitPart)
  (hQ : Q.splitPart = Submodule.span ℝ ({(((F.C 0).coroot : R.lieAlgebra) : A)} : Set A))
local notation "B" => Q.zeroLeviParabolic P hle

/-- All irreducible component constituents inherit the parity tests for the
remaining coroots. -/
theorem tail_hasParity (hi : σ.IsIrreducible) (hu : σ.IsUnitary) (hv : F.HasParity P σ)
    (τ : HilbertRepresentation.{v,k} (Q.zeroLeviParabolic P hle).componentPair.zeroLeviSubgroup)
    (ht : (B).IsComponentConstituent (Q.zeroLeviParabolicCoefficient P hle σ) τ) :
    (F.tail P hP Q hle hQ).HasParity (B).componentPair τ := by
  intro i
  let s := ((F.tail P hP Q hle hQ).C i).corootSign
  obtain ⟨c,hc,-⟩ := hv i.succ
  let e := Q.zeroLeviParabolicCoefficientEquiv P hle
  have hs : ((s : Q.zeroLeviSubgroup) : G) = (c : G) :=
    (F.tail_corootSign P hP Q hle hQ i).trans hc.symm
  have hm : s ∈ (B).componentPair.zeroLeviSubgroup := by
    apply ((B).componentPair_zeroLevi s).mpr
    rw [show (s : Q.zeroLeviSubgroup) = (e.symm c : Q.zeroLeviSubgroup) from Subtype.ext hs]
    exact (e.symm c).property
  let d : (B).componentPair.zeroLeviSubgroup := ⟨s,hm⟩
  have hd : e ((B).componentZeroLeviInclusion d) = c := Subtype.ext hs
  obtain ⟨j,hj⟩ := ht.2
  let : Nontrivial τ.Space := ht.1.1
  obtain ⟨z,hz⟩ := exists_ne (0 : τ.Space)
  refine ⟨d,rfl,z,hz,?_⟩
  apply j.injective
  rw [hj, map_smul, F.tail_corootParitySign P hP Q hle hQ]
  exact (F.C i.succ).scalar_of_corootParity P hP σ hi hu (hv i.succ)
    (c := e ((B).componentZeroLeviInclusion d)) ((congrArg Subtype.val hd).trans hc) (j z)

end CorootFamily
end Langlands.RealReductive.RealReductiveGroup
