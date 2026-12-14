import Langlands.Geometry.FormalGroup.DieudonneCovectorSplitReconstruction
import Langlands.Geometry.FormalGroup.DieudonneCovectorGeneralFiniteLength
import Langlands.Geometry.FormalGroup.DieudonneCovectorAffineReconstruction
import Mathlib.NumberTheory.Padics.RingHoms

/-! # Affine reconstruction for finite commutative p-groups over a closed field -/

noncomputable section

open AlgebraicGeometry CategoryTheory WithConv

namespace Langlands.DieudonneCovectors

open GroupScheme.AffineCoordinates GroupScheme.AffineHopfMorphism

universe u

section Endomorphism
variable {k : Type u} [Field k] (G : CommGroupScheme (Spec (CommRingCat.of k)))
  [IsAffine G.X.left]

local notation "A" => hopfAlgebra (CommGroupScheme.toGrp G)

/-- The pullbacks of endomorphisms form an additive map into the convolution group. -/
def coordinateEndomorphism : (G ⟶ G) →+ Additive (WithConv (A →ₐ[k] A)) :=
  AddMonoidHom.mk' (fun f => Additive.ofMul (toConv (pullback (CommGroupScheme.groupHom f)).hom.toAlgHom))
    (fun f g => congrArg Additive.ofMul (coordinatePullback_add k f g))

private theorem coordinateEndomorphism_id :
    (coordinateEndomorphism G (𝟙 G)).toMul = toConv (AlgHom.id k A) := by
  change toConv (pullback (𝟙 G.toGrp)).hom.toAlgHom = _
  rw [GroupScheme.Cartier.FiniteDual.coordinatePullback_id]
  rfl

theorem groupLike_pow_one (n : ℕ) (hn : n • 𝟙 G = 0) (u : GroupLike k A) : u.val ^ n = 1 := by
  have h := congrArg (coordinateEndomorphism G) hn
  rw [map_nsmul, map_zero] at h
  have hc : toConv (AlgHom.id k A) ^ n = 1 := by
    rw [← coordinateEndomorphism_id]
    exact congrArg Additive.toMul h
  have he (m : ℕ) : (toConv (AlgHom.id k A) ^ m) u.val = u.val ^ m := by
    induction m with
    | zero => rw [pow_zero, pow_zero, AlgHom.convOne_apply, u.isGroupLikeElem_val.counit_eq_one, map_one]
    | succ m ih =>
      rw [pow_succ, pow_succ, AlgHom.convMul_apply, u.isGroupLikeElem_val.comul_eq_tmul_self]
      exact congrArg (· * u.val) ih
  rw [← he, hc, AlgHom.convOne_apply, u.isGroupLikeElem_val.counit_eq_one, map_one]

end Endomorphism
variable (p : ℕ) [Fact p.Prime] (k : Type u) [Field k] [CharP k p] [PerfectRing k p]
attribute [local instance] coordinateCharP

omit [PerfectRing k p] in
theorem groupLike_sub_one_nilpotent (T : FinitePGroupScheme p k)
    (u : GroupLike k (hopfAlgebra T.G.toGrp)) : IsNilpotent (u.val - 1) := by
  obtain ⟨n,hn⟩ := T.killed
  refine ⟨p ^ n, ?_⟩
  change iterateFrobenius (hopfAlgebra T.G.toGrp) p n (u.val - 1) = 0
  rw [map_sub, map_one, sub_eq_zero]
  exact groupLike_pow_one T.G _ hn u

/-- Every intertwiner on the primitive covectors comes from a unique affine point
when the field is algebraically closed. -/
theorem hasAffinePointReconstruction_of_isAlgClosed [IsAlgClosed k] (T : FinitePGroupScheme p k) :
    HasAffinePointReconstruction p k T := by
  intro B _ _ _ g hf hv
  let : Module.Finite k (hopfAlgebra T.G.toGrp) := GroupScheme.Cartier.FiniteDual.hopfAlgebra_finite T.G.toGrp
  let : Coalgebra.IsCocomm k (hopfAlgebra T.G.toGrp) := hopfAlgebra_isCocomm T.G.toGrp
  exact existsUnique_of_isAlgClosed p k g hf hv
    ((ZMod.castHom (dvd_refl p) k).comp PadicInt.toZMod) (groupLike_sub_one_nilpotent p k T)
    (finiteLength_of_finitePTorsion_groupScheme p k T)

end Langlands.DieudonneCovectors
