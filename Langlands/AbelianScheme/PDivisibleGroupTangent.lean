import Langlands.AbelianScheme.PDivisibleGroup
import Langlands.GroupScheme.Lie.KernelTargetMaps
import Langlands.GroupScheme.Lie.PointTangent

/-! # The tangent space of the first abelian p-divisible level -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

namespace Langlands.GroupScheme

open Langlands.AlgebraicGeometry.Picard

variable {k : Type u} [Field k] (p : ℕ) [CharP k p]

/-- Every dual-number point reducing to the identity is killed by the characteristic. -/
theorem lieKernel_pow_char (G : GroupScheme (Spec (CommRingCat.of k))) (x : lieKernel G k) :
    x.val ^ p = 1 := by
  let e : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ G.X := 1
  let := stalkAlgebraOver G.X.hom (e.left (IsLocalRing.closedPoint k))
  let := (rationalStalkAugmentation G.X.hom e.left (Over.w e)).toRingHom.toAlgebra
  let F : Derivation k (G.X.left.presheaf.stalk (e.left (IsLocalRing.closedPoint k))) k →+
      Additive (Lie.AffinePoints G (DualNumber k)) :=
    AddMonoidHom.mk' (fun d => Additive.ofMul (rationalStalkDerivationPoint G.X e d))
      (fun d d' => congrArg Additive.ofMul (rationalStalkDerivationPoint_add G.X d d'))
  let d := Lie.kernelStalkDerivationEquiv G x
  have hx : rationalStalkDerivationPoint G.X e d = x.val := by
    apply Over.OverMorphism.ext
    exact congrArg Subtype.val
      ((rationalStalkDerivationTangentEquiv G.X.hom e.left (Over.w e)).apply_symm_apply
        (Lie.kernelTangentEquiv G x))
  have hd : p • d = 0 := by
    rw [← Nat.cast_smul_eq_nsmul k, CharP.cast_eq_zero, zero_smul]
  have hf : p • F d = 0 := by rw [← map_nsmul, hd, map_zero]
  change (rationalStalkDerivationPoint G.X e d) ^ p = 1 at hf
  exact hx ▸ hf

/-- Inclusion of the characteristic torsion identifies its identity tangent kernel
with that of the commutative group scheme. -/
def torsionLieKernelEquiv (G : GroupScheme (Spec (CommRingCat.of k))) [IsCommMonObj G.X] :
    lieKernel (torsion G (p : ℤ)) k ≃* lieKernel G k :=
  MulEquiv.ofBijective (Lie.targetMap (torsionι G (p : ℤ)) k) ⟨by
    intro x y heq
    apply Subtype.ext
    exact (cancel_mono (torsionι G (p : ℤ)).hom.hom).mp (congrArg Subtype.val heq), by
    intro x
    have hx : x.val ^ (p : ℤ) = 1 := by
      rw [zpow_natCast]
      exact lieKernel_pow_char p G x
    obtain ⟨y, hy, _⟩ :=
      (existsUnique_torsion_lift_iff G (p : ℤ) _ x.val).mpr hx
    refine ⟨⟨y, mem_lieKernel_of_comp (torsionι G (p : ℤ)) y ?_⟩, Subtype.ext hy⟩
    rw [hy]
    exact x.property⟩

end Langlands.GroupScheme

namespace Langlands.AbelianScheme

open GroupScheme

/-- The first positive level of the abelian kernel tower has the entire
identity tangent kernel of the abelian scheme. -/
def pDivisibleGroupLevelOneLieKernelEquiv {k : Type u} [Field k] (p : ℕ) [Fact p.Prime] [CharP k p]
    (A : AbelianScheme (Spec (CommRingCat.of k))) :
    lieKernel ((A.pDivisibleGroup p).inclusions.obj 1).toGrp k ≃* lieKernel A.toGrp k := by
  change lieKernel (torsion A.toGrp ((p ^ 1 : ℕ) : ℤ)) k ≃* lieKernel A.toGrp k
  exact Eq.mpr
    (congrArg (fun r : ℕ => lieKernel (torsion A.toGrp (r : ℤ)) k ≃* lieKernel A.toGrp k)
      (pow_one p)) (torsionLieKernelEquiv p A.toGrp)

end Langlands.AbelianScheme
