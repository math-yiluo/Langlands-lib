import Langlands.Ngo.LieRegularTangent
import Langlands.Ngo.PrincipalGradingProof
import Langlands.GroupScheme.Lie.AffineBracketFunctoriality

/-! # Principal vectors and the rank of the adjoint endomorphism -/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory
open scoped TensorProduct Langlands.GroupScheme.Lie.FieldLie
open Langlands.GroupScheme Langlands.GroupScheme.ActionStabilizer

namespace Langlands.Ngo

set_option backward.isDefEq.respectTransparency false

variable {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}
  [IsAffineHom G.X.hom] (p : SplitPinning G) (hc : GoodCharacteristic k p.base)
  (b : SchemeAction G (Lie.vectorScheme G)) (hb : Lie.RepresentsAdjoint G b)
  (hlb : ∀ x, (Module.finrank ℤ (characterLattice p.torus) : WithBot ℕ∞) ≤
    topologicalKrullDim ((stabProj b).left.fiber x))
  {K : Type u} [Field K] [Algebra k K]

include hb hlb in
theorem mem_lieRegular_of_ker_ad (v : Additive (lieKernel G K))
    (hv : Module.finrank K (LinearMap.ker (LieAlgebra.ad K _ v)) ≤
      Module.finrank ℤ (characterLattice p.torus)) (t : Spec (CommRingCat.of K)) :
    (Lie.vectorPoints G K v).left t ∈ lieRegular p b := by
  let : Smooth G.X.hom := p.isConnectedReductive.smooth
  rw [← SetLike.mem_coe, lieRegular_eq_of_isOpen p b (isOpen_lieRegularSet_of_rank_le p b hlb)]
  exact le_antisymm ((stabilizerDimension_le_ker_ad b hb v t).trans (Nat.cast_le.mpr hv)) (hlb _)

include hc in
theorem finrank_ker_ad_principalPlus :
    Module.finrank k (LinearMap.ker (LieAlgebra.ad k _ (principalPlus p))) =
      Module.finrank ℤ (characterLattice p.torus) := by
  let : Smooth G.X.hom := p.isConnectedReductive.smooth
  let : FiniteDimensional k (Additive (lieKernel G k)) := Lie.finiteDimensional_lieKernel G
  exact ((principalGrading k G p hc).2.2.1.finrank_ker_raise hc.sl2_bound).trans
    (finrank_principalGrade_zero p)

include hc hb hlb in
theorem principalPlus_mem_lieRegular (t : Spec (CommRingCat.of k)) :
    (Lie.vectorPoints G k (principalPlus p)).left t ∈ lieRegular p b :=
  mem_lieRegular_of_ker_ad p b hb hlb _ (finrank_ker_ad_principalPlus p hc).le t

private theorem finrank_ker_le_of_intertwine {L : Type u} [Field L]
    {V W : Type u} [AddCommGroup V] [Module L V] [FiniteDimensional L V]
    [AddCommGroup W] [Module L W] (e : V ≃ₗ[L] W)
    (f : Module.End L V) (g : Module.End L W) (h : ∀ x, e (f x) = g (e x)) :
    Module.finrank L (LinearMap.ker g) ≤ Module.finrank L (LinearMap.ker f) := by
  have hle : (LinearMap.ker g).map e.symm.toLinearMap ≤ LinearMap.ker f := by
    rintro _ ⟨y, hy, rfl⟩
    apply LinearMap.mem_ker.mpr
    apply e.injective
    change e (f (e.symm y)) = _
    rw [h, e.apply_symm_apply, map_zero, LinearMap.mem_ker.mp hy]
  exact (e.symm.finrank_map_eq _).symm.le.trans (Submodule.finrank_mono hle)

private theorem ad_baseChange_apply [LocallyOfFiniteType G.X.hom]
    (v : Additive (lieKernel G k)) (z : K ⊗[k] Additive (lieKernel G k)) :
    Lie.kernelScalarExtension G K (((LieAlgebra.ad k _ v).baseChange K) z) =
      ⁅lieKernelMapLinear G (Algebra.ofId k K) v, Lie.kernelScalarExtension G K z⁆ := by
  induction z using TensorProduct.inductionOn with
  | add x y hx hy =>
    rw [LinearMap.map_add, (Lie.kernelScalarExtension G K).map_add,
      (Lie.kernelScalarExtension G K).map_add, lie_add, hx, hy]
  | tmul a x =>
    rw [LinearMap.baseChange_tmul, Lie.kernelScalarExtension_tmul, Lie.kernelScalarExtension_tmul,
      lie_smul]
    exact congrArg (fun y : Additive (lieKernel G K) => a • y)
      (Lie.lieKernelMapLinear_lie (G := G) (Algebra.ofId k K) v x)

private theorem ad_principalH_eq_commutator (h : IsPrincipalTriple p (principalH p) (principalMinus p)) :
    LieAlgebra.ad k _ (principalH p) =
      LieAlgebra.ad k _ (principalPlus p) * LieAlgebra.ad k _ (principalMinus p) -
      LieAlgebra.ad k _ (principalMinus p) * LieAlgebra.ad k _ (principalPlus p) := by
  apply LinearMap.ext
  intro v
  change ⁅principalH p, v⁆ = ⁅principalPlus p, ⁅principalMinus p, v⁆⁆ -
    ⁅principalMinus p, ⁅principalPlus p, v⁆⁆
  rw [← lie_lie, h.2.2.2.2.1]

include hc in
theorem finrank_ker_ad_principal_combination (a r c : K) :
    let E := LieAlgebra.ad k _ (principalPlus p)
    let F := LieAlgebra.ad k _ (principalMinus p)
    let ι := lieKernelMapLinear G (Algebra.ofId k K)
    Module.finrank K (LinearMap.ker (LieAlgebra.ad K _
        (a • ι (principalPlus p) + r • ι (principalH p) + c • ι (principalMinus p)))) ≤
      Module.finrank K (LinearMap.ker (a • E.baseChange K +
        r • (E * F - F * E).baseChange K + c • F.baseChange K)) := by
  let : Smooth G.X.hom := p.isConnectedReductive.smooth
  let : FiniteDimensional k (Additive (lieKernel G k)) := Lie.finiteDimensional_lieKernel G
  dsimp only
  rw [← ad_principalH_eq_commutator p (principalGrading k G p hc).1]
  apply finrank_ker_le_of_intertwine (Lie.kernelScalarExtension G K)
  intro x
  simp only [LinearMap.add_apply, LinearMap.smul_apply, map_add, map_smul,
    ad_baseChange_apply, LieAlgebra.ad_apply]

end Langlands.Ngo
