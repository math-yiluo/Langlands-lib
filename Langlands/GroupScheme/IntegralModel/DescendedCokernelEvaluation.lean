import Langlands.GroupScheme.GaloisPointRational
import Langlands.GroupScheme.IntegralModel.LieLatticeReductionCokernel
import Langlands.GroupScheme.Lie.LinearBaseChangeNaturality
import Langlands.GroupScheme.Lie.WeightSupportGalois

/-! # Evaluating descended special-fibre cokernel maps on integral representatives -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj Pointwise

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 120000

namespace Langlands.GroupScheme

open GaloisPointComparison

section Coefficients

variable (k L : Type u) [Field k] [Field L] [Algebra k L]
    {G Q : GroupScheme (Spec (CommRingCat.of k))}
    [IsAffineHom G.X.hom] [IsAffineHom Q.X.hom]

private local instance lieConjugationBaseChangedAffine {P : GroupScheme (Spec (CommRingCat.of k))}
    [IsAffineHom P.X.hom] : IsAffineHom (baseChanged k L P).X.hom := by
  change IsAffineHom (pullback.snd P.X.hom (baseMap k L))
  infer_instance

/-- The semilinear coefficient action commutes with the differential of a
homomorphism defined over the original field. -/
theorem Lie.baseChangeGaloisEquiv_target (q : G ⟶ Q) (β : L ≃ₐ[k] L)
    (X : Additive (lieKernel (baseChanged k L G) L)) :
    let qL := (GroupScheme.baseChange (baseMap k L)).map q
    Lie.targetMapLinear qL L (Lie.baseChangeGaloisEquiv k L G β X) =
      Lie.baseChangeGaloisEquiv k L Q β (Lie.targetMapLinear qL L X) := by
  intro qL
  apply (Lie.kernelBaseChangeLinearEquiv k L Q L).injective
  rw [Lie.kernelBaseChangeLinearEquiv_target k L L q,
    Lie.baseChangeGaloisEquiv_apply, LinearEquiv.apply_symm_apply,
    Lie.baseChangeGaloisEquiv_apply, LinearEquiv.apply_symm_apply,
    Lie.kernelBaseChangeLinearEquiv_target k L L q]
  exact lieKernelTargetLinear_map q β.toAlgHom _

end Coefficients

namespace IntegralModel

section LieQuotient

variable {R K : Type u} [CommRing R] [IsDomain R] [IsLocalRing R]
    [Field K] [Algebra R K] [IsFractionRing R K]
    {G : GroupScheme (Spec (CommRingCat.of K))} [IsAffineHom G.X.hom]
    {M N : IntegralModel R K G}
    {Q : GroupScheme (Spec (CommRingCat.of (IsLocalRing.ResidueField R)))} [IsAffineHom Q.X.hom]
    (f : N.Hom M (𝟙 G)) (q : M.specialFibre ⟶ Q)
    (hN : N.IsSmooth) (hM : M.IsSmooth)
    (h : IsLocalRing.maximalIdeal R • M.lieLattice ≤ N.lieLattice)
    (hs : Function.Surjective (GenericLie.map R q))
    (he : LinearMap.ker (GenericLie.map R q) = LinearMap.range (GenericLie.map R f.specialFibreMap))

/-- The actual Lie-lattice quotient identified with the tangent space of the
given special-fibre cokernel. -/
def lieLatticeQuotientEquivCokernelLie :
    (M.lieLattice ⧸ N.lieLattice.comap M.lieLattice.subtype) ≃ₗ[R] GenericLie R Q :=
  (lieLatticeQuotientEquivSpecialFibreCokernel f hN hM h).trans
    ((Submodule.quotEquivOfEq _ _ he.symm).trans
      ((GenericLie.map R q).quotKerEquivOfSurjective hs))

/-- On representatives the Lie-lattice cokernel map is integral reduction
followed by the actual differential of the quotient. -/
theorem lieLatticeQuotientEquivCokernelLie_mk (X : M.LieModule) :
    lieLatticeQuotientEquivCokernelLie f q hN hM h hs he
      (Submodule.Quotient.mk (M.lieLatticeEquiv X)) = GenericLie.map R q (M.lieReduction X) := by
  simp only [lieLatticeQuotientEquivCokernelLie, LinearEquiv.trans_apply,
    lieLatticeQuotientEquivSpecialFibreCokernel_mk, Submodule.quotEquivOfEq_mk,
    LinearMap.quotKerEquivOfSurjective_apply_mk]

/-- The field-linear identification reads a composite differential as the
composition of the actual target maps. -/
theorem genericLie_map_equiv_comp {k : Type u} [Field k] (B : Type u)
    [CommRing B] [Algebra B k] {D H J : GroupScheme (Spec (CommRingCat.of k))}
    [IsAffineHom D.X.hom] [IsAffineHom H.X.hom] [IsAffineHom J.X.hom]
    (i : D ⟶ H) (q : H ⟶ J) (Y : GenericLie B D) :
    GenericLie.equiv B J (GenericLie.map B (i ≫ q) Y) =
      Lie.targetMapLinear q k (Lie.targetMapLinear i k (GenericLie.equiv B D Y)) := by
  rw [GenericLie.map_comp, GenericLie.map_apply, LinearEquiv.apply_symm_apply,
    GenericLie.map_apply, LinearEquiv.apply_symm_apply]

end LieQuotient

end IntegralModel
end Langlands.GroupScheme
