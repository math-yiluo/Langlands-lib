import Langlands.Endoscopy.Weighted.UnipotentPushforward
import Langlands.GroupScheme.IntegralModel.DynamicUnipotentCoordinates
import Langlands.GroupScheme.IntegralModel.LocalSmoothness

/-! # Polynomial coordinates on the unipotent radical and linear coordinates on its Lie algebra -/

set_option backward.isDefEq.respectTransparency false

noncomputable section

open _root_.CategoryTheory _root_.AlgebraicGeometry
open Langlands.AlgebraicGeometry.PointTopology
universe u

namespace Langlands.Endoscopy.Weighted.UnipotentPushforward

open scoped ValuativeRel CategoryTheory.MonObj RationalLie

/-- A linear map out of a subspace of a vector space with its module topology is continuous
for the subspace topology. -/
theorem continuous_linearMap_submodule {K V W : Type*} [Field K] [TopologicalSpace K]
    [IsTopologicalRing K] [AddCommGroup V] [Module K V] [TopologicalSpace V]
    [IsModuleTopology K V] [AddCommGroup W] [Module K W] [TopologicalSpace W]
    [IsModuleTopology K W] (p : Submodule K V) (f : p →ₗ[K] W) : Continuous f := by
  have := IsModuleTopology.toContinuousAdd K W
  obtain ⟨g, hg⟩ := LinearMap.exists_extend f
  have hcont : Continuous g := IsModuleTopology.continuous_of_linearMap g
  have hfg : (f : p → W) = g ∘ Subtype.val := by
    rw [← hg]
    rfl
  rw [hfg]
  exact hcont.comp continuous_subtype_val

/-- A linear equivalence from `Kⁿ` onto a subspace of a vector space with its module topology
is a homeomorphism for the subspace topology. -/
def continuousEquivOfSubmodule {K V : Type*} [Field K] [TopologicalSpace K]
    [IsTopologicalRing K] [AddCommGroup V] [Module K V] [TopologicalSpace V]
    [IsModuleTopology K V] {n : ℕ} (p : Submodule K V) (e : (Fin n → K) ≃ₗ[K] p) :
    (Fin n → K) ≃L[K] p :=
  haveI := IsModuleTopology.isTopologicalAddGroup K V
  { e with
    continuous_toFun := IsModuleTopology.continuous_of_linearMap e.toLinearMap
    continuous_invFun := continuous_linearMap_submodule p e.symm.toLinearMap }

@[simp] theorem continuousEquivOfSubmodule_apply {K V : Type*} [Field K] [TopologicalSpace K]
    [IsTopologicalRing K] [AddCommGroup V] [Module K V] [TopologicalSpace V]
    [IsModuleTopology K V] {n : ℕ} (p : Submodule K V) (e : (Fin n → K) ≃ₗ[K] p)
    (v : Fin n → K) : continuousEquivOfSubmodule p e v = e v := rfl

/-- A connected reductive group over a field is locally of finite type, being smooth. -/
theorem locallyOfFiniteType_of_isConnectedReductive {F : Type u} [Field F]
    {G : GroupScheme (Spec (CommRingCat.of F))} (hG : GroupScheme.IsConnectedReductive G) :
    LocallyOfFiniteType G.X.hom := by
  have := hG.smooth
  infer_instance

attribute [local instance] Langlands.Endoscopy.Weighted.unipotentPointTop
  Langlands.Endoscopy.Weighted.lieSpaceTop

section Coordinates

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [IsAffineHom G.X.hom] (M : GroupScheme.IntegralModel ↥𝒪[F] F G)
  (χ : (GroupScheme.Gm (Spec (CommRingCat.of ↥𝒪[F]))).toGrp ⟶ M.group)
  [Smooth M.group.X.hom]
  [IsAffineHom (GroupScheme.Dynamic.Affine.unipotentScheme (M.genericCocharacter χ)).X.hom]
  {n : ℕ} {y : Fin n → GroupScheme.IntegralModel.DynamicUnipotent.coordAlgebra M χ}
  (hy : Function.Bijective (MvPolynomial.aeval y :
    MvPolynomial (Fin n) (CommRingCat.of ↥𝒪[F]) →ₐ[CommRingCat.of ↥𝒪[F]]
      GroupScheme.IntegralModel.DynamicUnipotent.coordAlgebra M χ))

/-- **Linear coordinates on `𝔲`**, as a continuous linear equivalence `Fⁿ ≃ 𝔲` for the
module topology: the infinitesimal parts of the polynomial coordinates `y` of the model. -/
def lieCoordinates : (Fin n → F) ≃L[F] unipotentLie M χ :=
  haveI : IsModuleTopology F (RationalLie.Space G) := ⟨rfl⟩
  continuousEquivOfSubmodule (unipotentLie M χ)
    (GroupScheme.IntegralModel.DynamicUnipotent.unipotentLieEquiv M χ hy)

theorem lieCoordinates_apply_coe (v : Fin n → F) :
    (lieCoordinates M χ hy v : RationalLie.Space G) =
      (GroupScheme.IntegralModel.DynamicUnipotent.unipotentLieEquiv M χ hy v :
        Additive (GroupScheme.lieKernel G F)) := rfl

/-- **The integral structures match.** A point of `U_G(λ)(F)` with coordinates `v` is integral
for the model `M` exactly when the vector of `𝔲` with linear coordinates `v` lies in the integral
Lie lattice of `M`: both mean that all coordinates of `v` lie in `𝒪`. -/
theorem subgroupCoordinates_preimage_eq_lieCoordinates_preimage :
    GroupScheme.IntegralModel.DynamicUnipotent.subgroupCoordinates M χ hy ⁻¹'
        {t | (t : GroupScheme.rationalPoints G) ∈ M.integralPoints} =
      lieCoordinates M χ hy ⁻¹' {N | (N : RationalLie.Space G) ∈ RationalLie.lattice M} := by
  rw [GroupScheme.IntegralModel.DynamicUnipotent.subgroupCoordinates_preimage_integralPoints]
  ext v
  exact (GroupScheme.IntegralModel.DynamicUnipotent.unipotentLieEquiv_mem_lieLattice_iff
    M χ hy v).symm

end Coordinates

end Langlands.Endoscopy.Weighted.UnipotentPushforward
