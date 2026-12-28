import Langlands.Endoscopy.Weighted.LieUnitDiscriminant
import Langlands.Endoscopy.Weighted.HyperspecialExponential
import Langlands.GroupScheme.Lie.SmoothFibreAdjoint
import Langlands.GroupScheme.IntegralModel.LieLatticeReduction
import Langlands.GroupScheme.Lie.FieldAlgebraLie
import Langlands.GroupScheme.Lie.FiniteDimensional

/-! # Discriminant of an element of the actual hyperspecial lattice -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped ValuativeRel

namespace Langlands.Endoscopy.Weighted

open GroupScheme
open scoped GroupScheme.Lie.FieldLie

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 800000

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] (M : IntegralModel ↥𝒪[F] F G)

attribute [local instance] Lie.kernelRingLie Lie.kernelRingAlgebra

/-- Reduce an integral generic vector by lifting it through the model's lattice
equivalence and reducing that lift on the special fibre. -/
def hyperspecialReduction (x : Additive (lieKernel G F)) (hx : x ∈ hyperspecialLattice M) :
    Additive (lieKernel M.specialFibre (IsLocalRing.ResidueField ↥𝒪[F])) :=
  GenericLie.equiv ↥𝒪[F] M.specialFibre
    (M.lieReduction (M.lieLatticeEquiv.symm ⟨(GenericLie.equiv ↥𝒪[F] G).symm x, hx⟩))

variable [LocallyOfFiniteType G.X.hom] [Smooth M.group.X.hom]

private local instance : LocallyOfFiniteType M.specialFibre.X.hom := by
  change LocallyOfFiniteType (Limits.pullback.snd M.group.X.hom (IntegralModel.residueBaseMap ↥𝒪[F]))
  infer_instance

private local instance : FiniteDimensional (IsLocalRing.ResidueField ↥𝒪[F])
    (Additive (lieKernel M.specialFibre (IsLocalRing.ResidueField ↥𝒪[F]))) :=
  Lie.finiteDimensional_lieKernel M.specialFibre

/-- The integral adjoint is a common model for the two fibre adjoints. -/
theorem model_adjointCharpolyReduction (X : M.LieModule) :
    AdjointCharpolyReduction F (GenericLie.equiv ↥𝒪[F] G (M.lieMap X))
      (GenericLie.equiv ↥𝒪[F] M.specialFibre (M.lieReduction X)) := by
  have : Module.Finite ↥𝒪[F] M.LieModule := Lie.finite_lieKernel_of_smooth M.group
  have : Module.Projective ↥𝒪[F] M.LieModule := Lie.projective_lieKernel_of_smooth M.group
  have : Module.Flat ↥𝒪[F] M.LieModule := Module.Flat.of_projective
  have : Module.Free ↥𝒪[F] M.LieModule := Module.free_of_flat_of_isLocalRing
  let e : (GroupScheme.baseChange (algebraBaseMap ↥𝒪[F] F)).obj M.group ≅ G := M.genericIso
  let e₀ := M.specialFibreAlgebraBaseIso
  exact AdjointCharpolyReduction.of_conj (LieAlgebra.ad ↥𝒪[F] M.LieModule X)
    (Lie.smoothFibreEquiv e) (Lie.smoothFibreEquiv e₀)
    (Lie.smoothFibreEquiv_conj_ad e X) (Lie.smoothFibreEquiv_conj_ad e₀ X)

/-- This applies to the prescribed generic vector and its actual reduction. -/
theorem hyperspecial_adjointCharpolyReduction (x : Additive (lieKernel G F))
    (hx : x ∈ hyperspecialLattice M) :
    AdjointCharpolyReduction F x (hyperspecialReduction M x hx) := by
  let v : M.lieLattice := ⟨(GenericLie.equiv ↥𝒪[F] G).symm x, hx⟩
  have hv : M.lieMap (M.lieLatticeEquiv.symm v) = (GenericLie.equiv ↥𝒪[F] G).symm x :=
    congrArg Subtype.val (M.lieLatticeEquiv.apply_symm_apply v)
  have h := model_adjointCharpolyReduction M (M.lieLatticeEquiv.symm v)
  rw [hv, LinearEquiv.apply_symm_apply] at h
  exact h

/-- The discriminant is a unit precisely when the special adjoint has nonzero
coefficient at the dimension of the generic Lie centralizer. -/
theorem hyperspecial_discriminantFactor_eq_one_iff (x : Additive (lieKernel G F))
    (hx : x ∈ hyperspecialLattice M) :
    lieDiscriminantFactor F x = 1 ↔
      (LieAlgebra.ad (IsLocalRing.ResidueField ↥𝒪[F]) _ (hyperspecialReduction M x hx)).charpoly.coeff
        (Module.finrank F (LinearMap.ker (LieAlgebra.ad F _ x))) ≠ 0 :=
  (hyperspecial_adjointCharpolyReduction M x hx).factor_eq_one_iff

end Langlands.Endoscopy.Weighted
