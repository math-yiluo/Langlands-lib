import Langlands.Representation.RealReductive.VoganCompactWedge
import Langlands.Representation.RealReductive.VoganCompactCochains
import Langlands.Representation.RealReductive.VoganLeviAdjunction
import Langlands.Representation.Smooth.RenardTensorHomAdjunctionProof

/-! # Projective modules representing the compact relative cochains -/

noncomputable section
set_option autoImplicit false
open scoped TensorProduct
namespace Langlands.RealReductive.VoganThetaParabolic
open Langlands.Archimedean HarishChandraPair ModuleRep
attribute [local instance 100] LieRing.ofAssociativeRing
universe u v z
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup A G}
  (Q : VoganThetaParabolic R) (τ : VoganCompactType.{u,v,0} R)
  (C : ModuleRep.{v,u,z} Q.intermediatePair) (n : ℕ)
local notation "D" => Q.compactIntermediatePair
local notation "S" => Q.compactIntermediatePair.kAlgebra.toSubmodule

/-- The degree `n` induced module for the compact relative complex. -/
abbrev compactTerm : ModuleRep.{v,u,u} Q.intermediatePair :=
  LeviInduced.moduleRep Q (Q.compactGenerators τ n)

theorem compactTerm_projective : IsProjectiveTest.{v,u,u,z} (Q.compactTerm τ n) :=
  LeviInduced.projective Q (Q.compactGenerators τ n)

/-- The generator corresponding to compact Lie algebra entries and a type vector. -/
def compactSymbol (x : Fin n → R.kAlgebra) (a : τ.module.Space) : (Q.compactTerm τ n).Space :=
  LeviInduced.generator Q (Q.compactGenerators τ n)
    (exteriorPower.ιMulti ℂ n (fun i => (S).mkQ (x i)) ⊗ₜ[ℂ] a)

/-- The universal property of a compact relative term. -/
def compactTermEquiv : (Q.compactTerm τ n).arrows C ≃ₗ[ℂ] Q.compactCochains τ C n :=
  (LeviInduced.arrowEquiv Q (Q.compactGenerators τ n) C).trans
    ((Langlands.Renard.Smooth.TensorHom.intertwinerCurry ((D).tangentExteriorAction n)
      (Q.restrictedType τ).groupAction C.groupAction).trans
        ((D).cochainsEquivTangentIntertwiners Q.compactIntermediate_compatible
          (Q.compactHom_deriv τ C) n).symm)

theorem compactTermEquiv_apply (f : (Q.compactTerm τ n).arrows C)
    (x : Fin n → R.kAlgebra) (a : τ.module.Space) :
    (Q.compactTermEquiv τ C n f).val x a = f.val (Q.compactSymbol τ n x a) := rfl

theorem compactTermEquiv_symm_apply (c : Q.compactCochains τ C n)
    (x : Fin n → R.kAlgebra) (a : τ.module.Space) :
    ((Q.compactTermEquiv τ C n).symm c).val (Q.compactSymbol τ n x a) = c.val x a := by
  rw [← compactTermEquiv_apply,LinearEquiv.apply_symm_apply]

theorem compactTerm_ext {f g : (Q.compactTerm τ n).arrows C}
    (h : ∀ (x : Fin n → R.kAlgebra) (a : τ.module.Space),
      f.val (Q.compactSymbol τ n x a) = g.val (Q.compactSymbol τ n x a)) : f = g := by
  apply (Q.compactTermEquiv τ C n).injective
  apply Subtype.ext
  ext x a
  exact h x a

end Langlands.RealReductive.VoganThetaParabolic
