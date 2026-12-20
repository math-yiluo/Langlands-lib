import Langlands.Stabilization.Coefficient.Global
import Langlands.Endoscopy.Data.SL2EllipticTorus

/-! # Dual centres for the norm-one torus in `SL₂` -/

noncomputable section

namespace Langlands.Stabilization.Coefficient

open Endoscopy.Data Endoscopy.Data.SL2EllipticTorus Multiplicative

variable {F : Type} [Field F] [NumberField F]

/-- The Galois form of the torus datum, with the nontrivial Weyl action outside `Γ_E`. -/
abbrev slTwoDatum (E : IntermediateField F (AlgebraicClosure F)) (h : Module.finrank F E = 2) :=
  letI : FiniteDimensional F E := Module.finite_of_finrank_pos (by omega)
  datum E.fixingSubgroup (E.finrank_eq_fixingSubgroup_index.symm.trans h)
    E.fixingSubgroup_isOpen

/-- Character coordinates on the two actual centres, including the quadratic action and
its normalization by the upper left diagonal entry in the adjoint realization. -/
def SL2Coordinates (E : IntermediateField F (AlgebraicClosure F)) (h : Module.finrank F E = 2)
    (A : GlobalData F (slTwoDatum E h)) : Prop :=
  A.projection = MonoidHom.id _ ∧ Subsingleton A.G.M ∧ A.H.ρ.ker = E.fixingSubgroup ∧
    ∃ e : ℤ ≃ₗ[ℤ] A.H.M, (∀ z : centreH (slTwoDatum E h),
      (A.H.eval z (ofAdd (e 1)) : ℂ) = z.val.val (0 : Fin 3) (0 : Fin 3)) ∧
      ∀ σ : Gal(AlgebraicClosure F/F), σ ∉ E.fixingSubgroup → A.H.ρ σ (e 1) = -e 1

/-- Existence of the global realization and determination of the central subgroups. -/
def SL2CentresStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] (E : IntermediateField F (AlgebraicClosure F))
    (h : Module.finrank F E = 2),
    let D := slTwoDatum E h
    (∃ A : GlobalData F D, SL2Coordinates E h A) ∧
      center (lgroup (Gal(AlgebraicClosure F/F))) = ⊥ ∧
      (∀ z : Endoscopy.Parameter.ComplexGL 3, z ∈ fixedH D ↔ z = 1 ∨ z = sElt) ∧ D.outKernel = D.dual

end Langlands.Stabilization.Coefficient
