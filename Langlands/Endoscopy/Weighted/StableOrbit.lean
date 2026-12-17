import Langlands.Endoscopy.Weighted.TameOperator
import Langlands.Endoscopy.Weighted.RegularOrbit

/-! # Fixed orbits over the tame field and on its graded lines -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

open Nonstandard

variable {k F : Type*} [Field k] [Finite k] [Field F]
  [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {A : FieldFrame k F} {D : BasedDatum} {S : Set D.I}

/-- Action on scalars, restricted to the underlying additive groups. -/
def tameValues {B : TameFrame A} (σ : Gal(B.tameField/F)) :
    B.tameField →ₗ[ℤ] B.tameField :=
  σ.toAlgHom.toRingHom.toAddMonoidHom.toIntLinearMap

/-- Fixedness modulo the Levi Weyl group with unramified lattice action. -/
def ToralOrbit.Stable (ρ : Gal(AlgebraicClosure k/k) →* D.datum.Aut) (B : TameFrame A)
    (o : ToralOrbit D S B.tameField) : Prop :=
  ∀ (τ : TameOperator k) (σ : Gal(B.tameField/F)), τ.Realizes B σ →
    o.IsFixedBy (ρ τ.gamma).weightEquiv (tameValues (B := B) σ)

/-- The corresponding fixedness condition on a list of graded coefficients,
with inertia acting at the depth of each entry. -/
def LabelOrbit.Stable (ρ : Gal(AlgebraicClosure k/k) →* D.datum.Aut)
    (z : LabelOrbit D S (AlgebraicClosure k)) : Prop :=
  ∀ τ : TameOperator k, z.IsFixedBy (ρ τ.gamma).weightEquiv τ.onGrade

end Langlands.Endoscopy.Weighted
