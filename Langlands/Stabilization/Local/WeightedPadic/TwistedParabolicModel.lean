import Langlands.GroupScheme.Rational.RationalCocharacterParabolicModels

/-! # A rational parabolic model with its radical and twisted actions -/

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Local.WeightedPadic
open GroupScheme

universe u

/-- The prescribed embedding of the Levi, a radical and the action on the
radical of every automorphism fixing the defining cocharacter. -/
structure TwistedParabolicModel {F : Type u} [Field F]
    {G M : GroupScheme (Spec (CommRingCat.of F))} (i : M ⟶ G)
    (ψ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G) extends FixedLeviParabolicModel i ψ where
  U : GroupScheme (Spec (CommRingCat.of F))
  [affineU : IsAffineHom U.X.hom]
  [finiteU : LocallyOfFiniteType U.X.hom]
  r : U ⟶ P
  unipotent : LeviSubgroup.IsGeometricUnipotentRadical r
  decomposition : IsIso (subgroupMultiplication l r)
  radical_rep : (Dynamic.unipotent ψ).IsRepresentedBy (r ≫ p)
  action : ∀ σ : G ≅ G, ψ ≫ σ.hom = ψ → ∃ e : U ≅ U, e.hom ≫ r ≫ p = (r ≫ p) ≫ σ.hom

attribute [instance] TwistedParabolicModel.affineU TwistedParabolicModel.finiteU

/-- A cocharacter with the given embedded centralizer produces the scheme
maps and radical actions for twisted Levi coordinates. -/
def TwistedParabolicModelStatement : Prop :=
  ∀ {F : Type u} [Field F] {G M : GroupScheme (Spec (CommRingCat.of F))}
    (i : M ⟶ G) (ψ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G),
    IsConnectedReductive G → (Dynamic.centralizer ψ).IsRepresentedBy i →
    Nonempty (TwistedParabolicModel i ψ)

#check TwistedParabolicModelStatement

end Langlands.Stabilization.Local.WeightedPadic
