import Langlands.Endoscopy.Weighted.ToralCentralizers
import Langlands.Endoscopy.Weighted.ParameterRestriction

/-! # The common centralizer torus under restriction of ambient roots -/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open Langlands.Endoscopy.Nonstandard Langlands.Ngo.Nonstandard

namespace Langlands.Endoscopy.Weighted

/-- A chart at the restricted point gives a chart at the original point. At a
regular point with invertible Weyl order the latter charts identify their tori
uniquely over the ground field with the specified pullback on characters. -/
def RestrictedChartStatement {D H : BasedDatum} {Γ : Type*} [Group Γ]
    {ρ : Γ →* D.datum.Aut} {η : Γ →* H.datum.Aut} {S : Set D.I} {P : Set H.I}
    (R : ParameterRestriction ρ η S P) {F : Type*} [Field F]
    (π : (SeparableClosure F ≃ₐ[F] SeparableClosure F) →* Γ)
    (X : ToralPoint D (SeparableClosure F)) : Prop :=
  (∀ (U : CommGroupScheme (Spec (CommRingCat.of F)))
    (d : H.X ≃ₗ[ℤ] geometricCharacters U),
    ToralChart P η π (X.comp R.e.toLinearMap) d →
    ToralChart S ρ π X (R.e.symm.trans d)) ∧
  (ToralRegular X → IsUnit (Nat.card D.datum.weylGroup : SeparableClosure F) →
    ∀ (T U : CommGroupScheme (Spec (CommRingCat.of F))), IsTorus T.toGrp → IsTorus U.toGrp →
    ∀ (e : D.X ≃ₗ[ℤ] geometricCharacters T) (d : D.X ≃ₗ[ℤ] geometricCharacters U),
    ToralChart S ρ π X e → ToralChart S ρ π X d →
    ∃! f : T ≅ U, ∀ χ, (CommGroupScheme.baseChange
      (algebraBaseMap F (SeparableClosure F))).map f.hom ≫ d χ = e χ)

end Langlands.Endoscopy.Weighted
