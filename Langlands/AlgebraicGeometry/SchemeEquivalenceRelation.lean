import Langlands.AlgebraicGeometry.EtaleEquivalenceRelation

/-! # Representable equivalence relations on schemes -/

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace Langlands.AlgebraicGeometry

/-- A pair of scheme morphisms presenting an equivalence relation on every
scheme of points. -/
structure SchemeEquivalenceRelation where
  U : Scheme.{u}
  R : Scheme.{u}
  t : R ⟶ U
  s : R ⟶ U
  mono_lift : Mono (prod.lift t s)
  refl : ∀ (T : Scheme.{u}) (a : T ⟶ U), ∃ r : T ⟶ R, r ≫ t = a ∧ r ≫ s = a
  symm : ∀ (T : Scheme.{u}) (r : T ⟶ R), ∃ r' : T ⟶ R, r' ≫ t = r ≫ s ∧ r' ≫ s = r ≫ t
  trans : ∀ (T : Scheme.{u}) (r r' : T ⟶ R), r ≫ s = r' ≫ t →
    ∃ r'' : T ⟶ R, r'' ≫ t = r ≫ t ∧ r'' ≫ s = r' ≫ s

/-- Related pairs are the two images of a point of the relation scheme. -/
def SchemeEquivalenceRelation.Related (E : SchemeEquivalenceRelation.{u})
    {T : Scheme.{u}} (a b : T ⟶ E.U) : Prop :=
  ∃ r : T ⟶ E.R, r ≫ E.t = a ∧ r ≫ E.s = b

/-- The scheme equivalence relation underlying an étale equivalence relation. -/
abbrev EtaleEquivalenceRelation.toSchemeEquivalenceRelation (E : EtaleEquivalenceRelation.{u}) :
    SchemeEquivalenceRelation.{u} :=
  ⟨E.U, E.R, E.t, E.s, E.mono_lift, E.refl, E.symm, E.trans⟩

instance : Coe EtaleEquivalenceRelation.{u} SchemeEquivalenceRelation.{u} :=
  ⟨EtaleEquivalenceRelation.toSchemeEquivalenceRelation⟩

end Langlands.AlgebraicGeometry
