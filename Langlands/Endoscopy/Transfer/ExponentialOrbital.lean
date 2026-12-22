import Langlands.Endoscopy.Transfer.Orbital
import Langlands.Endoscopy.Weighted.LocalExponential
import Langlands.Endoscopy.Weighted.CoverIntegrability

/-! # Raw orbital integrals in exponential coordinates -/

noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory MulAction
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.Transfer.Exponential

open Langlands.GroupScheme HarmonicAnalysis SimultaneousTransfer Weighted
open scoped SimultaneousTransfer.PointInstances Weighted.RationalLie
attribute [local instance] actualDescentLieTop
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace
universe u

section Charts
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {G H J : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [IsAffineHom H.X.hom] [IsAffine H.X.left]
  [IsAffine J.X.left] [LocallyOfFiniteType H.X.hom] [LocallyOfFiniteType J.X.hom]

/-- An invariant neighborhood on which the matrix exponential is a homeomorphism. -/
structure Chart (α : G ≅ G) where
  ordinary : α = Iso.refl G
  U : Set (RationalLie.Space G)
  V : Set (rationalPoints G)
  source : IsClopen U
  target : IsClopen V
  zero : 0 ∈ U
  exp : U ≃ₜ V
  graph : ∀ x : U, IsLieExponential G x.val (exp x).val
  origin : (exp ⟨0, zero⟩).val = 1
  inv : ∀ (g : rationalPoints G) (x : U), g⁻¹ • x.val ∈ U
  conj : ∀ (g : rationalPoints G) (x : U),
    (rationalTwist α).conj g (exp x).val = (exp ⟨g⁻¹ • x.val, inv g x⟩).val

/-- Overlaps of central translates are allowed where the character is trivial. -/
structure Lift {θ : H ≅ H} {φ : J ≅ J} {E : Auxiliary θ φ} (S : Stable E)
    (L : Chart θ) where
  W : Set (rationalPoints J)
  unit : 1 ∈ W
  isOpen : IsOpen W
  image : E.project '' W = L.V
  inv : ∀ g p, p ∈ W → S.action.act g p ∈ W
  overlap : ∀ c p, p ∈ W → E.includeCenter c * p ∈ W → S.χ c = 1

end Charts

/-- Test transport for ordinary transfer at the identity, on the source and the
auxiliary target. The two quotient measures in each comparison agree after
identifying their subgroups. -/
def ExponentialOrbitalStatement : Prop :=
  (∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (G : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    (α : G ≅ G) (D : Source α) (L : Chart α), D.ω = 1 →
    ∀ f : SchwartzBruhat (rationalPoints G), ∃ t : SchwartzBruhat (RationalLie.Space G),
      Function.support t.val ⊆ L.U ∧ (∀ x : L.U, t x.val = f (L.exp x).val) ∧
      ∀ (p : Regular α) (x : L.U), (L.exp x).val = p.val →
        (rationalTwist α).centralizer p.val = stabilizer (rationalPoints G) x.val ∧
        ∀ ν : Measure (QuotientIntegration.LeftQuotient (stabilizer (rationalPoints G) x.val)),
          HEq (D.full p).ν ν →
          sourceOrbital D p f = ActionOrbital.orbitalIntegral (rationalPoints G) x.val ν t.val) ∧
  (∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (H J : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffineHom H.X.hom] [IsAffine H.X.left] [IsAffine J.X.left]
    [LocallyOfFiniteType H.X.hom] [LocallyOfFiniteType J.X.hom]
    (θ : H ≅ H) (φ : J ≅ J) (E : Auxiliary θ φ) (S : Stable E) (L : Chart θ) (B : Lift S L),
    ∀ t : SchwartzBruhat (RationalLie.Space H), ∃ f : E.testSpace S.χ,
      (∀ p, f.val p ≠ 0 → E.project p ∈ L.V) ∧
      ∀ p ∈ B.W, ∀ x : L.U, (L.exp x).val = E.project p →
        f.val p = t x.val ∧
        ∀ (hp : Nonempty (RegularModel φ p))
          (ν : Measure (QuotientIntegration.LeftQuotient (stabilizer (rationalPoints H) x.val))),
          neutralPoints (S.projection ⟨p,hp⟩).i =
            (rationalTwist θ).centralizer (E.project p) →
          HEq (S.measures ⟨p,hp⟩).ν ν →
          auxiliaryOrbital S ⟨p,hp⟩ f =
            ActionOrbital.orbitalIntegral (rationalPoints H) x.val ν t.val)

end Langlands.Endoscopy.Transfer.Exponential
