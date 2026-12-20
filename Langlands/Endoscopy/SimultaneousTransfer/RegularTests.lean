import Langlands.Endoscopy.SimultaneousTransfer.Source
import Langlands.Endoscopy.SimultaneousTransfer.OrbitProperCriterion
import Langlands.Analysis.Local.QuotientMass
import Langlands.AlgebraicGeometry.PointTopology.RationalPointEvaluation

noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.SimultaneousTransfer

open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology
open QuotientIntegration HarmonicAnalysis
open scoped PointInstances
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

universe u

namespace Source
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] {α : G ≅ G}
  (D : Source α) (p : Regular α)

/-- The neutral quotient can have several points over `p`. Triviality on the
full centralizer controls the weight at all of them. -/
theorem positive_near
    (proper : IsProperMap (cosetOrbit (rationalTwist α) p.val (D.le p)))
    (ker : (rationalTwist α).centralizer p.val ≤ D.ω.ker) :
    ∃ V : Set (rationalPoints G), IsOpen V ∧ p.val ∈ V ∧
      ∀ g, (rationalTwist α).conj g p.val ∈ V → 0 < (D.ω g : ℂ).re := by
  let W := weightedOrbit (rationalTwist α) p.val (D.le p) D.ω (fun _ => 1)
  have val (g : rationalPoints G) : W (Quotient.mk _ g) = (D.ω g : ℂ) := by
    unfold W weightedOrbit
    rw [dite_eq_left ((D.le p).trans ker)]
    exact mul_one _
  have hc : Continuous W := by
    apply (leftQuotient_isOpenQuotientMap _).isQuotientMap.continuous_iff.mpr
    exact D.continuous.congr fun g => (val g).symm
  let bad := {q | (W q).re ≤ 0}
  have closed : IsClosed bad := isClosed_le (Complex.continuous_re.comp hc) continuous_const
  refine ⟨(cosetOrbit (rationalTwist α) p.val (D.le p) '' bad)ᶜ,
    (proper.isClosedMap bad closed).isOpen_compl, ?_, ?_⟩
  · rintro ⟨q, hq, hp⟩
    obtain ⟨g, rfl⟩ := Quotient.exists_rep q
    have hw : D.ω g = 1 := ker hp
    change (W (Quotient.mk _ g)).re ≤ 0 at hq
    rw [val, hw, Units.val_one, Complex.one_re] at hq
    exact one_pos.not_ge hq
  · intro g hg
    by_contra! h
    apply hg
    exact ⟨Quotient.mk _ g, show (W (Quotient.mk _ g)).re ≤ 0 by rw [val]; exact h, rfl⟩

end Source

/-- Independent prescription of finitely many discriminant-normalized twisted
orbital integrals by one test supported in an assigned open set. -/
def OrbitalInterpolationStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine G.X.left] [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
    {α : G ≅ G} (D : Source α) (d : D.Converges) (S : Finset (Regular α)),
    (∀ i j : ↥S, (rationalTwist α).IsConjugate ⊤ i.val.val j.val.val → i = j) →
    (∀ i : ↥S, IsProperMap (cosetOrbit (rationalTwist α) i.val.val (D.le i.val))) →
    (∀ i : ↥S, (rationalTwist α).centralizer i.val.val ≤ D.ω.ker) →
    (∀ i : ↥S, sqrtDiscriminant α i.val.val ≠ 0) →
    ∀ U : Set (rationalPoints G), IsOpen U → (∀ i : ↥S, i.val.val ∈ U) →
    ∀ b : ↥S → ℂ, ∃ f : SchwartzBruhat (rationalPoints G),
      Function.support f ⊆ U ∧ ∀ i : ↥S, D.normalized d i.val f = b i

end Langlands.Endoscopy.SimultaneousTransfer
