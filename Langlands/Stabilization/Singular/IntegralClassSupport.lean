import Langlands.Stabilization.Singular.AdelicClassProduct
import Langlands.Stabilization.Singular.SingularOrbitalProduct

/-! # Representatives and support at a fixed level -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.TraceFormula
open Langlands.QuotientIntegration
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Singular
open Elliptic

attribute [local instance high] leftQuotientBorel
attribute [local instance] leftQuotientBorelSpace

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false

/-- Integral conjugacy at all places outside the level for the transported class. -/
def IntegralClassCondition {F : Type} [Field F] [NumberField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} (r : SemisimpleDatum F G)
    (x : AdelicGroupPoints F G) (S : Finset (Place F))
    (U : ∀ v, Subgroup (PlaceGroupPoints F G v)) : Prop :=
  ∀ v ∉ S, atPlace F G v x ∈ U v ∧
    ∀ z ∈ U v, MatchesAt r v (ConjClasses.mk z) →
      ∃ k ∈ U v, k⁻¹ * atPlace F G v x * k = z

/-- Representatives with prescribed local components, the away coset condition
and the vanishing of every orbital integral with a different away class. -/
def IntegralClassSupportStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] (r : SemisimpleDatum F G)
    (x : AdelicGroupPoints F G) (hx : r.InClass x) (S : Finset (Place F)),
    let a : AdelicClasses F G r.geometricClass := ⟨ConjClasses.mk x, hx⟩
    (∀ y : ∀ v, ConjClasses (PlaceGroupPoints F G v) → PlaceGroupPoints F G v,
      (∀ v c, MatchesAt r v c → ConjClasses.mk (y v c) = c) →
      (∀ v ∉ S, y v (classAt a v) = atPlace F G v x) →
      ∃! s : AdelicRepresentatives F G r.geometricClass,
        ∀ b v, atPlace F G v (s b).val = y v (classAt b v)) ∧
    ∀ U : ∀ v, Subgroup (PlaceGroupPoints F G v), IntegralClassCondition r x S U →
      (∀ v ∉ S, IsTwistedCosetCondition (MonoidHom.id _) (atPlace F G v x) (U v : Set _)) ∧
      ∀ (f : ∀ v, PlaceGroupPoints F G v → ℂ) (φ : AdelicGroupPoints F G → ℂ),
        IsAdelicFactorization F S f U φ →
        ∀ (b : AdelicClasses F G r.geometricClass) (z : AdelicGroupPoints F G),
          ConjClasses.mk z = b.val →
          (∃ v ∉ S, classAt b v ≠ classAt a v) →
          twistedOrbitFunction (MonoidHom.id _) z φ = 0 ∧
          ∀ Q : Measure (LeftQuotient (twistedCentralizer (MonoidHom.id _) z)),
            orbitalIntegral z Q φ = 0

end Langlands.Stabilization.Singular
