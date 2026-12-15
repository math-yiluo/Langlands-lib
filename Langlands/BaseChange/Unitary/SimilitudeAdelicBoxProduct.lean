import Langlands.BaseChange.Unitary.SimilitudeGlobalTests
import Langlands.TraceFormula.AdelicOrbitalSplit

/-! # An orbital product with a single archimedean factor -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 2200
set_option maxHeartbeats 1000000

open AlgebraicGeometry CategoryTheory MeasureTheory
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.QuotientIntegration
open Langlands.GroupScheme Langlands.TraceFormula
open scoped CategoryTheory.MonObj

namespace Langlands.BaseChange.Unitary

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

variable (k : Type) [Field k] [NumberField k]
  (G : GroupScheme (Spec (CommRingCat.of k))) [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]

set_option hygiene false in local notation "X" => AdelicGroupPoints k G
set_option hygiene false in local notation "Y" => InfiniteAdelicGroupPoints k G
set_option hygiene false in local notation "V" => Langlands.Global.FinitePlace k
set_option hygiene false in local notation "Xv" => fun v : V => PlaceGroupPoints k G (Sum.inr v)
set_option hygiene false in local notation "π" => fun v : V => atPlace k G (Sum.inr v)

private local instance : MeasurableSpace Y := borel _
private local instance : BorelSpace Y := ⟨rfl⟩

/-- A box on the centralizer cut out by one joint real condition, conditions
at retained finite places, and level membership elsewhere. -/
def similitudeCentralizerBox {S : Finset V} (U : SimilitudeTensorLevel k G S)
    (Θ : X →* X) (x : X) (R : Finset V) (A : Set Y) (B : ∀ v, Set (Xv v)) :
    Set (twistedCentralizer Θ x) :=
  {c | infinite k G c.val ∈ A ∧ (∀ v ∈ R, π v c.val ∈ B v) ∧ ∀ v ∉ R, π v c.val ∈ U.level v}

/-- Orbital disintegration for a tensor with arbitrary archimedean factor
and with the normalized level indicator outside a finite set. -/
def SimilitudeAdelicBoxProduct (k : Type) [Field k] [NumberField k]
    (G : GroupScheme (Spec (CommRingCat.of k))) [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] : Prop :=
  ∀ {S : Finset V} (U : SimilitudeTensorLevel k G S) (R : Finset V), S ⊆ R →
    ∀ (Θ : X →* X) (θ : ∀ i, PlaceGroupPoints k G i →* PlaceGroupPoints k G i) (σ : Y →* Y),
    Continuous Θ → (∀ i, Continuous (θ i)) → Continuous σ →
    (∀ x i, atPlace k G i (Θ x) = θ i (atPlace k G i x)) →
    (∀ x, infinite k G (Θ x) = σ (infinite k G x)) →
    ∀ x : X, (∀ a b : twistedCentralizer Θ x, a * b = b * a) →
    (∀ v ∉ R, (∀ z ∈ U.level v, θ (.inr v) z ∈ U.level v) ∧ π v x ∈ U.level v ∧
      IsTwistedCosetCondition (θ (.inr v)) (π v x) (U.level v : Set _)) →
    ∀ (m : SimilitudeLocalOrbitalMeasures σ U.infiniteMeasure)
      (n : ∀ v, SimilitudeLocalOrbitalMeasures (θ (.inr v)) (U.localMeasure v))
      (M : Measure (twistedCentralizer Θ x)) [M.IsHaarMeasure] [M.IsMulRightInvariant]
      (ν : Measure (LeftQuotient (twistedCentralizer Θ x)))
      [(Measure.haar : Measure X).IsMulRightInvariant],
    IsCompatible (twistedCentralizer Θ x) Measure.haar M ν →
    ∀ (A : Set Y) (B : ∀ v, Set (Xv v)), MeasurableSet A → (∀ v ∈ R, MeasurableSet (B v)) →
    ∀ (F : Y → ℂ) (f : ∀ v, Xv v → ℂ),
    ((M (similitudeCentralizerBox k G U Θ x R A B)).toReal : ℂ) *
      twistedOrbitalIntegral Θ x ν (fun z => F (infinite k G z) * (∏ v ∈ R, f v (π v z)) *
        {w : X | ∀ v ∉ R, π v w ∈ U.level v}.indicator (fun _ => (1 : ℂ)) z) =
      (((m.centralizer (infinite k G x) (Subtype.val ⁻¹' A)).toReal : ℂ) *
        ∏ v ∈ R, (((n v).centralizer (π v x) (Subtype.val ⁻¹' B v)).toReal : ℂ)) *
        (m.value F (infinite k G x) * ∏ v ∈ R, (n v).value (f v) (π v x))

end Langlands.BaseChange.Unitary
