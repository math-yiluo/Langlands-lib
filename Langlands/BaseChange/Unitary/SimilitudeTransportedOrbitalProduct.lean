import Langlands.BaseChange.Unitary.SimilitudeGlobalTests
import Langlands.TraceFormula.AdelicOrbitalSplit

/-! # Orbital products for a transported adelic centralizer measure -/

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
  (G : GroupScheme (Spec (CommRingCat.of k))) [IsAffine G.X.left]

private local instance : MeasurableSpace (InfiniteAdelicGroupPoints k G) := borel _
private local instance : BorelSpace (InfiniteAdelicGroupPoints k G) := ⟨rfl⟩

set_option quotPrecheck false
set_option hygiene false in local notation "V" => Langlands.Global.FinitePlace k
set_option hygiene false in local notation "X" => AdelicGroupPoints k G
set_option hygiene false in local notation "Y" => AdelicGroupPoints k H
set_option hygiene false in local notation "I₁" => InfiniteAdelicGroupPoints k G
set_option hygiene false in local notation "I₂" => InfiniteAdelicGroupPoints k H
set_option hygiene false in local notation "p" => fun v : V => atPlace k G (Sum.inr v)
set_option hygiene false in local notation "q" => fun v : V => atPlace k H (Sum.inr v)
set_option hygiene false in local notation "Yv" => fun v : V => PlaceGroupPoints k H (Sum.inr v)

/-- One archimedean Haar normalization at the ordinary reference point gives
an orbital product for every target with compatible transports on centralizers. -/
def SimilitudeTransportedOrbitalProduct : Prop :=
  ∀ (k : Type) [Field k] [NumberField k]
    (G : GroupScheme (Spec (CommRingCat.of k))) [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    {S : Finset V} (U : SimilitudeTensorLevel k G S) (R : Finset V), S ⊆ R →
    ∀ (x : X) (M : Measure (twistedCentralizer (MonoidHom.id X) x)) [M.IsHaarMeasure]
      (n : ∀ v, SimilitudeLocalOrbitalMeasures (MonoidHom.id _) (U.localMeasure v)),
    ∃ mu : Measure (twistedCentralizer (MonoidHom.id I₁) (infinite k G x)), mu.IsHaarMeasure ∧
    ∀ (H : GroupScheme (Spec (CommRingCat.of k))) [IsAffine H.X.left] [LocallyOfFiniteType H.X.hom]
      (W : SimilitudeTensorLevel k H S) (Θ : Y →* Y)
      (θ : ∀ i, PlaceGroupPoints k H i →* PlaceGroupPoints k H i) (σ : I₂ →* I₂),
    Continuous Θ → (∀ i, Continuous (θ i)) → Continuous σ →
    (∀ z i, atPlace k H i (Θ z) = θ i (atPlace k H i z)) →
    (∀ z, infinite k H (Θ z) = σ (infinite k H z)) →
    ∀ y : Y, (∀ a b : twistedCentralizer Θ y, a * b = b * a) →
    (∀ v ∉ R, (∀ z ∈ W.level v, θ (.inr v) z ∈ W.level v) ∧ q v y ∈ W.level v ∧
      IsTwistedCosetCondition (θ (.inr v)) (q v y) (W.level v : Set _)) →
    ∀ (m : SimilitudeLocalOrbitalMeasures σ W.infiniteMeasure)
      (n' : ∀ v, SimilitudeLocalOrbitalMeasures (θ (.inr v)) (W.localMeasure v))
      (N : Measure (twistedCentralizer Θ y)) [N.IsHaarMeasure] [N.IsMulRightInvariant]
      (ν : Measure (LeftQuotient (twistedCentralizer Θ y)))
      [(Measure.haar : Measure Y).IsMulRightInvariant],
    IsCompatible (twistedCentralizer Θ y) Measure.haar N ν →
    ∀ e : twistedCentralizer (MonoidHom.id X) x ≃ₜ* twistedCentralizer Θ y,
    Measure.map e M = N →
    (∀ v ∉ R, ∀ a : twistedCentralizer (MonoidHom.id X) x, p v a.val ∈ U.level v ↔ q v (e a).val ∈ W.level v) →
    (∃ d : twistedCentralizer (MonoidHom.id I₁) (infinite k G x) ≃ₜ*
        twistedCentralizer σ (infinite k H y),
      Measure.map d mu = m.centralizer (infinite k H y) ∧
      ∀ (a : twistedCentralizer (MonoidHom.id X) x) (b : twistedCentralizer (MonoidHom.id I₁) (infinite k G x)),
        infinite k G a.val = b.val → infinite k H (e a).val = (d b).val) →
    (∀ v ∈ R, ∃ d : twistedCentralizer (MonoidHom.id _) (p v x) ≃ₜ*
        twistedCentralizer (θ (.inr v)) (q v y),
      Measure.map d ((n v).centralizer (p v x)) = (n' v).centralizer (q v y) ∧
      ∀ (a : twistedCentralizer (MonoidHom.id X) x) (b : twistedCentralizer (MonoidHom.id _) (p v x)),
        p v a.val = b.val → q v (e a).val = (d b).val) →
    ∀ (F : I₂ → ℂ) (f : ∀ v, Yv v → ℂ),
      twistedOrbitalIntegral Θ y ν (fun z => F (infinite k H z) * (∏ v ∈ R, f v (q v z)) *
        {w : Y | ∀ v ∉ R, q v w ∈ W.level v}.indicator (fun _ => (1 : ℂ)) z) =
      m.value F (infinite k H y) * ∏ v ∈ R, (n' v).value (f v) (q v y)

end Langlands.BaseChange.Unitary
