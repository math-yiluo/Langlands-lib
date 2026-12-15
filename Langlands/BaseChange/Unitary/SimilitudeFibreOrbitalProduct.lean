import Langlands.BaseChange.Unitary.SimilitudePointwiseOrbitalDisintegration
import Langlands.BaseChange.Unitary.SimilitudeMeasuredCentralizers
import Langlands.TraceFormula.UnitTwistedOrbitalCoset

/-! # Orbital products on fibres of the adelic norm comparison -/

noncomputable section

set_option autoImplicit false
set_option maxRecDepth 2200
set_option quotPrecheck false

open AlgebraicGeometry CategoryTheory MeasureTheory NumberField
open _root_.Algebra
open Langlands.ClassFieldTheory.Global
open Langlands.Global Langlands.Global.AdelicFunctoriality Langlands.Global.AdelicGroupPoints
open Langlands.Global.PositiveRealTorus
open Langlands.GroupScheme Langlands.TraceFormula Langlands.TraceFormula.AdelicGroupAutomorphism
open scoped CategoryTheory.MonObj Classical CompactlySupported ENNReal NumberField TensorProduct

namespace Langlands.BaseChange.Unitary

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

set_option maxHeartbeats 4000000
open Filter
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
set_option hygiene false in local notation "T" => Gm (Spec (CommRingCat.of k))
set_option hygiene false in local notation "X₁" => normOneSubgroup k G
set_option hygiene false in local notation "Y₁" => normOneSubgroup k H
set_option hygiene false in local notation "Xv" => fun v : V => PlaceGroupPoints k G (Sum.inr v)
set_option hygiene false in local notation "C[" z "]" => twistedCentralizer (MonoidHom.id _) z
set_option hygiene false in local notation "lift[" v "]" => geometricPointMap (k := k) (F := FiniteCompletion k v) H

/-- Normalize the infinite centralizer at the ordinary reference point for
all sufficiently large retained sets. The normalization applies to every
compatible fibre, including points changed at the retained finite places. -/
def SimilitudeFibreOrbitalProduct : Prop :=
  ∀ (k : Type) [Field k] [NumberField k]
    (G : GroupScheme (Spec (CommRingCat.of k))) [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    (i : (T).toGrp ⟶ G) (_d : SimilitudeTraceNormalization k G i)
    {S : Finset V} (U : SimilitudeTensorLevel k G S)
    (A : SimilitudeLocalOrbitalMeasures (MonoidHom.id X₁) Measure.haar)
    (n : ∀ v, SimilitudeLocalOrbitalMeasures (MonoidHom.id _) (U.localMeasure v)) (x : X₁),
    SimilitudeMeasuredTransport (G := G) (H := G) (MonoidHom.id _) (MonoidHom.id _) 1
      (A.centralizer x) (A.centralizer x) →
    ∃ mu : Finset V → Measure C[infinite k G x.val], (∀ R, (mu R).IsHaarMeasure) ∧
    ∀ (H : GroupScheme (Spec (CommRingCat.of k))) [IsAffine H.X.left] [LocallyOfFiniteType H.X.hom]
      (i' : (T).toGrp ⟶ H) (d' : SimilitudeTraceNormalization k H i')
      (W : SimilitudeTensorLevel k H S) (f : SimilitudeTensorTest k H W)
      (Θ : Y →* Y) (β : Y₁ →* Y₁) (θ : ∀ a, PlaceGroupPoints k H a →* PlaceGroupPoints k H a)
      (σ : I₂ →* I₂) (l : ℕ) (j : X →* Y) (J : I₁ →* I₂) (jv : ∀ v, Xv v →* Yv v),
    Continuous Θ → Continuous β → (∀ a, Continuous (θ a)) → Continuous σ →
    (∀ z, Θ (positivePointMap k H T i' z) = positivePointMap k H T i' z) →
    (∀ z, j (positivePointMap k G T i z) = positivePointMap k H T i' z) →
    (∀ z : Y₁, (β z).val = Θ z.val) →
    (∀ z a, atPlace k H a (Θ z) = θ a (atPlace k H a z)) →
    (∀ z, infinite k H (Θ z) = σ (infinite k H z)) →
    (∀ z v, q v (j z) = jv v (p v z)) → (∀ z, infinite k H (j z) = J (infinite k G z)) →
    ∀ (B : SimilitudeLocalOrbitalMeasures β Measure.haar)
      (n' : ∀ v, SimilitudeLocalOrbitalMeasures (θ (.inr v)) (W.localMeasure v)) (P : Y₁ → Prop),
    (∀ z, P z → SimilitudeMeasuredTransport (G := G) (H := H) j Θ l (A.centralizer x) (B.centralizer z)) →
    (∀ z, P z → ∀ v, ∃ (e : C[p v x.val] ≃ₜ* twistedCentralizer (θ (.inr v)) (q v z.val))
      (c : H.affinePoints (CommAlgCat.of k (AlgebraicClosure (FiniteCompletion k v)))),
      c⁻¹ * lift[v] (jv v (p v x.val)) * c = lift[v] (similitudeOrderedNorm (θ (.inr v)) l (q v z.val)) ∧
      (∀ a : C[p v x.val], c⁻¹ * lift[v] (jv v a.val) * c = lift[v] (e a).val) ∧
      Measure.map e ((n v).centralizer (p v x.val)) = (n' v).centralizer (q v z.val)) →
    ∀ y : Y₁, P y →
    (∀ᶠ v in cofinite, (∀ z ∈ W.level v, θ (.inr v) z ∈ W.level v) ∧ q v y.val ∈ W.level v ∧
      IsTwistedCosetCondition (θ (.inr v)) (q v y.val) (W.level v : Set _)) →
    ∀ᶠ R in atTop, ∀ (m : SimilitudeLocalOrbitalMeasures σ W.infiniteMeasure)
      (e : C[infinite k G x.val] ≃ₜ* twistedCentralizer σ (infinite k H y.val)) (c : I₂),
      c⁻¹ * J (infinite k G x.val) * c = similitudeOrderedNorm σ l (infinite k H y.val) →
      (∀ a : C[infinite k G x.val], c⁻¹ * J a.val * c = (e a).val) →
      Measure.map e (mu R) = m.centralizer (infinite k H y.val) →
      SimilitudeOrbitalProduct P y (B.value (similitudeCentralAverage k H i' d' f.global))
        (fun v => (n' v).value (f.atFinite v)) R
        (m.value (fun z => ∫ r, f.arch (infinite k H (positivePointMap k H T i' r) * z)
          ∂similitudeDiagonalHaar k) (infinite k H y.val))

end Langlands.BaseChange.Unitary
