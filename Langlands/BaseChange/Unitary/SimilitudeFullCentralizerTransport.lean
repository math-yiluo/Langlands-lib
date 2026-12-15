import Langlands.BaseChange.Unitary.SimilitudeMeasuredCentralizers

/-! # Extending centralizer measure transport by the positive diagonal -/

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

/-- Centralizer action after arbitrary scalar extension, on full adelic points. -/
def SimilitudeFullCentralizerAction {k : Type} [Field k] [NumberField k]
    {G H : GroupScheme (Spec (CommRingCat.of k))} [IsAffine G.X.left] [IsAffine H.X.left]
    (j : AdelicGroupPoints k G →* AdelicGroupPoints k H)
    (θ : AdelicGroupPoints k H →* AdelicGroupPoints k H) (l : ℕ)
    {x : AdelicGroupPoints k G} {y : AdelicGroupPoints k H}
    (e : twistedCentralizer (MonoidHom.id _) x ≃ₜ* twistedCentralizer θ y) : Prop :=
  ∀ {S : Type} [CommRing S] [Algebra k S] (f : Adeles k →ₐ[k] S),
    let m := H.affinePointMap (CommAlgCat.ofHom f)
    ∀ c : H.affinePoints (CommAlgCat.of k S),
      c⁻¹ * m (j x) * c = m (similitudeOrderedNorm θ l y) →
      ∀ a : twistedCentralizer (MonoidHom.id _) x, c⁻¹ * m (j a.val) * c = m (e a).val

/-- Extend a measured comparison on norm-one centralizers by the identity
on the common positive diagonal. -/
def SimilitudeFullCentralizerTransport : Prop :=
  ∀ (k : Type) [Field k] [NumberField k]
    (G H : GroupScheme (Spec (CommRingCat.of k))) [IsAffine G.X.left] [IsAffine H.X.left]
    [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType H.X.hom],
    let T := Gm (Spec (CommRingCat.of k))
    let A := intrinsicSubgroup k T
    let X := normOneSubgroup k G
    let Y := normOneSubgroup k H
    ∀ (i : T.toGrp ⟶ G) (i' : T.toGrp ⟶ H) (j : AdelicGroupPoints k G →* AdelicGroupPoints k H)
      (θ : AdelicGroupPoints k H →* AdelicGroupPoints k H) (β : Y →* Y) (l : ℕ),
    IsCentral i' → (∀ a, j (positivePointMap k G T i a) = positivePointMap k H T i' a) →
    ∀ (x : X) (y : Y)
      (mu : Measure (twistedCentralizer (MonoidHom.id _) x)) [mu.IsHaarMeasure]
      (nu : Measure (twistedCentralizer β y)),
    SimilitudeMeasuredTransport (G := G) (H := H) j θ l mu nu →
    ∀ (E : A × twistedCentralizer (MonoidHom.id _) x ≃ₜ* twistedCentralizer (MonoidHom.id _) x.val)
      (E' : A × twistedCentralizer β y ≃ₜ* twistedCentralizer θ y.val),
    (∀ a, (E a).val = positivePointMap k G T i a.1 * a.2.val.val) →
    (∀ a, (E' a).val = positivePointMap k H T i' a.1 * a.2.val.val) →
    ∃ e : twistedCentralizer (MonoidHom.id _) x.val ≃ₜ* twistedCentralizer θ y.val,
      Measure.map e (Measure.map E ((similitudeDiagonalHaar k).prod mu)) =
        Measure.map E' ((similitudeDiagonalHaar k).prod nu) ∧
      SimilitudeFullCentralizerAction (G := G) (H := H) j θ l e

end Langlands.BaseChange.Unitary
