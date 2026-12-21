import Langlands.Endoscopy.Tempered.OrderedTests
import Langlands.Endoscopy.Tempered.LocalizedWeakStatement

/-! # A local comparison on supported tests of the full group -/

noncomputable section
namespace Langlands.Endoscopy.Tempered
open Simultaneous HarmonicAnalysis MeasureTheory Langlands.Endoscopy.Classification

universe u v w i g r o a x c G V f h

namespace TablePlace
variable (P : TablePlace.{u,v,w,i,g,r,o,a})
    {X : Type x} {N : Lifts.{x,c} X} {F : Type f} (D : Place.{x,c,G,V,f,h} N F) (k : X)
    (e : D.space.G ≃ₜ* (P.B.group P.x).X) (σ : (P.B.group P.x).X ≃ₜ* (P.B.group P.x).X)

set_option maxHeartbeats 900000 in
/-- The source space uses the full local group. An allowed test realizes
the average by an inner automorphism of that group. The action on each
inclusion is specified on group elements, before integration. -/
def FullSourceAt : Prop :=
  Measure.map e D.space.μ = (P.B.group P.x).haar ∧
  (∃ ε : (P.B.group P.x).X, ∀ y, y * ε = ε * σ y) ∧
  MeasurePreserving σ (P.B.group P.x).haar (P.B.group P.x).haar ∧
  (∀ f, P.B.S.Support (P.B.P P.x) (P.p.component P.z) f →
    ∃ t, D.space.eval t = outerAverage σ f ∘ e) ∧
  ∃ (inc : ∀ b, P.occurrenceSpace b →ₗ[ℂ] (localModel D k).V)
    (proj : ∀ b, (localModel D k).V →ₗ[ℂ] P.occurrenceSpace b),
    (∑ b, inc b ∘ₗ proj b = LinearMap.id) ∧
    (∀ b y, proj b ((localModel D k).R (inc b y)) =
      (↑(P.B.C.kind (P.B.P P.x).group).index : ℂ)⁻¹ • occurrenceMap P.R P.p P.z b y) ∧
    (∀ b y z, (localModel D k).π y (inc b z) =
      inc b (P.R.ind P.p ((P.B.packet P.p.residual).toSupport b) (e y) z)) ∧
    ∀ t z (ℓ : (localModel D k).V →ₗ[ℂ] ℂ), ℓ ((localModel D k).action t z) =
      ∫ y, D.space.eval t y * ℓ ((localModel D k).π y z) ∂D.space.μ

/-- Transport the weighted source orbits and the ordered endoscopic product.
Matching is checked on the original test before conjugation averaging. -/
def FullTargetAt : Prop :=
  let T := D.target k
  ∃ (δ : T.target.G ≃ₜ* P.orderedPair)
    (A : T.Regular → Orbits (smoothSpace (P.B.group P.x).haar)),
    (∀ t : SchwartzBruhat T.target.G, ∃ q, T.target.eval q = (t : T.target.G → ℂ)) ∧
    (∀ t : SchwartzBruhat T.target.G, T.distribution T.target.μ t =
      P.productForm (pairExtension P.positiveGroup P.negativeGroup δ t)) ∧
    (∀ γ, Nonempty (Orbits.Coordinates e (T.transfer γ) (A γ))) ∧
    (∀ γ, Nonempty (Orbits.Coordinates σ.symm (A γ) (A γ))) ∧
    ∀ f, P.B.S.Support (P.B.P P.x) (P.p.component P.z) f →
      ∀ p, P.pair.Matches f p → ∀ γ,
        (A γ).raw f = (T.stable γ).raw (fun y => P.productTest p (δ y).val)

end TablePlace

/-- Realize a supported operator test, including those off the identity
component. The same source test serves for every ordered matching pair. -/
def FullLocalizationStatement : Prop :=
  ∀ (P : TablePlace.{u,v,w,i,g,r,o,a}) {X : Type x} {N : Lifts.{x,c} X} {F : Type f}
    (D : Place.{x,c,G,V,f,h} N F) (k : X)
    (e : D.space.G ≃ₜ* (P.B.group P.x).X) (σ : (P.B.group P.x).X ≃ₜ* (P.B.group P.x).X),
    P.FullSourceAt D k e σ →
    ∀ f, P.B.S.Support (P.B.P P.x) (P.p.component P.z) f →
      ∃ t, D.space.eval t = outerAverage σ f ∘ e ∧
        (D.pair k).op t = P.R.value P.p P.z f ∧
        (P.FullTargetAt D k e σ → ∀ p, P.pair.Matches f p →
          ∃ q, (D.target k).Matches t q ∧ (D.target k).value q = P.pair.value p)

end Langlands.Endoscopy.Tempered
