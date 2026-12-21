import Langlands.Endoscopy.Tempered.ProjectedWeakStatement
import Langlands.Endoscopy.Tempered.OrderedTests

/-! # The packet transfer and its ordered connected product -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Endoscopy.Tempered
open Simultaneous HarmonicAnalysis MeasureTheory Generic Generic.ClassicalPacket

universe u v w i g r o a x c G V f h j b t z l

namespace TablePlace

/-- Test the given packet embedding on the two extensions by zero. -/
def chartMatches (P : TablePlace.{u,v,w,i,g,r,o,a}) {H : Type t} [Group H] [TopologicalSpace H]
    (β : H ≃ₜ* P.orderedPair) (f : SchwartzBruhat P.H) (s : SchwartzBruhat H) : Prop :=
  P.pair.transfer.matching _ _ _ P.pair.xi (P.extend f)
    (pairExtension P.positiveGroup P.negativeGroup β s)

/-- The hypotheses on the distinguished place. Only pure packet values of
one linear functional on the target are prescribed. -/
def PacketRows (P : TablePlace.{u,v,w,i,g,r,o,a}) [LocallyCompactSpace P.H] [P.haar.IsHaarMeasure]
    {X : Type x} {N : Lifts.{x,c} X} {F : Type f} (D : Place.{x,c,G,V,f,h} N F) (k : X)
    {H J : Type t} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H]
    [LocallyCompactSpace H] [Group J] [TopologicalSpace J] [IsTopologicalGroup J] [T2Space J]
    [LocallyCompactSpace J] [MeasurableSpace (H × J)] [BorelSpace (H × J)]
    (ν : Measure (H × J)) [ν.IsHaarMeasure]
    (β : (H × J) ≃ₜ* P.orderedPair) (c : H ≃ₜ* H) (d : J ≃ₜ* J) : Prop :=
  let T := D.target k
  ∃ (e : D.space.G ≃ₜ* P.H) (δ : T.target.G ≃ₜ* P.orderedPair),
    Measure.map e D.space.μ = P.haar ∧ P.OnOccurrences e (localModel D k) ∧
    Measure.map (δ.trans β.symm) T.target.μ = ν ∧
    (∀ ω ∈ D.space.outer, ∀ y, e (ω y) = e y ∨ e (ω y) = P.c (e y)) ∧
    (∀ t : SchwartzBruhat P.H, (∀ ω ∈ D.space.outer, ∀ y, t (e (ω y)) = t (e y)) →
      ∃ f, D.space.eval f = t ∘ e) ∧
    (∀ t : SchwartzBruhat T.target.G, ∃ p, T.target.eval p = (t : T.target.G → ℂ)) ∧
    (∃ L : Distribution T.target.G, (∀ t : SchwartzBruhat T.target.G, T.distribution T.target.μ t = L t) ∧
      ∀ p, L (pairRestriction P.positiveGroup P.negativeGroup δ (P.productTest p)) = P.pair.value p) ∧
    ∃ (A : T.Regular → Orbits (smoothSpace P.haar)) (B : T.Regular → Orbits (smoothSpace ν)),
      (∀ γ, Nonempty (Orbits.Coordinates e (T.transfer γ) (A γ))) ∧
      (∀ γ, Nonempty (Orbits.Coordinates (δ.trans β.symm) (T.stable γ) (B γ))) ∧
      (∀ f s, P.chartMatches β f s → ∀ γ, (A γ).raw f = (B γ).raw s) ∧
      (∀ γ, ∃ γ', Nonempty (Orbits.Coordinates P.c.symm (A γ) (A γ')) ∧
        ∀ p, (B γ').raw (fun x => P.productTest p (β x).val) =
          (B γ).raw (fun x => P.productTest p (β x).val)) ∧
      ∃ a₁ a₂ : P.H ≃ₜ* P.H,
        ((a₁ = P.c ∧ (a₂ = P.c ∨ a₂ = .refl _)) ∨ (a₁ = .refl _ ∧ a₂ = P.c)) ∧
        (∀ γ, ∃ γ', Nonempty (Orbits.Coordinates a₁.symm (A γ) (A γ')) ∧
          Nonempty (Orbits.Coordinates (productAut c (.refl _)).symm (B γ) (B γ'))) ∧
        ∀ γ, ∃ γ', Nonempty (Orbits.Coordinates a₂.symm (A γ) (A γ')) ∧
          Nonempty (Orbits.Coordinates (productAut (.refl _) d).symm (B γ) (B γ'))

end TablePlace
open TablePlace

/-- A single packet matching law and stable values on pure tests suffice in
both comparisons with the localized transfer. -/
def PacketOrbitsStatement : Prop :=
  ∀ (P : TablePlace.{u,v,w,i,g,r,o,a}) [LocallyCompactSpace P.H] [P.haar.IsHaarMeasure],
    Function.Involutive P.c → Measure.map P.c.symm P.haar = P.haar →
  ∀ {F₁ : Type} [Field F₁] [CharZero F₁] [ValuativeRel F₁] [TopologicalSpace F₁]
    [IsNonarchimedeanLocalField F₁]
    (X₁ : ClassicalPacket.{u,v,w,i,g,max g (r+1),o,j,b,t,z,l} F₁ P.B.S P.pair.split.pos.param)
    (X₂ : ClassicalPacket.{u,v,w,i,g,max g (r+1),o,j,b,t,z,l} F₁ P.B.S P.pair.split.neg.param)
    (V₁ : TableChart P.B X₁ X₁.w₀) (V₂ : TableChart P.B X₂ X₂.w₀),
    let β := factorChart P.positiveGroup P.negativeGroup V₁.β V₂.β
  ∀ {X : Type x} {N : Lifts.{x,c} X} {F : Type f} (D : Place.{x,c,G,V,f,h} N F) (k : X),
    P.PacketRows D k (X₁.μ.prod X₂.μ) β V₁.c V₂.c →
    ∀ matchTest, (∀ f s, matchTest f s → P.chartMatches β f s) →
      ∃ φ, P.SourceAt D k φ ∧ P.ProjectedAt (D.target k) φ β V₁.c V₂.c matchTest 1

end Langlands.Endoscopy.Tempered
