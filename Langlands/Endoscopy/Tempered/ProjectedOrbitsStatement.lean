import Langlands.Endoscopy.Tempered.ProjectedWeakStatement
import Langlands.Endoscopy.Tempered.OrderedTests

/-! # Orbital coordinates for the independent outer averages -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Endoscopy.Tempered
open Simultaneous TablePlace HarmonicAnalysis MeasureTheory Generic.ClassicalPacket

universe u v w i g r o a x c G V f h j

/-- A target automorphism and a source automorphism transport the two
weighted lists to the same new regular parameter. -/
def Simultaneous.CovariantOrbits {L : Type g} [Group L] [TopologicalSpace L]
    [IsTopologicalGroup L] [T2Space L] [LocallyCompactSpace L] [MeasurableSpace L] [BorelSpace L]
    {K : Type j} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [T2Space K]
    [LocallyCompactSpace K] [MeasurableSpace K] [BorelSpace K]
    {μ : Measure L} [μ.IsHaarMeasure] {ν : Measure K} [ν.IsHaarMeasure] {Γ : Type G}
    (A : Γ → Orbits (smoothSpace μ)) (B : Γ → Orbits (smoothSpace ν))
    (a : L ≃ₜ* L) (b : K ≃ₜ* K) : Prop :=
  Measure.map a.symm μ = μ ∧ Measure.map b.symm ν = ν ∧
  ∀ γ, ∃ γ', Nonempty (Orbits.Coordinates a.symm (A γ) (A γ')) ∧
    Nonempty (Orbits.Coordinates b.symm (B γ) (B γ'))

/-- Realize the localized occurrence model and transport both kinds of matches
in the same charts, allowing the outer actions to move the regular classes. -/
def ProjectedOrbitsStatement : Prop :=
  ∀ (P : TablePlace.{u,v,w,i,g,r,o,a}) [LocallyCompactSpace P.H] [P.haar.IsHaarMeasure]
    {X : Type x} {N : Lifts.{x,c} X} {F : Type f} (D : Place.{x,c,G,V,f,h} N F) (k : X),
    let T := D.target k
  ∀ {H J : Type j} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H]
    [LocallyCompactSpace H] [Group J] [TopologicalSpace J] [IsTopologicalGroup J] [T2Space J]
    [LocallyCompactSpace J] [MeasurableSpace (H × J)] [BorelSpace (H × J)]
    (ν : Measure (H × J)) [ν.IsHaarMeasure]
    (β : (H × J) ≃ₜ* P.orderedPair) (c : H ≃ₜ* H) (d : J ≃ₜ* J)
    (matchTest : SchwartzBruhat P.H → SchwartzBruhat (H × J) → Prop)
    (e : D.space.G ≃ₜ* P.H) (δ : T.target.G ≃ₜ* P.orderedPair),
    Measure.map e D.space.μ = P.haar → P.OnOccurrences e (localModel D k) →
    Measure.map (δ.trans β.symm) T.target.μ = ν →
    Function.Involutive P.c → Measure.map P.c.symm P.haar = P.haar →
    (∀ ω ∈ D.space.outer, ∀ y, e (ω y) = e y ∨ e (ω y) = P.c (e y)) →
    (∀ t : SchwartzBruhat P.H, (∀ ω ∈ D.space.outer, ∀ y, t (e (ω y)) = t (e y)) →
      ∃ f, D.space.eval f = t ∘ e) →
    (∀ t : SchwartzBruhat T.target.G, ∃ p, T.target.eval p = (t : T.target.G → ℂ)) →
    (∀ t : SchwartzBruhat T.target.G, T.distribution T.target.μ t =
      P.productForm (pairExtension P.positiveGroup P.negativeGroup δ t)) →
  ∀ (A : T.Regular → Orbits (smoothSpace P.haar)) (B : T.Regular → Orbits (smoothSpace ν)),
    (∀ γ, Orbits.Coordinates e (T.transfer γ) (A γ)) →
    (∀ γ, Orbits.Coordinates (δ.trans β.symm) (T.stable γ) (B γ)) →
    (∀ f p, P.pair.Matches (P.extend f) p → ∀ γ,
      (A γ).raw f = (B γ).raw (fun x => P.productTest p (β x).val)) →
    (∀ γ, ∃ γ', Nonempty (Orbits.Coordinates P.c.symm (A γ) (A γ')) ∧
      ∀ p, (B γ').raw (fun x => P.productTest p (β x).val) =
        (B γ).raw (fun x => P.productTest p (β x).val)) →
    (∀ f s, matchTest f s → ∀ γ, (A γ).raw f = (B γ).raw s) →
  ∀ a₁ a₂ : P.H ≃ₜ* P.H,
    ((a₁ = P.c ∧ (a₂ = P.c ∨ a₂ = .refl _)) ∨ (a₁ = .refl _ ∧ a₂ = P.c)) →
    CovariantOrbits A B a₁ (productAut c (.refl _)) →
    CovariantOrbits A B a₂ (productAut (.refl _) d) →
    ∃ φ, P.SourceAt D k φ ∧ P.ProjectedAt T φ β c d matchTest 1

end Langlands.Endoscopy.Tempered
