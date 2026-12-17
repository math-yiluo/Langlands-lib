import Langlands.Endoscopy.Tempered.GenericCoefficientStatement
import Langlands.Endoscopy.Generic.RegularTest
import Langlands.Representation.Whittaker.BruhatHeredityStatement

/-! # Scalar removal for a connected group after local comparison -/

noncomputable section
open scoped Classical
namespace Langlands.Endoscopy.Tempered
open MeasureTheory HarmonicAnalysis Whittaker Induction
open Langlands.Endoscopy.Generic

universe g m h j i a v x w o p k l s t

/-- All fixed inducing classes. The representative of the Weyl action is
used in the pullback of the representation by its inverse. -/
abbrev FixedClass {M : Type m} [Group M] [TopologicalSpace M] {J : Type j}
    (ρ : CharacterFamily.{m,j,v} M J) (W : M ≃* M) :=
  {b : J // Nonempty (Representation.Equiv ((ρ.rep b).comp W.symm.toMonoidHom) (ρ.rep b))}

/-- Actual normalized inductions restricted to the fixed classes. -/
abbrev fixedInduction {G : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {M : Type m} [Group M] [TopologicalSpace M] {J : Type j}
    (P : Subgroup G) (q : P →* M) (δ : SmoothCharacter ℂ P)
    (ρ : CharacterFamily.{m,j,v} M J) (W : M ≃* M) (b : FixedClass ρ W) :=
  normalizedSmoothInduced P δ ((ρ.rep b.val).comp q)

/-- The character family indexed by all copies in the splittings. -/
def occurrenceFamily {G : Type g} [Group G] [TopologicalSpace G]
    {J : Type j} {X : J → Type x} [∀ b, AddCommGroup (X b)] [∀ b, Module ℂ (X b)]
    {R : ∀ b, Representation ℂ G (X b)} (D : ∀ b, Splitting.{g,x,v,i} (R b)) :
    CharacterFamily G (Occ D) where
  V a := (D a.1).V a.2
  rep a := (D a.1).rep a.2
  adm a := (D a.1).adm a.2
  irr a := (D a.1).irr a.2

/-- Proportionality on every pair of matching tests, with the transferred
character on the left. No nonvanishing assumption on the scalar is imposed. -/
def Proportional {G : Type g} [TopologicalSpace G] {H : Type h} [TopologicalSpace H]
    (matchTest : SchwartzBruhat G → SchwartzBruhat H → Prop)
    (source : Distribution G) (stable : Distribution H) (e : ℂ) : Prop :=
  ∀ f f', matchTest f f' → stable f' = e * source f

/-- The conditional connected reduction of Appendix D.2.1. The Bruhat,
multiplicity, splitting, orbit and transfer inputs are explicit. -/
def ConnectedRemovalStatement : Prop :=
  ∀ {G : Type g} [Group G] [TopologicalSpace G] [NonarchimedeanGroup G]
    [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure]
    {M : Type m} [Group M] [TopologicalSpace M]
    (P : Subgroup G) (q : P →* M) (δ : SmoothCharacter ℂ P)
    (U : Subgroup G) (χ : U →* ℂˣ) (Uₘ : Subgroup M) (χₘ : Uₘ →* ℂˣ)
    {J : Type j} [Fintype J] (ρ : CharacterFamily.{m,j,v} M J)
    {Sₘ : Type s} (dₘ : J → Sₘ → ℂ) (W : M ≃* M),
    IsClosed (P : Set G) → IsClosed (U : Set G) →
    (∃ C : Set G, IsCompact C ∧ ∀ x : G, ∃ p : P, ∃ y ∈ C, (p : G) * y = x) →
    Jacquet.Localization.IsLimitOfCompactSubgroups U → IsOpen (χ.ker : Set U) →
    HeredityGeometry P U q δ χ Uₘ χₘ → (∀ b, IsSmooth ((ρ.rep b).comp q)) →
    (∀ b, Nontrivial (functionals Uₘ χₘ (ρ.rep b)) →
      Module.finrank ℂ (functionals Uₘ χₘ (ρ.rep b)) = 1) →
    SmoothStrong Uₘ χₘ ρ.rep dₘ →
    (∀ b, Nontrivial (functionals Uₘ χₘ (ρ.rep b)) →
      Nonempty (Representation.Equiv ((ρ.rep b).comp W.symm.toMonoidHom) (ρ.rep b))) →
    let R := fixedInduction P q δ ρ W
    ∀ (hR : ∀ b, IsAdmissible (R b))
      (T : ∀ b, (R b).IntertwiningMap (R b))
      (D : ∀ b, Splitting.{g,max g v,x,i} (R b)),
      FixesGeneric T D U χ →
      ∀ {H : Type h} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
        [T2Space H] [LocallyCompactSpace H] [TotallyDisconnectedSpace H]
        [MeasurableSpace H] [BorelSpace H] (ν : Measure H) [ν.IsHaarMeasure]
        {A : Type a} [Fintype A] (σ : CharacterFamily.{h,a,w} H A)
        (matchTest : SchwartzBruhat G → SchwartzBruhat H → Prop)
        {B : Type p} [Fintype B] (U' : B → Subgroup H) (χ' : ∀ r, U' r →* ℂˣ),
        RegularTest.{g,h,max j i,a,x,w,o,p,k,l} μ ν (occurrenceFamily D) σ
          matchTest U χ U' χ' →
        ∀ {S : Type t} [One S] (d : B → A → S → ℂ) (weight : A → ℂ),
          (∀ r b, d r b 1 = weight b) →
          (∀ r, SmoothStrong (U' r) (χ' r) σ.rep (d r)) →
          ∀ e : ℂ, Proportional matchTest (operatorSum μ R hR T) (σ.weighted ν weight) e →
          e = 1 ∧
          (∀ f f', matchTest f f' → σ.weighted ν weight f' = operatorSum μ R hR T f) ∧
          ∃ f : SchwartzBruhat G, f ≠ 0 ∧ operatorSum μ R hR T f = 1

end Langlands.Endoscopy.Tempered
