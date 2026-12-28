import Langlands.Stabilization.Ordinary.Local.FullPlaceConjugacy

/-! # Common multiplicative coordinates from isomorphic completions -/

open CategoryTheory Langlands.Tate Langlands.Global
open Langlands.ClassFieldTheory.Global.FundamentalClass Langlands.ClassFieldTheory.Local
open Langlands.Global.AdelicFunctoriality Langlands.Global.CompletionPadic
open scoped NumberField Langlands.Global.AdelicFunctoriality.FiniteExtension

noncomputable section

namespace Langlands.Stabilization.Ordinary.Local

universe u

/-- A finite place with full decomposition group, before choosing coordinates. -/
structure FullCompletion (F E : Type u) [Field F] [Field E]
    [NumberField F] [NumberField E] [Algebra F E] where
  v : FinitePlace F
  w : FinitePlacesAbove E v
  unique : ∀ w' : FinitePlacesAbove E v, w' = w

namespace FullCompletion

variable {F E : Type u} [Field F] [Field E] [NumberField F] [NumberField E]
    [Algebra F E] [IsGalois F E] (P Q : FullCompletion F E)

/-- The upper field isomorphism fits into a square over the rational
p-adic field and respects the identification with the global Galois group. -/
def Compatible (f : P.w.1.adicCompletion E ≃+* Q.w.1.adicCompletion E) : Prop :=
  letI : P.w.1.asIdeal.LiesOver P.v.asIdeal := P.w.2
  letI : Q.w.1.asIdeal.LiesOver Q.v.asIdeal := Q.w.2
  ∃ (e : (padicField P.v).Carrier ≃+* (padicField Q.v).Carrier)
    (h : CompatibleFieldEquivalences e f),
    FullPlace.OverPadic (padicField P.v) (padicField Q.v) e ∧
    ∀ s, decompositionHom Q.v Q.w.1 (galoisConjugacy e f h s) =
      decompositionHom P.v P.w.1 s

/-- Coordinates for the multiplicative group in a global Galois module. -/
abbrev Coordinates (M : Rep.{u} IntegralScalar.{u} (E ≃ₐ[F] E)) :=
  letI : P.w.1.asIdeal.LiesOver P.v.asIdeal := P.w.2
  Rep.res (decompositionHom P.v P.w.1) M ≅
    unitsRepresentation (padicField P.v).Carrier (P.w.1.adicCompletion E)

/-- Adjoin the multiplicative coordinates to the place. -/
def place {M : Rep.{u} IntegralScalar.{u} (E ≃ₐ[F] E)} (p : P.Coordinates M) :
    FullPlace M := ⟨P.v, P.w, P.unique, p⟩

end FullCompletion

/-- One choice of coordinates at a full place extends along every
compatible identification of completions. -/
def FullCompletionStatement : Prop :=
  ∀ (F E : Type u) [Field F] [Field E] [NumberField F] [NumberField E]
    [Algebra F E] [IsGalois F E] (P : FullCompletion F E),
    ∃ (M : Rep.{u} IntegralScalar.{u} (E ≃ₐ[F] E)) (p : P.Coordinates M),
    ∀ (Q : FullCompletion F E) (f : P.w.1.adicCompletion E ≃+* Q.w.1.adicCompletion E),
      P.Compatible Q f → ∃ q : Q.Coordinates M, (P.place p).Matches (Q.place q) ∧
        ∀ x : M, q.hom.hom x = unitsConjugacy f (p.hom.hom x)

end Langlands.Stabilization.Ordinary.Local
