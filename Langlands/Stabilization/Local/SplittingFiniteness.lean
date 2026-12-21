import Langlands.Stabilization.Local.TwistedTerms
import Langlands.Stabilization.Local.WeilAbelianization
import Langlands.Stabilization.Local.CharacterFiniteness

/-! # Finiteness and separation of two-term parameters on a splitting field -/

noncomputable section

namespace Langlands.Stabilization.Local.SplittingFiniteness

open Endoscopy Endoscopy.Nonstandard DualTwist TwistedTerms WeilLocalization
open Global Global.AdelicFunctoriality Global.CompletionPadic ClassFieldTheory.Global

universe u i x y

variable {F : Type u} [Field F] [NumberField F]

/-- The finite places lying above the finite part of the exceptional set. -/
def above (K : Type u) [Field K] [NumberField K] [Algebra F K]
    (V : Finset (FinitePlace F)) : Set (FinitePlace K) :=
  Set.range fun q : Σ v : V, FinitePlacesAbove K v.val => q.2.val

variable {c : FundamentalClass.ClassFamily.{u}} {Ω : Type u} [Field Ω] [Algebra F Ω]
  {h : FundamentalClass.Restriction c} (S : WeilMapSystem c F Ω h)
  (E : FiniteGaloisIntermediateField F Ω)
  (D : BasedDatum) (θ : basedAutomorphisms D.datum D.base)
  (σ : (E ≃ₐ[F] E) →* D.datum.Aut) (hσ : ∀ g, Commute (σ g) θ.val)

/-- The central restriction condition of X.7.5 on a two-term class. -/
abbrev Parameter :=
  {z : H10 (terms D θ σ hσ) (projection S E) // ∀ w, character z w ∈ U D θ}

variable {S E D θ σ hσ}

/-- Image of the splitting character in the presentation of the dual sharp centre. -/
def sharpValue (z : Parameter S E D θ σ hσ) (w : (projection S E).ker) : Sharp D θ :=
  sharp D θ ⟨character z.val w, z.property w⟩

/-- Ramification tested by local units in idèle class coordinates. -/
def unramifiedOutside (V : Finset (FinitePlace F)) (z : Parameter S E D θ σ hσ) : Prop :=
  ∀ v ∉ above E V, ∀ t ∈ (Submonoid.ofClass (v.adicCompletionIntegers E)).units,
    ∀ w, WeilAbelianization.toClasses S E w = finiteClassInclusion E v t → sharpValue z w = 1

variable (S E D θ σ hσ)

/-- Parameters with fixed restriction of the twisting cocycle and bounded ramification. -/
def bounded (V : Finset (FinitePlace F)) (a : (projection S E).ker →* dualCentre D) :
    Set (Parameter S E D θ σ hσ) :=
  {z | (∀ w, reduced D θ (character z.val w) = (a w).val) ∧ unramifiedOutside V z}

/-- Finitely many splitting characters, detection at a second place, and reduction
of finiteness to the image of localization at one place. -/
def Statement : Prop :=
  ∀ {c : FundamentalClass.ClassFamily.{u}} {F : Type u} [Field F] [NumberField F]
    {Ω : Type u} [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω] {h : FundamentalClass.Restriction c}
    (S : WeilMapSystem c F Ω h) (E : FiniteGaloisIntermediateField F Ω)
    (D : BasedDatum.{i,x,y}) (θ : basedAutomorphisms D.datum D.base)
    (σ : (E ≃ₐ[F] E) →* D.datum.Aut) (hσ : ∀ g, Commute (σ g) θ.val)
    (V : Finset (FinitePlace F)) (a : (projection S E).ker →* dualCentre D),
    let X := bounded S E D θ σ hσ V a
    ((fun z => character z.val) '' X).Finite ∧
    ∀ p : FinitePlace F, Subsingleton (FinitePlacesAbove E p) →
      ∀ j : Weil.Local.localWeilGroup (padicField p) →ₜ* S.WeilGroup, S.IsLocalWeilMap p j →
        (∀ z z' : Parameter S E D θ σ hσ, localize j z.val = localize j z'.val →
          z = z' ∨ ∃ v ∉ above E V, ∃ t : (FiniteCompletion E v)ˣ,
            ∃ w, WeilAbelianization.toClasses S E w = finiteClassInclusion E v t ∧
              sharpValue z w ≠ sharpValue z' w) ∧
        ∀ Y ⊆ X, Y.Finite ↔ ((fun z => localize j z.val) '' Y).Finite

end Langlands.Stabilization.Local.SplittingFiniteness
