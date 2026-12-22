import Langlands.Endoscopy.Nonstandard.TripleTransfer

/-! # Stable sum matching, matched families and convergence for nonstandard triples

The statement `TripleTransferStatement` bundles three different assertions at each
corresponding regular pair: existence of matched normalized measure families,
absolute convergence of the orbital integrals, and equality of the stable sums.
This module separates them. -/

noncomputable section
namespace Langlands.Endoscopy.Nonstandard

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme LocalDuality Weighted
open MeasureTheory

variable {F K : Type} [Field F] [Field K] [Algebra F K] {A B : DiagramPinned F K}
variable [TopologicalSpace F] [ValuativeRel F] [IsNonarchimedeanLocalField F]

/-- Equality of the stable sums at every corresponding regular pair, for all
matched normalized measure families. Unlike `LeviTriple.Matches`, neither the
existence of matched families nor convergence is asserted. -/
def LeviTriple.SumsMatch [CharZero K] (T : LeviTriple A B) (dg : AmbientHaar A)
    (dh : AmbientHaar B) (f : LieTest A) (h : LieTest B) : Prop :=
  ∀ X, ToralRegular X → (stableToralClass A.pin X).Nonempty →
    (stableToralClass B.pin (T.lieMap X)).Nonempty →
    ∀ (D : StableFamily dg X) (E : StableFamily dh (T.lieMap X)), T.MatchedMeasures D E →
      D.sum f = E.sum h

/-- Existence of matching tests in both directions, in the sense of stable sums
only, for all nonstandard triples and all fixed ambient Haar measures. -/
def TripleSumTransferStatement : Prop :=
  ∀ {F K : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F] [Field K] [CharZero K] [Algebra F K] [IsAlgClosure F K]
    {A B : DiagramPinned F K} (T : Triple A B) (dg : AmbientHaar A) (dh : AmbientHaar B),
    (∀ f, ∃ h, T.toLeviTriple.SumsMatch dg dh f h) ∧
      (∀ h, ∃ f, T.toLeviTriple.SumsMatch dg dh f h)

/-- At every corresponding regular pair of a nonstandard triple with nonempty
rational classes, matched normalized measure families exist. -/
def TripleMatchedFamiliesStatement : Prop :=
  ∀ {F K : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F] [Field K] [CharZero K] [Algebra F K] [IsAlgClosure F K]
    {A B : DiagramPinned F K} (T : Triple A B) (dg : AmbientHaar A) (dh : AmbientHaar B)
    (X : ToralPoint A.datum K), ToralRegular X → (stableToralClass A.pin X).Nonempty →
    (stableToralClass B.pin (T.toLeviTriple.lieMap X)).Nonempty →
    ∃ (D : StableFamily dg X) (E : StableFamily dh (T.toLeviTriple.lieMap X)),
      T.toLeviTriple.MatchedMeasures D E

/-- Orbital integrals of compactly supported locally constant tests over the
rational orbits in a regular stable toral class converge absolutely. -/
def StableFamilyConvergesStatement : Prop :=
  ∀ {F K : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F] [Field K] [CharZero K] [Algebra F K] [IsAlgClosure F K]
    {A : DiagramPinned F K} (dg : AmbientHaar A) (X : ToralPoint A.datum K),
    ToralRegular X → ∀ (D : StableFamily dg X) (f : LieTest A), D.Converges f

/-- The three separated assertions together give nonstandard transfer. -/
def TripleAssemblyStatement : Prop :=
  TripleSumTransferStatement → TripleMatchedFamiliesStatement →
    StableFamilyConvergesStatement → TripleTransferStatement

end Langlands.Endoscopy.Nonstandard
