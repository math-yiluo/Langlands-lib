import Langlands.Stabilization.Descent.DescentSimultaneous

/-! # Occurrences available before the nonstandard cost step -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3400000
set_option maxRecDepth 3500

namespace Langlands.Stabilization.Descent

open Langlands.Global GeometricCoefficients DescentSpectral DescentSimultaneous
open Spectral.AdelicTwist.Stability Nonstandard Endoscopy.Nonstandard

universe v w v' w' u r

namespace DescentCoverage

/-- The places and the occurrence, independent of a choice of expansion
in global parameters. -/
structure Occurrence (F : Type) [Field F] [NumberField F] where
  V : Finset (Place F)
  S : System.{r} F V
  j : S.I

variable {F : Type} [Field F] [NumberField F]

def Occurrence.triplet (q : Occurrence.{r} F) : Triplet F := (q.S.input q.j).X

def Occurrence.Agrees (q : Occurrence.{r} F) : Prop :=
  ∀ O, q.S.AE q.j O = (q.S.input q.j).invariant O

def occurrence (C : Host.{v,w,v',w',u,r} F) (V : Finset (FinitePlace F)) (hr : C.ram ⊆ V) :
    Occurrence.{r} F :=
  ⟨places V, (C.level V hr).C, (C.level V hr).j⟩

def Realized (H : Hosts.{v,w,v',w',u,r}) (q : Occurrence.{r} F) : Prop :=
  ∃ C ∈ H.family F, ∃ V hr, occurrence C V hr = q

/-- Only particular triplets can have exceptional product parameters. -/
def CoversParticular (H : Hosts.{v,w,v',w',u,r}) (n : ℕ) {V : Finset (Place F)}
    (S : System.{r} F V) : Prop :=
  ∀ j, (S.input j).X.Particular → (S.input j).X.dimSC ≤ n ∧ Realized H ⟨V, S, j⟩

end DescentCoverage

open DescentCoverage

/-- Supply exceptional VI.5.4 for a covered system, or cancel the maximal
correction using just the one auxiliary occurrence. -/
def DescentCoverageStatement : Prop :=
  ∀ (H : Hosts.{v,w,v',w',u,r}) (n : ℕ), H.Ready n →
  ∀ {F : Type} [Field F] [NumberField F],
    (∀ q : Occurrence.{r} F, Realized H q → BeforeCost q.triplet n → q.Agrees) ∧
    ∀ {V : Finset (Place F)},
      (∀ (S : System.{r} F V) (P : S.Parameters), CoversParticular H n S →
        P.ExceptionalVI54Statement) ∧
      ∀ {A B : Pinned F} {U : Ordinary.{r} A V} {W : Ordinary.{r} B V} (L : Auxiliary U W),
        L.rank ≤ n → Realized H ⟨V, L.system, L.index⟩ →
        (L.parameters.data L.index).CentreCompatibility →
        (∀ i, (L.parameters.data i).RationalLocalization) → L.parameters.EndoscopicLocalization →
        L.parameters.AE L.index L.z = (L.parameters.data L.index).invariant L.z ∧
        ∀ {P Q : Pins V} (C : Chart U P) (E : Chart W Q) (D : Comparison P Q),
          D.Corrected C E L → ∀ t, D.difference C E L t = 0

end Langlands.Stabilization.Descent
