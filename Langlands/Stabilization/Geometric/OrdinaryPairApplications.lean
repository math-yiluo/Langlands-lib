import Langlands.Stabilization.Geometric.OrdinaryPairClasses
import Langlands.Stabilization.Geometric.OrdinaryTraceInduction

/-! # The two applications of Levi pair classes in the ordinary expansions -/

noncomputable section

open Langlands.Global Function
open scoped Classical

namespace Langlands.Stabilization.Geometric

namespace LeviExtensionSum

/-- The coefficient problem, basis domain and local value before summation. -/
structure StableTest (F : Type) [Field F] [NumberField F] where
  B : CoefficientCase.{0,0,0,0} F
  domain : Set B.D.ΔE
  value : ↥domain → ℂ

variable {F : Type} [Field F] [NumberField F]

def StableTest.term (J : StableTest F) (k : GeometricRange) (d : ↥J.domain) : ℂ :=
  J.B.C.residualCoordinates k d.val.1 d.val.2 * J.value d

variable {E : Type} {P : LeviExtensionSum.{0,0,0,0} E} {ι : E → ℂ}
    {A B : OrdinaryFamily F}

/-- Identify the source problem and test with the given Levi data. On the
extension side use the coordinates of the second ordinary solution. -/
def OrdinaryOrbits.Realizes (O : P.OrdinaryOrbits F ι) (U : A.Solution) (V : B.Solution)
    (k : GeometricRange) (J : P.Left → StableTest F) : Prop :=
  ∃ R, (A.system U.a).CompatibleChoices (B.system V.a) R ∧
    ∃ H : O.Rows (A.system U.a) (B.system V.a) R,
      H.Coefficients k V.b ∧ ∀ x, J x = ⟨U.problem (H.src x), H.domain x, H.value x⟩

variable {C : CoefficientCase.{0,0,0,0} F} {L : OrbitalLevis C}

def StableTest.trace (X : GeometricLeviExpansion.{0,0,0,0,0} L)
    (q : C.G.toMultipleGroup.IsQuasiSplit) (f : C.T.space) (j : L.Index) : StableTest F :=
  ⟨(L.levi j).M, (X.inner j).Δ, fun d => X.S j (.inr ⟨X.quasiSplit q j⟩) d f⟩

def StableTest.level [DecidableEq (Place F)] {S : Finset (Place F)}
    (X : L.Level S) (t : ∀ j, (L.levi j).M.T.space)
    (sM : ∀ j, (X.sub j).I.Stable → ℂ) (j : L.Index) : StableTest F :=
  let M := (L.levi j).M
  let Y := X.sub j
  ⟨⟨M.G, M.Z, M.ζ, S, Y.T, Y.D, Y.C⟩, Y.D.Δ, fun d => Y.levelStableValue (t j) (sM j) d.val⟩

end LeviExtensionSum

open LeviExtensionSum

/-- Supply `support` and `pairs` of `TraceData.Rows` and
`StableLevels.ComparisonRows` from the two ordinary solutions. -/
def OrdinaryPairApplicationsStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] [DecidableEq (Place F)]
    {A B : OrdinaryFamily F}, A.Inputs → B.Inputs →
    ∀ {U : A.Solution} (V : B.Solution) {D : U.Levels},
  (∀ {Q : Set ↥A.settings} (R : D.TraceData Q) (i : ↥Q)
    (g : ∀ e, ((A.transfers i.val).aux e).tests.space)
    (P : LeviExtensionSum.{0,0,0,0} (A.transfers i.val).reps.Index)
    (prime : ∀ e, P.Prime e ≃ (D.L (R.next i e).val).Index)
    (O : P.OrdinaryOrbits F (fun e => ((A.transfers i.val).aux e).weight)),
    (∀ e, D.InnerLevis (R.next i e).val (R.X (R.next i e))) →
    (∀ e, (R.X (R.next i e)).StableLocal) →
    let J := fun x : P.Left => StableTest.trace (R.X (R.next i x.1))
      ((A.transfers i.val).aux x.1).quasiSplit (g x.1) (prime x.1 x.2)
    O.Realizes U V .orbital J → (∀ x, (support ((J x).term .orbital)).Finite) →
    P.Supported ∧ Nonempty (P.PairClasses.{0,0,0,0,0} (fun e => ((A.transfers i.val).aux e).weight)
      (fun e j => ((R.X (R.next i e)).rows (g e) (prime e j)).evaluate
        ((R.X (R.next i e)).stableValue (g e) (prime e j))))) ∧
  ∀ (Y : D.StableLevels) (i : ↥A.settings) (S : Finset (Place F)) (h : i.val.V ⊆ S)
    (P : LeviExtensionSum.{0,0,0,0} (A.transfers i).reps.Index)
    (O : P.OrdinaryOrbits F (fun e => ((A.transfers i).aux e).weight)),
    let n := (A.system U.a).next i
    ∀ (prime : ∀ e, P.Prime e ≃ (D.L (n e)).Index)
      (t : ∀ e j, ((D.L (n e)).levi j).M.T.space),
    (∀ e, (D.X (n e) S h).StableInputs (t e) (Y.sM (n e) S h)) →
    let J := fun x : P.Left => StableTest.level (D.X (n x.1) S h)
      (t x.1) (Y.sM (n x.1) S h) (prime x.1 x.2)
    O.Realizes U V .elliptic J → (∀ x, (support ((J x).term .elliptic)).Finite) →
    P.Supported ∧ Nonempty (P.PairClasses.{0,0,0,0,0} (fun e => ((A.transfers i).aux e).weight)
      (fun e j => (D.X (n e) S h).stableSummand (t e)
        (Y.quasi _ ((A.transfers i).aux e).quasiSplit) (Y.sM (n e) S h) (prime e j)))

end Langlands.Stabilization.Geometric
