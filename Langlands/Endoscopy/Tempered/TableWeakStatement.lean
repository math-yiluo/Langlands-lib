import Langlands.Endoscopy.Tempered.InducedWeakStatement
import Langlands.Endoscopy.Tempered.TableOperatorDetectionStatement

/-! # Restricted comparison for the two packet-table distributions -/

noncomputable section
namespace Langlands.Endoscopy.Tempered
open Langlands.Endoscopy.Classification Packet MeasureTheory HarmonicAnalysis Whittaker

universe u v w i g r o a j y t l q b f h s d k m n α β γ δ

/-- The local data specifying the operator and the ordered endoscopic pair.
The ambient test is obtained from the identity component by zero extension. -/
structure TablePlace where
  W : Type u
  [grp : Group W]
  [top : TopologicalSpace W]
  K : Option (Quadratic W)
  B : PacketTable.{u,v,w,i,g,r,o} K
  D : PacketTable.Transfers.{u,v,w,i,g,r,o,a} B
  R : D.Operators
  x : Key K
  p : B.Presentation x
  z : p.Word
  c : residualGroup B x ≃ₜ* residualGroup B x

attribute [instance] TablePlace.grp TablePlace.top

namespace TablePlace
variable (P : TablePlace.{u,v,w,i,g,r,o,a})

abbrev H := residualGroup P.B P.x
abbrev extend := cosetTest P.H (P.B.group P.x).identity.isOpen 1
abbrev haar := (P.B.group P.x).haar.comap ((↑) : P.H → (P.B.group P.x).X)
abbrev pair := P.D.E P.x (P.p.component P.z)

/-- An equivariant resolution of the restricted inductions with one generic
tag, including at least one occurrence of that tag. -/
structure Detection where
  ε : (P.B.group P.x).X
  conj : ∀ h : P.H, (h : (P.B.group P.x).X) * ε = ε * (P.c h : (P.B.group P.x).X)
  preserves : MeasurePreserving P.c P.haar P.haar
  J : Type j
  [finite : Fintype J]
  [dec : DecidableEq J]
  V : J → Type y
  [add : ∀ d, AddCommGroup (V d)]
  [mod : ∀ d, Module ℂ (V d)]
  Y : ∀ d, Representation ℂ P.H (V d)
  adm : ∀ d, IsAdmissible (Y d)
  T : ∀ d, (Y d).IntertwiningMap (Y d)
  S : BlockResolution.{g,j,y,t,o,max g r} (restrictedInd P.R P.p)
    (occurrenceMap P.R P.p P.z) Y T
  U : Subgroup P.H
  χ : U →* ℂˣ
  split : ∀ d, Splitting.{g,y,l,q} (Y d)
  d₀ : J
  line : Module.finrank ℂ (functionals U χ (Y d₀)) = 1
  unique : ∀ d, d ≠ d₀ → ¬ Nontrivial (functionals U χ (Y d))
  occurs : ∃ b k, S.tag b k = some d₀
  surj : Function.Surjective (T d₀)

attribute [instance] Detection.finite Detection.dec Detection.add Detection.mod

/-- A source test for each averaged identity-component test, with its operator value. -/
def OperatorTests {F : Type f} (A : LocalPair F) (φ : SchwartzBruhat P.H → F) : Prop :=
  ∀ f, A.op (φ f) = P.R.value P.p P.z (P.extend (outerAverage P.c f))

/-- Test maps into the local comparison. Matching need only be preserved on
ordered pairs of factor tests. The two values are specified independently. -/
def Realizes {F : Type f} (A : LocalPair F) : Prop :=
  ∃ (φ : SchwartzBruhat P.H → F) (ψ : P.pair.Tests → A.target),
    P.OperatorTests A φ ∧ (∀ h, A.stable (ψ h) = P.pair.value h) ∧
    ∀ f h, P.pair.Matches (P.extend f) h → A.matchesTest (φ f) (ψ h)

/-- Weak comparison in the endoscopic clause of `Operators.ALIR`, at the
specified word, with a common nonzero scalar on the entire allowed support. -/
def Weak : Prop :=
  let s := P.p.component P.z + (P.B.P P.x).sArthur
  ∃ e : ℂ, e ≠ 0 ∧ ∀ f, P.B.S.Support (P.B.P P.x) s f →
    ∀ h, (P.D.E P.x s).Matches f h →
      (P.D.E P.x s).value h = e * P.R.value P.p P.z f

end TablePlace

/-- Conditional extraction for a tempered row and a connected word. Each
auxiliary operator at the selected global component also comes from a table. -/
def TableWeakStatement : Prop :=
  ∀ (P : TablePlace.{u,v,w,i,g,r,o,a}), P.B.Presents P.x → P.x.G.Tempered P.x.ψ →
    P.p.component P.z ∈ (P.B.P P.x).family.plus →
    P.Detection.{u,v,w,i,g,r,o,a,j,y,t,l,q} →
    ∀ {X : Type b} [Fintype X] {F : Type f}
      (C : RestrictedComparison.{b,f,h,s,d,k,m,n} X F) (x₀ : X),
      C.Summed → C.Factors → C.Transfers → P.Realizes (C.distinguished x₀) →
      (∀ v, ∃ Q : TablePlace.{u,v,w,i,g,r,o,a},
        Nonempty Q.Detection.{u,v,w,i,g,r,o,a,j,y,t,l,q} ∧
        ∃ φ, Q.OperatorTests (C.auxiliary v x₀) φ) →
      ∀ (L : LeviTests.{b,α,β,γ} X) [∀ v, Nonempty (L.Y v)]
        {Λ : Type δ} [Monoid Λ] (coord : X → (Λ →* ℂ)),
        Function.Injective coord → L.Covers coord →
        (∀ v, LinearIndependent ℂ (L.trace v)) → C.RealizesLevi L → P.Weak

end Langlands.Endoscopy.Tempered
