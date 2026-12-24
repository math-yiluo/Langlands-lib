import Langlands.Stabilization.Local.Weighted.TransferFibres
import Langlands.Stabilization.Local.Weighted.Expansions.CentralizerReduction
import Langlands.Stabilization.Local.Weighted.Expansions.SourceFibre

/-! # The logarithmic tensors for local weighted transfer data -/

noncomputable section
open CategoryTheory AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj TensorProduct

namespace Langlands.Stabilization.Local.Weighted.Expansions

open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Endoscopy.GeometricTransfer
open Endoscopy.Weighted Endoscopy.Weighted.OrbitalGerm Endoscopy.Weighted.LogGerm
open scoped Endoscopy.SimultaneousTransfer.PointInstances

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {X M : SourceSpace F}
  {L : SourceLevi X M} {O : Set (rationalPoints M.G)}
  {e : LocalWeightedDatum M (WeilAt F)}

/-- Semisimple parameters for the support on the source Levi. -/
structure SourceParameters (M : SourceSpace F) (O : Set (rationalPoints M.G)) where
  T : Type
  [topology : TopologicalSpace T]
  [zeroDim : ZeroDimensionalSpace T]
  [hausdorff : T2Space T]
  P : OrbitParameter M.α T
  jordan : JordanParameter M.α P.value
  S : Set T
  finite : S.Finite
  reps : OrbitRepresentatives M.α O
  support : ∀ s, TwistedSemisimple M.α s → (s ∈ O ↔ P.value s ∈ S)

attribute [instance] SourceParameters.topology SourceParameters.zeroDim SourceParameters.hausdorff

def SourceParameters.p (Z : SourceParameters M O) : Filter M.tests.Index :=
  supportFilter (sourceTests M.d Z.P).index Z.S

def primedFilter {Y : StableSpace F} (D : StableFibres Y) (c : D.T) : Filter Y.tests.Index :=
  supportFilter (stableTests Y.s D.Q).index {c}

/-- Matching on the regular loci and the change of split coordinates for
the given Levi entry. The transfer on tests is that of the local datum. -/
structure LocalPull (A : AmbientTransfers X e) (D : StableFibres e.Y) (c : D.T)
    (Z : SourceParameters M O) (I : Type) [Fintype I] where
  K : Type
  [finite : Fintype K]
  nearRows : RowsNear e.pair.rows Z.p (primedFilter D c)
  detects : Detects e.Y.tests (primedFilter D c) e.pair.rows.regular
  mat : K → I → ℤ
  inj : Function.Injective (integralPull mat)
  pull : Germ (atOne F K) ℂ ≃ₗ[ℂ] Germ (atOne F I) ℂ
  eval : ∀ f, pull (germ F K f) = germ F I (f ∘ torusMap mat)

attribute [instance] LocalPull.finite

variable {A : AmbientTransfers X e} {D : StableFibres e.Y} {c : D.T}
  {Z : SourceParameters M O} {I : Type} [Fintype I]

def LocalPull.transfer (P : LocalPull A D c Z I) : CoefficientTransfer Z.p e.entry F I P.K where
  elliptic := A.elliptic
  p' := primedFilter D c
  s := diagonalRows e.Y.tests
  nearRows := P.nearRows
  detects := P.detects
  M := P.mat
  inj := P.inj
  e := P.pull
  pull := P.eval

set_option maxHeartbeats 800000 in
/-- Primed roots and smaller stable coefficients at the elliptic representatives
of the ambient family. The two restrictions use the same descent laws. -/
structure LocalCoefficient (laws : DescentLaws.{0}) (H : CentralChart L O)
    (P : LocalPull A D c Z H.I) (N : ℕ) where
  square : ∀ i, P.transfer.Commutes (L.constant laws) (A.E.entry i).entry
    ((A.levi i).restrict laws)
  S : A.E.K → Finset (P.K → ℤ)
  classMap : ∀ i J', J' ∈ classes (S i) H.n → J'.map (integralPull P.mat) ∈ classes H.S H.n
  image : ∀ i J', J' ∈ classes (S i) H.n →
    (rationalU F N (S i) H.n J').map P.pull.toLinearMap ≤
      rationalU F N H.S H.n (J'.map (integralPull P.mat))
  smaller : ∀ i J', J' ∈ classes (S i) H.n →
    stableFibre (primedFilter D c) (diagonalRows e.Y.tests) →ₗ[ℂ]
    rationalU F N (S i) H.n J' ⊗[ℂ] (stableFibre (primedFilter D c) (diagonalRows e.Y.tests) ⧸
      stableAnn (primedFilter D c) (diagonalRows e.Y.tests) ((A.levi i).restrict laws))

variable {laws : DescentLaws.{0}} {H : CentralChart L O} {P : LocalPull A D c Z H.I} {N : ℕ}

def LocalCoefficient.row (R : LocalCoefficient laws H P N) : EndoscopicRow.{0,0,0,0,0} P.transfer N where
  B := X.tests
  r := L.constant laws
  S := H.S
  n := H.n
  U := A.E.K
  E i := (A.E.entry i).entry
  elliptic := A.E.elliptic
  r' i := (A.levi i).restrict laws
  square := R.square
  S' := R.S
  classMap := R.classMap
  hU := R.image
  smaller := R.smaller

/-- The ambient term of `CentralChart.Coefficients` at one class. -/
abbrev ChartValue (laws : DescentLaws.{0}) (H : CentralChart L O) (J : Submodule ℤ (H.I → ℤ)) :=
  U F H.S H.n J ⊗[ℂ] (sourceOver M O ⧸ testAnnihilator (CentralChart.restriction L O laws))

/-- Change to the common power chart for the class tensors and their tests. -/
def LocalCoefficientStatement : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {X M : SourceSpace F}
    {L : SourceLevi X M} {O : Set (rationalPoints M.G)} {e : LocalWeightedDatum M (WeilAt F)}
    (A : AmbientTransfers X e) (D : StableFibres e.Y) (c : D.T) (Z : SourceParameters M O)
    (laws : DescentLaws.{0}) (H : CentralChart L O) (P : LocalPull A D c Z H.I)
    (N : ℕ), 0 < N → ∀ R : LocalCoefficient laws H P N,
    sourceOver M O = geometricAt M.tests Z.p ∧
    D.over c = stableFibre P.transfer.p' P.transfer.s ∧
    ∃ g : Germ (atOne F H.I) ℂ ≃ₗ[ℂ] Germ (atOne F H.I) ℂ,
      (∀ f, g (germ F H.I f) = germ F H.I (fun a => f (a ^ N))) ∧
      ∀ J, ∃ u : R.row.Ambient J ≃ₗ[ℂ] ChartValue laws H J,
        ∀ x f, (testCoefficient (U F H.S H.n J) (CentralChart.restriction L O laws) (u x) f).val =
          g (testCoefficient (rationalU F N H.S H.n J) (orbitalTest Z.p (L.constant laws)) x f).val

end Langlands.Stabilization.Local.Weighted.Expansions

#check Langlands.Stabilization.Local.Weighted.Expansions.LocalCoefficient.row
#check Langlands.Stabilization.Local.Weighted.Expansions.LocalCoefficientStatement
