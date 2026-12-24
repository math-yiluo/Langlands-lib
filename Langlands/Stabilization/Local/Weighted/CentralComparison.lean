import Langlands.Stabilization.Local.Weighted.EquisingularComparison
import Langlands.Stabilization.Local.Weighted.Expansions.Coefficient
import Langlands.Stabilization.Local.Weighted.Expansions.Rigidity
import Langlands.Endoscopy.GeometricTransfer.CentralSupport

/-! # Central translates and the two logarithmic expansions of MW III.7.4 -/

noncomputable section
open CategoryTheory AlgebraicGeometry Filter Topology
open scoped CategoryTheory.MonObj TensorProduct

namespace Langlands.Stabilization.Local.Weighted

open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Endoscopy.GeometricTransfer
open Endoscopy.Weighted.OrbitalGerm Endoscopy.Weighted.LogGerm Expansions
open scoped Endoscopy.SimultaneousTransfer.PointInstances

/-- Selection of the local rows to which the simultaneous induction applies. -/
abbrev ComparisonDomain :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {X M : SourceSpace F}
    {t : LocalTriplet X} {L : SourceLevi X M}, ComparisonInputs t L → Prop

/-- Comparison on the designated rows at a given triplet and Levi. -/
def ComparisonAssertion (P : ComparisonDomain) : LocalAssertions :=
  fun t L => ∀ C : ComparisonInputs t L, P C → EndoscopicWeightedIdentity C

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {X M : SourceSpace F}
  {t : LocalTriplet X} {L : SourceLevi X M}

/-- Finite sums of distributions over rational equisingular classes. -/
def equisingularSupport (L : SourceLevi X M) : Submodule ℂ (Dist M.tests) :=
  ⨆ O, ⨆ _ : EquisingularClass L false O, sourceOver M O

/-- Split coordinates, choice of measures and admissible domains for
comparison at positive relative rank. -/
structure CentralChart (L : SourceLevi X M) (O : Set (rationalPoints M.G)) where
  I : Type
  [finite : Fintype I]
  z : Torus F I →* centralPoints M.G
  fixed : ∀ a, rationalPoints.map M.α.hom (z a).val = (z a).val
  measures : ∀ a, CentralTranslation.Measures M (z a)
  S : Finset (I → ℤ)
  nonzero : 0 ∉ S
  d : Torus F I → ℝ
  radius : IsRadius d
  bound : ∃ c : ℝ, 0 < c ∧ ∀ᶠ a in 𝓝 1, d a ≤ c * coordinateRadius a
  n : ℕ
  positive : 0 < n
  greatest : Submodule ℤ (I → ℤ)
  member : greatest ∈ classes S n
  contains : ∀ α ∈ S, α ∈ greatest
  generic : ∀ᶠ a in 𝓝 (1 : Torus F I), (∀ α ∈ S, eval α a ≠ 1) →
    sourceOver M (CentralTranslation.move (z a).val O) ≤ equisingularSupport L

attribute [instance] CentralChart.finite

/-- The intermediate term uses the same induced coefficient on both sides.
Its entries are geometric distributions in the intermediate Levi. -/
structure MiddleTerm (P : ComparisonDomain) (t : LocalTriplet X) (L : SourceLevi X M)
    (I : Type) where
  levi : Intermediate L
  larger : Set.range L.L.chart.j ⊂ Set.range levi.upper.L.chart.j
  rows : ComparisonInputs t levi.upper
  selected : P rows
  coefficient : Torus F I → sourceGeom levi.Y

variable {O : Set (rationalPoints M.G)}

namespace CentralChart

variable (D : CentralChart L O)

/-- Translate the distribution by the transpose of pullback on tests. -/
def translated (v : sourceOver M O) (a : Torus F D.I) : Dist M.tests :=
  (CentralTranslation.invariantMap (D.measures a)).dualMap v.val

/-- On the semisimple fibre test induction by the actual constant term. -/
def restriction (L : SourceLevi X M) (O : Set (rationalPoints M.G)) (laws : DescentLaws.{0}) :
    X.tests.Q →ₗ[ℂ] Module.Dual ℂ (sourceOver M O) :=
  (sourceOver M O).subtype.flip.comp (L.constant laws)

/-- Coefficients of the ambient term modulo the induction annihilator. -/
abbrev Coefficients (laws : DescentLaws.{0}) :=
  ∀ J : Submodule ℤ (D.I → ℤ), U F D.S D.n J ⊗[ℂ]
    (sourceOver M O ⧸ testAnnihilator (restriction L O laws))

/-- Test one logarithmic coefficient, obtaining a scalar germ. -/
def term {laws : DescentLaws.{0}} (ρ : D.Coefficients laws) (f : X.tests.Q)
    (J : Submodule ℤ (D.I → ℤ)) : Germ (atOne F D.I) ℂ :=
  (testCoefficient (U F D.S D.n J) (restriction L O laws) (ρ J) f).val

/-- Constant term, contributions of intermediate Levi spaces and the ambient
logarithmic coefficients in the expansion of one weighted integral. -/
def Develops {laws : DescentLaws.{0}} (v : sourceOver M O)
    (W : Dist M.tests →ₗ[ℂ] Dist X.tests) (b : X.tests.Q → Germ (atOne F D.I) ℂ)
    (ρ : D.Coefficients laws) : Prop :=
  ∀ f : X.tests.Q, ∃ g, Equivalent D.S D.d (fun a => W (D.translated v a) f) g ∧
    germ F D.I g = germ F D.I (fun _ => W v.val f) + b f +
      ∑ J ∈ classes D.S D.n, D.term ρ f J

end CentralChart

/-- The two expansions on a common set of root domains, with the nonmaximal
comparison and the common intermediate coefficients already available. -/
structure CentralPair (P : ComparisonDomain) (C : ComparisonInputs t L) (laws : DescentLaws.{0})
    (v : sourceOver M O) where
  chart : CentralChart L O
  H : Type
  [finite : Fintype H]
  middle : H → MiddleTerm P t L chart.I
  ρ : chart.Coefficients laws
  σ : chart.Coefficients laws
  lower : ∀ J ∈ classes chart.S chart.n, J ≠ chart.greatest → ρ J = σ J
  ordinary : chart.Develops v C.invariant.integral (fun f => ∑ i,
    germ F chart.I fun a => (middle i).rows.invariant.integral ((middle i).coefficient a).val f) ρ
  endoscopic : chart.Develops v (C.E.integral C.stable) (fun f => ∑ i,
    germ F chart.I fun a => (middle i).rows.E.integral (middle i).rows.stable
      ((middle i).coefficient a).val f) σ

attribute [instance] CentralPair.finite

/-- The distributions admitting this comparison can be used as generators. -/
def comparisonGenerators (P : ComparisonDomain) (C : ComparisonInputs t L)
    (laws : DescentLaws.{0}) : Set (Dist M.tests) :=
  {T | ∃ O, ∃ v : sourceOver M O, v.val = T ∧ Nonempty (CentralPair P C laws v)}

end Langlands.Stabilization.Local.Weighted
