import Langlands.Endoscopy.Weighted.LogCharts
import Langlands.Endoscopy.Weighted.RootBounds
import Langlands.HarmonicAnalysis.HaarAbsoluteValueComparison
import Mathlib.Analysis.Normed.Field.ProperSpace

/-! # Compact integrations in the local weighted deformation -/

noncomputable section
open Filter Topology MeasureTheory Langlands.Endoscopy.SimultaneousTransfer
open Langlands.Endoscopy.Weighted.LogGerm Langlands.Endoscopy.Weighted.OrbitalGerm
open Langlands.CharZeroLocalField

namespace Langlands.Endoscopy.Weighted.Unramified

universe u v r s

variable {I : Type} {F : Type r}

/-- Coordinates for Laurent polynomials on the split torus. -/
def splitParameters [Field F] (a : Torus F I) : I ⊕ I → F :=
  Sum.elim (fun i => (a i : F)) (fun i => (a i : F)⁻¹)

/-- One compact outer integral. The density and the domain indicator are
absorbed in the test of the inner polynomial integral. -/
def compactTerms (F : Type r) [NontriviallyNormedField F] [MeasurableSpace F]
    (I : Type) (D : ℕ) : Set (Torus F I → ℂ) :=
  {f | ∃ (L : LogChart F D) (j : L.J → I ⊕ I)
      (Y : Type s) (_ : TopologicalSpace Y) (_ : CompactSpace Y)
      (_ : MeasurableSpace Y) (_ : OpensMeasurableSpace Y) (ν : Measure Y) (_ : IsFiniteMeasure ν)
      (u : Torus F I → Y → (L.ι → F) → ℂ),
    L.Nonvanishing (splitParameters 1 ∘ j) ∧
    (∀ y, ∀ x ∈ L.K, ∀ᶠ w in 𝓝 ((1 : Torus F I), y, x), u w.1 w.2.1 w.2.2 = u 1 y x) ∧
    f = fun a => ∫ y, ∫ x in L.K, logIntegrand L.absolute (fun z => L.φ z * u a y z)
      (L.norms (splitParameters a ∘ j)) x ∂L.μ ∂ν}

/-- Local constancy at the central parameter eliminates the compact outer
variable by a finite partition, without changing the degree. -/
def CompactTermsStatement : Prop :=
  ∀ (F : Type r) [NontriviallyNormedField F] [MeasurableSpace F] [BorelSpace F]
    [IsUltrametricDist F] [ProperSpace F] (I : Type) [Fintype I] (D : ℕ),
    ∀ f ∈ Submodule.span ℂ (compactTerms.{r,s} F I D),
      ∃ g ∈ Submodule.span ℂ (chartFunctions
        (fun a : Torus F I => ‖splitParameters a - splitParameters (1 : Torus F I)‖) D),
        f =ᶠ[𝓝 1] g

/-- Comparison with the Haar normalization. -/
def SplitRadiusStatement : Prop :=
  ∀ (F : Type r) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F],
    letI := LocalGalois.localNormedField F
    ∃ t : ℝ, 0 < t ∧ ∀ (I : Type) [Fintype I],
      let d := fun a : Torus F I => ‖splitParameters a - splitParameters (1 : Torus F I)‖
      IsRadius d ∧ ∀ᶠ a in 𝓝 1, d a ^ t ≤ coordinateRadius a

/-- Target separation follows by pulling the constant and positive parts back
to the source. This avoids a second root coordinate bound. -/
def PairedSeparationStatement : Prop :=
  ∀ (F : Type r) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (I J : Type) [Fintype I] [Fintype J]
    (S : Finset (I → ℤ)) (S' : Finset (J → ℤ)) (D : J → I → ℤ),
    5 < residueChar F → SmallRootCoordinates S → TwistRoots F S S' D →
      SeparatesConstants F S ∧ SeparatesConstants F S'

variable [Fintype I] [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {S : Finset (I → ℤ)} {A : Tests.{u,v}}

/-- Geometric integral decomposition on the general position locus together
with the definition of the unshifted value by its limit. -/
def WeightedDescent.CompactReduction (W : WeightedDescent A S)
    (shift : Torus F I → Module.End ℂ (Dist A)) : Prop :=
  letI := LocalGalois.localNormedField F
  letI := borel F
  ∀ γ ∈ W.generators, ∀ h,
    (∃ D : ℕ, ∃ f ∈ Submodule.span ℂ (compactTerms.{r,s} F I D),
      GenericEq S (W.deformation shift γ h) f) ∧
    Tendsto (W.deformation shift γ h)
      (𝓝[{a | ∀ α ∈ S, eval α a ≠ 1}] (1 : Torus F I)) (𝓝 ((W.form h).r γ))

/-- Both the input to the Levi recursion and its conclusion, with the
residue-normalized radius and the original Haar-coordinate functional. -/
def LocalRealizationStatement : Prop :=
  ∀ (F : Type r) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (I : Type) [Fintype I]
    (S : Finset (I → ℤ)), SeparatesConstants F S →
    ∀ (A : Tests.{u,v}) (R : Ordinary A) (W : WeightedDescent A S)
      (shift : Torus F I → Module.End ℂ (Dist A)), W.form W.top = R → W.ParabolicRows →
      W.CompactReduction.{u,v,r,s} shift → (∀ a, ∀ γ ∈ W.generators, shift a γ ∈ W.space) →
      W.Realizes R shift coordinateRadius ∧ ∀ γ ∈ W.space,
        Expansion S coordinateRadius (fun a => R.r (shift a γ)) (R.r γ)

def LocalDeformationStatement : Prop :=
  CompactTermsStatement.{r,s} ∧ SplitRadiusStatement.{r} ∧ PairedSeparationStatement.{r} ∧
    LocalRealizationStatement.{u,v,r,s}

end Langlands.Endoscopy.Weighted.Unramified
