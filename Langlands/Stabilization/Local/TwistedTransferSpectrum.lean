import Langlands.Stabilization.Local.EndoscopicPeriods
import Langlands.Stabilization.Local.InducedSpectrum
import Langlands.Stabilization.Local.TwistedSpectralMaps
import Langlands.Stabilization.Local.HeightChange

/-! # Elliptic periods and induced coefficients of an assembled orbital class -/

noncomputable section
open Classical
namespace Langlands.Stabilization.Local.Twisted
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Endoscopy.GeometricTransfer
open HarmonicAnalysis Spectral Weighted Schwartz EndoscopicSpectrum LatticeDescent
open Endoscopy.Weighted.OrbitalGerm
open scoped Endoscopy.SimultaneousTransfer.PointInstances CategoryTheory.MonObj
attribute [local instance] twistedPointTotallyDisconnected

universe z
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {X M : SourceSpace F} {L : SourceLevi X M}
  {V : Type z} [AddCommGroup V] [Module ℝ V] {Λ : AddSubgroup V} {κ : Type z}

abbrev TraceFamily (E : LeviTransfers L) := ∀ j, Dist (E.levi j).Y.tests

def traceSum (E : LeviTransfers L) (π : TraceFamily E) : Dist M.tests :=
  ∑ j, (E.levi j).entry.transfer.dualMap (π j)

/-- A decomposition unique on the chosen space of elliptic characters,
with compatible twists at the periods of the source. -/
structure EllipticExpansion (E : LeviTransfers L) (e : HeightImage M.α ≃+ Λ)
    (r : κ → V) (q : (sourceChart M).almost.Q) (χ : Dist M.tests) where
  space : Submodule ℂ (TraceFamily E)
  π : TraceFamily E
  mem : π ∈ space
  eq : traceSum E π = χ
  unique : ∀ ρ ∈ space, traceSum E ρ = χ → ρ = π
  Γ : E.Idx → AddSubgroup V
  multiples : ∀ j, Multiples (Γ j) Λ
  Φ : ∀ j, V → (E.levi j).Y.tests.Q
  matched : ∀ j y, Φ j (e y) = (E.levi j).transfer ((sourceChart M).component y q)
  support : ∀ j y, y ∉ Γ j → Φ j y = 0
  twists : ∀ ν ∈ periods Λ, ∃ ρ ∈ space, traceSum E ρ = χ ∧
    ∀ j y, ρ j (Φ j y) = Complex.exp (imag ν y) * π j (Φ j y)
  spectrum : ∀ j, Good r (fun y : Γ j => π j (Φ j y))

/-- A term of the induction formula, in coordinates with compatible origins.
The two projections together distinguish all lower heights. -/
def ProjectedTerm (M : SourceSpace F) (e : HeightImage M.α ≃+ Λ) (r : κ → V)
    (c : Λ → ℂ) : Prop :=
  ∃ (R : SourceSpace F) (U : SourceLevi M R)
    (W : Type z) (_ : AddCommGroup W) (_ : Module ℝ W) (Γ : AddSubgroup W)
    (a : HeightImage R.α ≃+ Γ) (P : Projection Γ Λ) (J : Type z) (s : J → W),
    FullLattice Γ ∧ (∀ y, P.onHeights (a y) = e (leviHeight U.L y)) ∧ P.Rays s r ∧
    let B := ((chart R).reindex a).orb
    ∃ (T : B.compact.Q →ₗ[ℂ] ℂ) (v : B.almost.Q) (f : Λ → B.compact.Q)
      (Z : Type z) (b : Γ → Z) (K : Finset Z),
      Function.Injective (fun y => (P.onHeights y, b y)) ∧
      (∀ i, b (B.ht i) ∉ K → B.almost.eval i v = 0) ∧
      (∀ x, P.Slice B v x (f x)) ∧ Good s (classCoefficient B T v) ∧ c = fun x => T (f x)

def SpectralExpansion (E : LeviTransfers L) (e : HeightImage M.α ≃+ Λ)
    (r : κ → V) (q : (sourceChart M).almost.Q) (χ : Dist M.tests) : Prop :=
  Nonempty (EllipticExpansion E e r q χ) ∨
    (fun x : Λ => χ ((sourceChart M).component (e.symm x) q)) ∈
      Submodule.span ℂ {c | ProjectedTerm M e r c}

def TwistedTransferSpectrumStatement : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {X M : SourceSpace F}
    {L : SourceLevi X M} (E : LeviTransfers L) {V : Type z} [AddCommGroup V] [Module ℝ V]
    {Λ : AddSubgroup V}, FullLattice Λ → ∀ (e : HeightImage M.α ≃+ Λ)
      (T : HeightChange (chart M) e) {κ : Type z} (r : κ → V) (q : (sourceChart M).almost.Q),
      (∀ χ (A : EllipticExpansion E e r q χ) j y, y ∉ Λ → A.π j (A.Φ j y) = 0) ∧
      let B := ((chart M).reindex e).orb
      let π : Set (B.compact.Q →ₗ[ℂ] ℂ) := {χ | SpectralExpansion E e r q χ}
      HasSpectrum B r (Submodule.span ℂ π) (T.classes q)

end Langlands.Stabilization.Local.Twisted
