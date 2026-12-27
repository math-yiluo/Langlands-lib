import Langlands.Stabilization.Local.WeightedPadic.RationalHeights
import Langlands.Representation.Category.Basic
import Langlands.Representation.Classification.Tempered
import Langlands.Representation.Unitary.Basic
import Langlands.BaseChange.TwistedCharacter.Basic

/-! # Tempered twisted traces on the rational orbital quotient -/

noncomputable section
open Classical CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Local.WeightedPadic
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Spectral HarmonicAnalysis
open scoped Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] Weighted.twistedPointTotallyDisconnected

universe u v

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] (M : SourceSpace F)

/-- The character conditions of Waldspurger §2.5 in the chosen rational chart. -/
def AdmissibleCharacter : Prop :=
  (∀ g, ‖(M.D.ω g : ℂ)‖ = 1) ∧
  ∀ z ∈ Subgroup.center (rationalPoints M.G), rationalPoints.mapEquiv M.α z = z →
    M.D.ω z = 1

/-- Temperedness tested on all irreducible smooth subquotients. -/
def TemperedConstituents (π : SmoothRep.{0,0,u} ℂ (rationalPoints M.G)) : Prop :=
  letI : MeasurableSpace (rationalPoints M.G ⧸ Subgroup.center _) := borel _
  letI : BorelSpace (rationalPoints M.G ⧸ Subgroup.center _) := ⟨rfl⟩
  ∀ (B τ : SmoothRep.{0,0,u} ℂ (rationalPoints M.G))
    (i : B.representation.IntertwiningMap π.representation)
    (p : B.representation.IntertwiningMap τ.representation),
    Function.Injective i → Function.Surjective p → τ.IsIrreducible →
    IsTemperedModCenter τ.representation Measure.haar

/-- Finite-length tempered ω-representation, in left coordinates at the origin. -/
structure TemperedOmega where
  π : SmoothRep.{0,0,u} ℂ (rationalPoints M.G)
  admissible : π.IsAdmissible
  length : π.HasFiniteLength
  A : π ≃ₗ[ℂ] π
  intertwines : ∀ g v, π.representation (rationalPoints.mapEquiv M.α g) (A v) =
    (M.D.ω g : ℂ) • A (π.representation g v)
  unitary : ∃ h : InvariantPositiveForm π.representation,
    ∀ v w, h.inner (A v) (A w) = h.inner v w
  tempered : TemperedConstituents M π

variable {M} {E : Type v} [AddCommGroup E] [Module ℝ E] {Λ : AddSubgroup E}
  (e : Weighted.HeightImage M.α ≃+ Λ)

/-- Integrated twisted trace for the source Haar measure. -/
def TemperedOmega.trace (τ : TemperedOmega.{u} M) : Distribution (rationalPoints M.G) :=
  BaseChange.twistedDistribution M.D.dg τ.π.representation τ.admissible τ.A.toLinearMap

/-- The trace of the imaginary twist on representatives. -/
def TemperedOmega.traceAt (τ : TemperedOmega.{u} M) (s : RealTorus Λ) :
    Distribution (rationalPoints M.G) :=
  let D := heightCoordinates (Weighted.twistedHeight M.α) e 0
  imaginaryTrace D.linear D.loc D.origin M.D.dg τ.π.representation
    τ.admissible τ.A.toLinearMap s

/-- The orbital kernel criterion and its consequence for the whole twist family. -/
def TemperedTraceStatement : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (M : SourceSpace F),
    AdmissibleCharacter M →
    (∀ f : SchwartzBruhat (rationalPoints M.G),
      (∀ p : Regular M.α, M.D.normalized M.d p f = 0) ↔
        ∀ τ : TemperedOmega.{u} M, τ.trace f = 0) ∧
    ∀ {E : Type v} [AddCommGroup E] [Module ℝ E] {Λ : AddSubgroup E}
      (e : Weighted.HeightImage M.α ≃+ Λ), FullLattice Λ →
      ∃! T : TemperedOmega.{u} M → RealTorus Λ → (latticeOrbits M e).compact.Q →ₗ[ℂ] ℂ,
        (∀ τ s f, T τ s ((latticeOrbits M e).compact.classOf f) = τ.traceAt e s f) ∧
        (∀ τ q, Continuous fun s => T τ s q) ∧
        ∀ q, (∀ τ, T τ 0 q = 0) → q = 0

end Langlands.Stabilization.Local.WeightedPadic
