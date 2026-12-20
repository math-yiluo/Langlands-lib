import Langlands.Endoscopy.Generic.TwistedPush
import Langlands.Endoscopy.Tempered.OrbitCellStatement
import Langlands.Endoscopy.Tempered.LatticeTestStatement

/-! # Twisted compact isolation by a chart on the fixed group -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open HarmonicAnalysis HarmonicAnalysis.UnitConjugation MeasureTheory Filter Tempered
open scoped _root_.Topology Classical

universe g h f x o k r

/-- Transport a test inside a chart by zero extension, returning zero if
there is no such transport. -/
def chartTransport {X : Type x} [TopologicalSpace X] {H : Type h} [TopologicalSpace H]
    (e : OpenPartialHomeomorph X H) (φ : SchwartzBruhat X) : SchwartzBruhat H :=
  if h : ∃ b, InChart e φ b then h.choose else 0

/-- The lift to the ambient group, using a fixed first factor in the tensor. -/
def tensorLift {X : Type x} [TopologicalSpace X] {H : Type h} [TopologicalSpace H]
    {G : Type g} [TopologicalSpace G] (e : OpenPartialHomeomorph X H)
    (P : SchwartzBruhat G →ₗ[ℂ] SchwartzBruhat H →ₗ[ℂ] SchwartzBruhat G)
    (u : SchwartzBruhat G) (φ : SchwartzBruhat X) : SchwartzBruhat G :=
  P u (chartTransport e φ)

/-- A geometric criterion for `IsolatesCompact`. The orbit patch and common
phase conditions are on the fixed group. The tensor identity relates its
compact character to the character on the ambient group. -/
def TwistedIsolationStatement : Prop :=
  ∀ {G : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [LocallyCompactSpace G] [TotallyDisconnectedSpace G] [MeasurableSpace G] [BorelSpace G]
    {H : Type h} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H]
    [MeasurableSpace H] [BorelSpace H]
    (μ : Measure G) [μ.IsHaarMeasure] [μ.IsMulRightInvariant]
    (ν : Measure H) [ν.IsHaarMeasure] [ν.IsMulRightInvariant]
    (θ : MulAut G) (ι : H →* G) (V : Set H)
    (P : SchwartzBruhat G →ₗ[ℂ] SchwartzBruhat H →ₗ[ℂ] SchwartzBruhat G)
    (u : SchwartzBruhat G) (C : ℕ → CompactType μ) (c : ℕ → CompactType ν) (d : ℝ)
    {F : Type f} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (ψ : UnitaryAdditiveCharacter F)
    {X : Type x} [AddCommGroup X] [Module F X] [FiniteDimensional F X]
    [TopologicalSpace X] [IsModuleTopology F X] [MeasurableSpace X] [BorelSpace X]
    [MulAction H X] {β : LinearMap.BilinForm F X} (hs : β.IsSymm) (hn : β.Nondegenerate)
    (dX : AdditiveHaarMeasure X) (e : OpenPartialHomeomorph X H)
    {O : Type o} [Fintype O] (B : CharacterGerm.{0,x,o,k} Unit X O) (r₀ : O)
    (z : X) (L : AddSubgroup X) (t : ℕ → Fˣ),
    letI := t2Space_of_finiteDimensional F X
    let hB := isSelfDualBicharacter_pairingCharacter ψ hs hn
    Continuous θ → Continuous ι → (∀ m, θ (ι m) = ι m) →
    IsOpen V → (∀ j m : H, j * m * j⁻¹ ∈ V ↔ m ∈ V) → IsTwistedPush μ ν θ ι V P →
    Distribution.ofMeasure μ u = 1 → 0 ∈ e.source → e.target ⊆ V →
    (∀ r, SquareHomogeneous F (B.regular r) B.dim) →
    (∀ j, SquareHomogeneous F (B.lower j) (B.lowerDim j)) →
    (∀ r, r ≠ r₀ → z ∉ (B.regular r).support) → (∀ j, z ∉ (B.lower j).support) →
    IsOpen (L : Set X) → IsCompact (L : Set X) → Tendsto (fun n => (t n : F)) atTop (𝓝 0) →
    OrbitPatch H z (B.regular r₀) B.dim (fun n => dilationRadius (t n))
      (fun n => {y : X | y - z ∈ scaledSubgroup (hB.annihilator (L : Set X)) (t n)}) →
    (∀ᶠ n in atTop, let A := scaledSubgroup L (t n)
      CommonPhase.{h,x,r} e A (c n).f (fun y => (dX.measure.real (A : Set X) : ℂ)⁻¹ *
        pairingCharacter ψ β (-((t n ^ 2)⁻¹ • z)) y)) →
    (∀ᶠ n in atTop, ∃ (v : SchwartzBruhat G) (a : G),
      (d : ℂ) * Distribution.ofMeasure μ v = 1 ∧
      P v (c n).f = Hecke.TestFunction.pullback (twistedTranslation θ a) (C n).f) →
    IsolatesCompact B (pairingFourierSB ψ hs hn dX) (tensorLift e P u) θ C r₀ d

end Langlands.Endoscopy.Generic
