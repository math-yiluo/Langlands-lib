import Langlands.Endoscopy.Tempered.OrbitalTransferStatement
import Langlands.Endoscopy.Tempered.OrdinaryCoefficientStatement
import Langlands.HarmonicAnalysis.UnitConjugation.LatticeTests

/-! A local character expansion from finite-dimensional restriction of orbital distributions. -/

noncomputable section
open scoped Topology
namespace Langlands.Endoscopy.Tempered
open HarmonicAnalysis HarmonicAnalysis.Distribution HarmonicAnalysis.UnitConjugation
open MulAction MeasureTheory Filter

universe g i v o k

/-- Invariance and support in the closure of the saturation of `K`.
Vanishing on the saturation is tested on locally constant functions. -/
def OrbitalSupport (G : Type g) [Group G] {Y : Type} [TopologicalSpace Y]
    [MulAction G Y] [ContinuousConstSMul G Y] (K : Set Y) (Q : Distribution Y) : Prop :=
  (∀ g : G, pushforward (Homeomorph.smul g) Q = Q) ∧
    Q ∈ supportedOn (⋃ x ∈ K, orbit G x)

/-- Howe finiteness for one fixed group of translations. The restriction
space can depend on the compact set of orbit representatives. -/
def HoweFinite (G : Type g) [Group G] {Y : Type} [AddCommGroup Y] [TopologicalSpace Y]
    [MulAction G Y] [ContinuousConstSMul G Y] (L : AddSubgroup Y) : Prop :=
  ∀ K : Set Y, IsCompact K →
    ∃ W : Submodule ℂ (Module.Dual ℂ (latticeInvariantTests L)), FiniteDimensional ℂ W ∧
      ∀ Q : Distribution Y, OrbitalSupport G K Q → Q.comp (latticeInvariantTests L).subtype ∈ W

/-- A distribution near the identity is given in the chart by the Fourier
transform of one invariant distribution supported on a compact set modulo
the action. No nilpotent support is required. -/
def BoundedFourierGerm {G : Type g} [Group G] [TopologicalSpace G]
    {Y : Type} [AddCommGroup Y] [TopologicalSpace Y] [MulAction G Y] [ContinuousConstSMul G Y]
    (e : OpenPartialHomeomorph Y G) (T : SchwartzBruhat Y →ₗ[ℂ] SchwartzBruhat Y)
    (Θ : Distribution G) : Prop :=
  ∃ (Q : Distribution Y) (K : Set Y), IsCompact K ∧ OrbitalSupport G K Q ∧
    ∃ V ∈ 𝓝 (0 : Y), ∀ (φ : SchwartzBruhat Y) b, Function.support φ ⊆ V →
      InChart e φ b → Θ b = Q (T φ)

/-- Keep the orbit distributions and dimensions, filling in the coefficients. -/
def CharacterGerm.withCoefficients {I : Type i} {Y : Type} [TopologicalSpace Y] {O : Type o}
    (D : CharacterGerm.{i,0,o,k} I Y O) (a : I → O → ℂ) (b : I → D.K → ℂ) :
    CharacterGerm.{i,0,o,k} I Y O :=
  { D with coeff := a, lowerCoeff := b }

/-- There is a single neighborhood for all tests of each character in the
local expansion. The coefficients are obtained from the scaled Fourier germs. -/
def HoweGermStatement : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (ψ : UnitaryAdditiveCharacter F)
    {Y : Type} [AddCommGroup Y] [Module F Y] [FiniteDimensional F Y]
    [TopologicalSpace Y] [IsModuleTopology F Y] [MeasurableSpace Y] [BorelSpace Y]
    {β : LinearMap.BilinForm F Y} (hs : β.IsSymm) (hn : β.Nondegenerate)
    (dY : AdditiveHaarMeasure Y)
    {G : Type g} [Group G] [TopologicalSpace G] [NonarchimedeanGroup G]
    [T2Space G] [LocallyCompactSpace G] [SigmaCompactSpace G] [TotallyDisconnectedSpace G]
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure]
    [MulAction G Y] [ContinuousSMul G Y] [SMulCommClass G F Y]
    {I : Type i} (π : CharacterFamily.{g,i,v} G I) {O : Type o} [Fintype O]
    (D : CharacterGerm.{i,0,o,k} I Y O) (e : OpenPartialHomeomorph Y G)
    {b : ℕ} (χ : Y → Fin b → F) (t : ℕ → Fˣ) (U : Set Y),
    let T := pairingFourierSB ψ hs hn dY
    let L := (isSelfDualBicharacter_pairingCharacter ψ hs hn).annihilator U
    U ∈ 𝓝 (0 : Y) → Tendsto (fun n => (t n : F)) atTop (𝓝 0) →
    D.InvariantFiber (G := G) χ → HoweFinite G L →
    (∀ a, BoundedFourierGerm e T (Character.distribution μ (π.rep a) (π.adm a))) →
    ∃ c c', (D.withCoefficients c c').AtOne μ π e T

end Langlands.Endoscopy.Tempered
