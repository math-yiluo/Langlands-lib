import Langlands.Endoscopy.Generic.GermGeometry
import Langlands.Endoscopy.Generic.OrbitScaling
import Langlands.Endoscopy.Tempered.HoweGermStatement

/-! # Constructing a germ model from Fourier germs and quotient orbital integrals -/

noncomputable section
open scoped Topology
namespace Langlands.Endoscopy.Generic
open Tempered HarmonicAnalysis HarmonicAnalysis.Distribution HarmonicAnalysis.UnitConjugation
open MulAction MeasureTheory Filter

universe g i v o k

/-- Keep the action, chart, orbit representatives and distributions fixed.
Only the two families of coefficients must be found. -/
def HoweModelStatement : Prop :=
  ∀ {F : Type} [Field F] [CharZero F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (ψ : UnitaryAdditiveCharacter F)
    {Y : Type} [AddCommGroup Y] [Module F Y] [FiniteDimensional F Y]
    [TopologicalSpace Y] [IsModuleTopology F Y] [MeasurableSpace Y] [BorelSpace Y]
    {β : LinearMap.BilinForm F Y} (hs : β.IsSymm) (hn : β.Nondegenerate)
    (dY : AdditiveHaarMeasure Y)
    {G : Type g} [Group G] [TopologicalSpace G] [NonarchimedeanGroup G]
    [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G] [TotallyDisconnectedSpace G]
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure]
    [MulAction G Y] [ContinuousSMul G Y] [SMulCommClass G F Y]
    {I : Type i} (π : CharacterFamily.{g,i,v} G I) {O : Type o} [Fintype O]
    (D : CharacterGerm.{i,0,o,k} I Y O) (e : OpenPartialHomeomorph Y G)
    (h0 : 0 ∈ e.source) (h1 : e 0 = 1) (x : O → Y) (z : D.K → Y)
    {b : ℕ} (χ : Y → Fin b → F) (t : ℕ → Fˣ) (U : Set Y),
    let T := pairingFourierSB ψ hs hn dY
    let L := (isSelfDualBicharacter_pairingCharacter ψ hs hn).annihilator U
    U ∈ 𝓝 (0 : Y) → Tendsto (fun n => (t n : F)) atTop (𝓝 0) →
    let N := χ ⁻¹' {χ 0}
    Continuous χ → (∀ (g : G) y, χ (g • y) = χ y) →
    N = (⋃ a, orbit G (x a)) ∪ ⋃ j, orbit G (z j) →
    (∀ a, IsClosed (N \ orbit G (x a))) →
    (∀ a b, x a ∈ orbit G (x b) → a = b) → (∀ a j, x a ∉ orbit G (z j)) →
    (∀ a, QuotientOrbital μ (x a) (D.regular a)) → (∀ j, QuotientOrbital μ (z j) (D.lower j)) →
    (∀ a, OrbitModulus F G (x a) D.dim) → (∀ j, OrbitModulus F G (z j) (D.lowerDim j)) →
    (∀ i, ∃ (Q : Distribution Y) (K : Set Y), IsCompact K ∧ OrbitalSupport G K Q ∧
      (∃ W : Submodule ℂ (Module.Dual ℂ (latticeInvariantTests L)), FiniteDimensional ℂ W ∧
        ∀ n, (dilateDistribution (t n ^ 2) Q).comp (latticeInvariantTests L).subtype ∈ W) ∧
      ∃ V ∈ 𝓝 (0 : Y), ∀ (φ : SchwartzBruhat Y) f, Function.support φ ⊆ V →
        InChart e φ f → Character.distribution μ (π.rep i) (π.adm i) f = Q (T φ)) →
    ∃ (c : I → O → ℂ) (c' : I → D.K → ℂ)
      (hc : (D.withCoefficients c c').AtOne μ π e T)
      (hr : ∀ a, SquareHomogeneous F (D.regular a) D.dim)
      (hl : ∀ j, SquareHomogeneous F (D.lower j) (D.lowerDim j)),
      let A : GermModel.{g,i,v,o,k} ψ μ π O :=
        { Y := Y, β := β, symm := hs, nondeg := hn, dY := dY, D := D.withCoefficients c c',
          x := x, e := e, zero := h0, one := h1, germ := hc, reg := hr, lower := hl }
      A.OrbitFiber χ ∧ A.Orbital ∧ (∀ a, InvariantOrbital G (x a) (D.regular a)) ∧
        A.D.InvariantFiber (G := G) χ

end Langlands.Endoscopy.Generic
