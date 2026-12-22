import Langlands.Endoscopy.Generic.OrbitalModel
import Langlands.Endoscopy.Tempered.LocalHoweStatement

/-! # Local character expansion on a prepared invariant fiber -/

noncomputable section
open scoped Topology
namespace Langlands.Endoscopy.Generic
open Tempered HarmonicAnalysis HarmonicAnalysis.UnitConjugation HarmonicAnalysis.Distribution
open MeasureTheory Filter
universe g i v o k r

/-- An invariant pairing and an equivariant chart on overlaps suffice for the
local Howe criterion, once the bounds on the Fourier extensions are given. -/
def PreparedExpansionStatement : Prop :=
  ∀ {F : Type} [Field F] [CharZero F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (ψ : UnitaryAdditiveCharacter F)
    {Y : Type} [AddCommGroup Y] [Module F Y] [FiniteDimensional F Y]
    [TopologicalSpace Y] [IsModuleTopology F Y] [MeasurableSpace Y] [BorelSpace Y]
    {β : LinearMap.BilinForm F Y} (hs : β.IsSymm) (hn : β.Nondegenerate)
    (dY : AdditiveHaarMeasure Y)
    {G : Type g} [Group G] [TopologicalSpace G] [NonarchimedeanGroup G]
    [T2Space G] [LocallyCompactSpace G] [SigmaCompactSpace G] [TotallyDisconnectedSpace G]
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure] [μ.IsMulRightInvariant]
    [MulAction G Y] [ContinuousSMul G Y] [SMulCommClass G F Y]
    {I : Type i} (π : CharacterFamily.{g,i,v} G I) {O : Type o} [Fintype O]
    (D : CharacterGerm.{i,0,o,k} I Y O) (x : O → Y) {b : ℕ} (χ : Y → Fin b → F)
    (e : OpenPartialHomeomorph Y G) (h0 : 0 ∈ e.source) (h1 : e 0 = 1)
    (N : Set Y) (t : ℕ → Fˣ),
    let T := pairingFourierSB ψ hs hn dY
    GermPreparation.{g,i,v,o,k,r} μ D x χ → χ ⁻¹' {χ 0} = N →
    Tendsto (fun n => (t n : F)) atTop (𝓝 0) →
    (∀ (g : G) y, y ∈ e.source → g • y ∈ e.source → e (g • y) = g * e y * g⁻¹) →
    (∀ (g : G) u y, β (g • u) (g • y) = β u y) →
    (∀ i (Q : Distribution Y),
      (∀ (φ : SchwartzBruhat Y) f, InChart e φ f →
        Character.distribution μ (π.rep i) (π.adm i) f = Q (T φ)) →
      let R n := dilateDistribution (t n ^ 2) Q
      LatticeInvariance G R → LocalHoweBounds N R) →
    ∃ (c : I → O → ℂ) (c' : I → D.K → ℂ)
      (hc : (D.withCoefficients c c').AtOne μ π e T)
      (hr : ∀ a, SquareHomogeneous F (D.regular a) D.dim)
      (hl : ∀ j, SquareHomogeneous F (D.lower j) (D.lowerDim j)),
      let A : GermModel.{g,i,v,o,k} ψ μ π O :=
        { Y := Y, β := β, symm := hs, nondeg := hn, dY := dY, D := D.withCoefficients c c',
          x := x, e := e, zero := h0, one := h1, germ := hc, reg := hr, lower := hl }
      A.OrbitFiber χ ∧ A.Orbital ∧ (∀ a, InvariantOrbital G (x a) (D.regular a)) ∧
        A.D.InvariantFiber (G := G) χ ∧
        ∀ a U ξ, GermModel.Lattices.{g,i,v,o,k,r} A a U ξ → GermModel.AtOrbit.{g,i,v,o,k,r} A a U ξ

end Langlands.Endoscopy.Generic
