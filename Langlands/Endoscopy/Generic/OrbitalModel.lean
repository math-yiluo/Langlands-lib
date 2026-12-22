import Langlands.Endoscopy.Generic.GermGeometry
import Langlands.Endoscopy.Generic.OrbitScaling
import Langlands.Endoscopy.Tempered.HoweGermStatement

/-! # Orbital geometry independent of the character expansion coefficients -/

namespace Langlands.Endoscopy.Generic
open Tempered HarmonicAnalysis HarmonicAnalysis.UnitConjugation MulAction MeasureTheory
universe g i v o k r

/-- Before the coefficients are known, the distributions give an invariant fiber.
Any expansion on these distributions then has the required regular orbit geometry. -/
def GermPreparation {F : Type} [Field F] [CharZero F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    {Y : Type} [AddCommGroup Y] [Module F Y] [FiniteDimensional F Y]
    [TopologicalSpace Y] [IsModuleTopology F Y]
    {G : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure]
    [MulAction G Y] [ContinuousSMul G Y]
    {I : Type i} {O : Type o} [Fintype O] (D : CharacterGerm.{i,0,o,k} I Y O)
    (x : O → Y) {b : ℕ} (χ : Y → Fin b → F) : Prop :=
  ∃ hf : D.InvariantFiber (G := G) χ,
    ∀ [MeasurableSpace Y] [BorelSpace Y] (ψ : UnitaryAdditiveCharacter F)
      {β : LinearMap.BilinForm F Y} (hs : β.IsSymm) (hn : β.Nondegenerate)
      (dY : AdditiveHaarMeasure Y) (π : CharacterFamily.{g,i,v} G I)
      (e : OpenPartialHomeomorph Y G) (h0 : 0 ∈ e.source) (h1 : e 0 = 1)
      (c : I → O → ℂ) (c' : I → D.K → ℂ)
      (hc : (D.withCoefficients c c').AtOne μ π e (pairingFourierSB ψ hs hn dY)),
      let A : GermModel.{g,i,v,o,k} ψ μ π O :=
        { Y := Y, β := β, symm := hs, nondeg := hn, dY := dY, D := D.withCoefficients c c',
          x := x, e := e, zero := h0, one := h1, germ := hc, reg := hf.2.2.2.1, lower := hf.2.2.2.2 }
      A.OrbitFiber χ ∧ A.Orbital ∧ (∀ a, InvariantOrbital G (x a) (D.regular a)) ∧
        A.D.InvariantFiber (G := G) χ ∧
        ∀ a U ξ, GermModel.Lattices.{g,i,v,o,k,r} A a U ξ → GermModel.AtOrbit.{g,i,v,o,k,r} A a U ξ

/-- The quotient distributions and modulus formulas suffice for this preparation. -/
def OrbitalModelStatement : Prop :=
  ∀ {F : Type} [Field F] [CharZero F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    {Y : Type} [AddCommGroup Y] [Module F Y] [FiniteDimensional F Y]
    [TopologicalSpace Y] [IsModuleTopology F Y]
    {G : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G] [TotallyDisconnectedSpace G]
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure]
    [MulAction G Y] [ContinuousSMul G Y] [SMulCommClass G F Y]
    {I : Type i} {O : Type o} [Fintype O] (D : CharacterGerm.{i,0,o,k} I Y O)
    (x : O → Y) (z : D.K → Y) {b : ℕ} (χ : Y → Fin b → F),
    let N := χ ⁻¹' {χ 0}
    Continuous χ → (∀ (g : G) y, χ (g • y) = χ y) →
    N = (⋃ a, orbit G (x a)) ∪ ⋃ j, orbit G (z j) →
    (∀ a, IsClosed (N \ orbit G (x a))) →
    (∀ a b, x a ∈ orbit G (x b) → a = b) → (∀ a j, x a ∉ orbit G (z j)) →
    (∀ a, QuotientOrbital μ (x a) (D.regular a)) → (∀ j, QuotientOrbital μ (z j) (D.lower j)) →
    (∀ a, OrbitModulus F G (x a) D.dim) → (∀ j, OrbitModulus F G (z j) (D.lowerDim j)) →
    GermPreparation.{g,i,v,o,k,r} μ D x χ

end Langlands.Endoscopy.Generic
