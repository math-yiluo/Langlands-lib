import Langlands.Endoscopy.Generic.Component
import Langlands.Endoscopy.Tempered.RegularCoefficientStatement
import Langlands.Endoscopy.Tempered.WeilData

/-! # The normalized regular character test for a single factorization -/

noncomputable section
open scoped Classical
namespace Langlands.Endoscopy.Generic
open MeasureTheory HarmonicAnalysis Whittaker Tempered

universe g h i j v w o p k l s

/-- Local expansion, transfer and normalization data, independent of the
packet character identity and of the generic member property. -/
structure RegularTest
    {G : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure]
    {H : Type h} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [T2Space H] [LocallyCompactSpace H] [TotallyDisconnectedSpace H]
    [MeasurableSpace H] [BorelSpace H] (ν : Measure H) [ν.IsHaarMeasure]
    {I : Type i} [Fintype I] {J : Type j} [Fintype J]
    (π : CharacterFamily.{g,i,v} G I) (σ : CharacterFamily.{h,j,w} H J)
    (M : SchwartzBruhat G → SchwartzBruhat H → Prop)
    (U : Subgroup G) (χ : U →* ℂˣ)
    {P : Type p} [Fintype P] (U' : P → Subgroup H) (χ' : ∀ r, U' r →* ℂˣ) where
  F : Type
  [field : Field F]
  [charZero : CharZero F]
  [valuation : ValuativeRel F]
  [topF : TopologicalSpace F]
  [localField : IsNonarchimedeanLocalField F]
  ψ : UnitaryAdditiveCharacter F
  Y : Type
  [addY : AddCommGroup Y]
  [moduleY : Module F Y]
  [finiteY : FiniteDimensional F Y]
  [topY : TopologicalSpace Y]
  [moduleTopY : IsModuleTopology F Y]
  Z : Type
  [addZ : AddCommGroup Z]
  [moduleZ : Module F Z]
  [finiteZ : FiniteDimensional F Z]
  [topZ : TopologicalSpace Z]
  [moduleTopZ : IsModuleTopology F Z]
  β : LinearMap.BilinForm F Y
  β' : LinearMap.BilinForm F Z
  forms : WeilData ψ β β'
  kottwitz : forms.Kottwitz
  O : Type o
  [finiteO : Fintype O]
  r₀ : O
  A : Expansion.{g,i,0,o,k} G I Y O
  B : Expansion.{h,j,0,p,l} H J Z P
  L : SchwartzBruhat Y → SchwartzBruhat Z → Prop
  Δ : O → ℂ
  orbit : Δ r₀ = normalizedNilpotentFactor forms.Δw forms.Δopp 1
  source : Expands μ π A
  target : Expands ν σ B
  transfer : Transfers A B M L (fourierTransferFactor ψ β β') Δ
  independent : LinearIndependent ℂ (fun r => (A.regular r).comp A.fourier)
  whittaker : ∀ a, A.coeff a r₀ = indicator (Nontrivial (functionals U χ (π.rep a)))
  whittaker' : ∀ r b, B.coeff b r =
    indicator (Nontrivial (functionals (U' r) (χ' r) (σ.rep b)))

attribute [instance] RegularTest.field RegularTest.charZero RegularTest.valuation
  RegularTest.topF RegularTest.localField RegularTest.addY RegularTest.moduleY
  RegularTest.finiteY RegularTest.topY RegularTest.moduleTopY RegularTest.addZ
  RegularTest.moduleZ RegularTest.finiteZ RegularTest.topZ RegularTest.moduleTopZ
  RegularTest.finiteO

/-- Equation (†) at the element used for the weights `c`. The pairings of the
endoscopic packet may depend on the Whittaker datum with fixed identity values. -/
def RegularTestStatement : Prop :=
  ∀ {G : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure]
    {H : Type h} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [T2Space H] [LocallyCompactSpace H] [TotallyDisconnectedSpace H]
    [MeasurableSpace H] [BorelSpace H] (ν : Measure H) [ν.IsHaarMeasure]
    {I : Type i} [Fintype I] {J : Type j} [Fintype J]
    (π : CharacterFamily.{g,i,v} G I) (σ : CharacterFamily.{h,j,w} H J)
    (M : SchwartzBruhat G → SchwartzBruhat H → Prop)
    (U : Subgroup G) (χ : U →* ℂˣ)
    {P : Type p} [Fintype P] (U' : P → Subgroup H) (χ' : ∀ r, U' r →* ℂˣ),
    RegularTest.{g,h,i,j,v,w,o,p,k,l} μ ν π σ M U χ U' χ' →
    ∀ {T : Type s} [One T] (d : P → J → T → ℂ) (c : I → ℂ) (t : J → ℂ),
    (∀ r b, d r b 1 = t b) →
    (∀ r, SmoothStrong (U' r) (χ' r) σ.rep (d r)) →
    (∀ f f', M f f' → σ.weighted ν t f' = π.weighted μ c f) →
    ∑ a, indicator (Nontrivial (functionals U χ (π.rep a))) * c a = 1

end Langlands.Endoscopy.Generic
