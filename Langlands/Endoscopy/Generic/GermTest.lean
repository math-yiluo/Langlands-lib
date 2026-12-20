import Langlands.Endoscopy.Generic.RegularTest
import Langlands.Endoscopy.Tempered.OrdinaryCoefficientStatement
import Langlands.Endoscopy.Tempered.OrbitalSeparationStatement

/-! # Regular comparisons from local character germs -/

noncomputable section
open scoped Topology
namespace Langlands.Endoscopy.Generic
open Tempered MeasureTheory HarmonicAnalysis HarmonicAnalysis.UnitConjugation Filter Whittaker
  QuotientIntegration MulAction ActionOrbital

universe g h i j v w o p k l r s

variable {F : Type} [Field F] [CharZero F] [ValuativeRel F]
  [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {ψ : UnitaryAdditiveCharacter F}
  {G : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
  [MeasurableSpace G] [BorelSpace G] {μ : Measure G} [μ.IsHaarMeasure]
  {I : Type i} {π : CharacterFamily.{g,i,v} G I} {O : Type o} [Fintype O]

/-- One local character germ, including its Fourier and orbit coordinates.
The chart sends zero to the identity. -/
structure GermModel (ψ : UnitaryAdditiveCharacter F) (μ : Measure G) [μ.IsHaarMeasure]
    (π : CharacterFamily.{g,i,v} G I) (O : Type o) [Fintype O] where
  Y : Type
  [add : AddCommGroup Y]
  [module : Module F Y]
  [finite : FiniteDimensional F Y]
  [top : TopologicalSpace Y]
  [moduleTop : IsModuleTopology F Y]
  [meas : MeasurableSpace Y]
  [borelY : BorelSpace Y]
  [act : MulAction G Y]
  β : LinearMap.BilinForm F Y
  symm : β.IsSymm
  nondeg : β.Nondegenerate
  dY : AdditiveHaarMeasure Y
  D : CharacterGerm.{i,0,o,k} I Y O
  x : O → Y
  e : OpenPartialHomeomorph Y G
  zero : 0 ∈ e.source
  one : e 0 = 1
  germ : D.AtOne μ π e (pairingFourierSB ψ symm nondeg dY)
  reg : ∀ a, SquareHomogeneous F (D.regular a) D.dim
  lower : ∀ b, SquareHomogeneous F (D.lower b) (D.lowerDim b)

namespace GermModel
attribute [instance] add module finite top moduleTop meas borelY act
variable (A : GermModel.{g,i,v,o,k} ψ μ π O)

/-- Pairwise disjoint regular orbits with their nonzero orbital measures. -/
def Orbital : Prop :=
  ContinuousSMul G A.Y ∧
  ∃ (_ : ∀ a, MeasurableSpace (LeftQuotient (stabilizer G (A.x a))))
    (_ : ∀ a, OpensMeasurableSpace (LeftQuotient (stabilizer G (A.x a))))
    (ν : ∀ a, Measure (LeftQuotient (stabilizer G (A.x a)))),
    (∀ a, IsFiniteMeasureOnCompacts ((ν a).map (orbitFunction G (A.x a) id))) ∧
    (∀ a b, A.x a ∈ orbit G (A.x b) → a = b) ∧ (∀ a, ν a ≠ 0) ∧
    ∀ a (φ : SchwartzBruhat A.Y), A.D.regular a φ = orbitalIntegral G (A.x a) (ν a) φ

/-- Isolation and lattice data for one Whittaker orbit, with multiplicity
at most one for each individual representation. -/
def AtOrbit (a : O) (U : Subgroup G) (χ : U →* ℂˣ) : Prop :=
  letI := t2Space_of_finiteDimensional F A.Y
  (∀ b, b ≠ a → A.x a ∉ (A.D.regular b).support) ∧
  (∀ j, A.x a ∉ (A.D.lower j).support) ∧
  WhittakerLattices.{g,0,0,r} μ U χ ψ A.symm A.nondeg A.dY A.e (A.x a) (A.D.regular a) A.D.dim ∧
  ∀ i, ∀ Ω ℓ : functionals U χ (π.rep i), Ω.val ≠ 0 → ∃ b : ℂ, ℓ = b • Ω

/-- A sequence of charts for the normalized square dilations. -/
def Scaled (t : ℕ → Fˣ) (C : ℕ → SchwartzBruhat A.Y → SchwartzBruhat G) : Prop :=
  (∀ φ, ∀ᶠ n in atTop, InChart A.e (regularDilation A.D.dim (t n) φ) (C n φ)) ∧
  ∀ φ, ∀ V ∈ 𝓝 (1 : G), ∀ᶠ n in atTop, Function.support (C n φ) ⊆ V

def expansion (t : ℕ → Fˣ) (C : ℕ → SchwartzBruhat A.Y → SchwartzBruhat G) :=
  A.D.onCharts (pairingFourierSB ψ A.symm A.nondeg A.dY) (fun n => dilationRadius (t n)) C

end GermModel

variable {H : Type h} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  [T2Space H] [LocallyCompactSpace H] [TotallyDisconnectedSpace H]
  [MeasurableSpace H] [BorelSpace H] {ν : Measure H} [ν.IsHaarMeasure]
  {J : Type j} {σ : CharacterFamily.{h,j,w} H J} {P : Type p} [Fintype P]
  {M : SchwartzBruhat G → SchwartzBruhat H → Prop}
  {U : Subgroup G} {χ : U →* ℂˣ} {U' : P → Subgroup H} {χ' : ∀ a, U' a →* ℂˣ}

/-- Data before extracting regular coefficients. The matching hypotheses
apply to charts transporting the two normalized square dilations. -/
structure GermComparison (ψ : UnitaryAdditiveCharacter F) (μ : Measure G) [μ.IsHaarMeasure]
    (ν : Measure H) [ν.IsHaarMeasure] (π : CharacterFamily.{g,i,v} G I)
    (σ : CharacterFamily.{h,j,w} H J) (M : SchwartzBruhat G → SchwartzBruhat H → Prop)
    (U : Subgroup G) (χ : U →* ℂˣ) (O : Type o) [Fintype O]
    {P : Type p} [Fintype P] (U' : P → Subgroup H) (χ' : ∀ a, U' a →* ℂˣ) where
  A : GermModel.{g,i,v,o,k} ψ μ π O
  B : GermModel.{h,j,w,p,l} ψ ν σ P
  r₀ : O
  source : GermModel.AtOrbit.{g,i,v,o,k,r} A r₀ U χ
  target : ∀ a, GermModel.AtOrbit.{h,j,w,p,l,s} B a (U' a) (χ' a)
  orbital : A.Orbital
  forms : WeilData ψ A.β B.β
  kottwitz : forms.Kottwitz
  Δ : O → ℂ
  orbit : Δ r₀ = normalizedNilpotentFactor forms.Δw forms.Δopp 1
  t : ℕ → Fˣ
  tendsto : Tendsto (fun n => (t n : F)) atTop (𝓝 0)
  L : SchwartzBruhat A.Y → SchwartzBruhat B.Y → Prop
  transfer : ∀ C C', A.Scaled t C → B.Scaled t C' →
    Transfers (A.expansion t C) (B.expansion t C') M L (fourierTransferFactor ψ A.β B.β) Δ

namespace GermComparison
variable [Fintype I] [Fintype J]
  (D : GermComparison.{g,h,i,j,v,w,o,p,k,l,r,s} ψ μ ν π σ M U χ O U' χ')
  (C : ℕ → SchwartzBruhat D.A.Y → SchwartzBruhat G)
  (C' : ℕ → SchwartzBruhat D.B.Y → SchwartzBruhat H)

/-- The properties of a particular chart pair needed in the regular test. -/
structure Realized : Prop where
  scaled : D.A.Scaled D.t C
  scaled' : D.B.Scaled D.t C'
  expands : Expands μ π (D.A.expansion D.t C)
  expands' : Expands ν σ (D.B.expansion D.t C')
  independent : LinearIndependent ℂ
    (fun a => (D.A.D.regular a).comp (D.A.expansion D.t C).fourier)
  whittaker : ∀ i, D.A.D.coeff i D.r₀ = indicator (Nontrivial (functionals U χ (π.rep i)))
  whittaker' : ∀ a j, D.B.D.coeff j a =
    indicator (Nontrivial (functionals (U' a) (χ' a) (σ.rep j)))

/-- The comparison on these very charts, with no change of field or Fourier transform. -/
def test (hD : D.Realized C C') : RegularTest.{g,h,i,j,v,w,o,p,k,l} μ ν π σ M U χ U' χ' where
  F := F
  ψ := ψ
  Y := D.A.Y
  Z := D.B.Y
  β := D.A.β
  β' := D.B.β
  forms := D.forms
  kottwitz := D.kottwitz
  O := O
  r₀ := D.r₀
  A := D.A.expansion D.t C
  B := D.B.expansion D.t C'
  L := D.L
  Δ := D.Δ
  orbit := D.orbit
  source := hD.expands
  target := hD.expands'
  transfer := D.transfer C C' hD.scaled hD.scaled'
  independent := hD.independent
  whittaker := hD.whittaker
  whittaker' := hD.whittaker'
end GermComparison

/-- Realization in the same field and with charts from the given germs. -/
def GermTestStatement : Prop :=
  ∀ {F : Type} [Field F] [CharZero F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] (ψ : UnitaryAdditiveCharacter F)
    {G : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G] [SigmaCompactSpace G]
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure]
    [μ.Regular] [μ.IsMulRightInvariant]
    {H : Type h} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [T2Space H] [LocallyCompactSpace H] [TotallyDisconnectedSpace H]
    [MeasurableSpace H] [BorelSpace H] (ν : Measure H) [ν.IsHaarMeasure]
    [ν.Regular] [ν.IsMulRightInvariant]
    {I : Type i} [Fintype I] {J : Type j} [Fintype J]
    (π : CharacterFamily.{g,i,v} G I) (σ : CharacterFamily.{h,j,w} H J)
    (M : SchwartzBruhat G → SchwartzBruhat H → Prop)
    (U : Subgroup G) (χ : U →* ℂˣ) {O : Type o} [Fintype O]
    {P : Type p} [Fintype P] (U' : P → Subgroup H) (χ' : ∀ a, U' a →* ℂˣ)
    (D : GermComparison.{g,h,i,j,v,w,o,p,k,l,r,s} ψ μ ν π σ M U χ O U' χ'),
    ∃ (C : ℕ → SchwartzBruhat D.A.Y → SchwartzBruhat G)
      (C' : ℕ → SchwartzBruhat D.B.Y → SchwartzBruhat H),
      D.Realized C C'

end Langlands.Endoscopy.Generic
