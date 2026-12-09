import Langlands.Representation.RealReductive.Bridge.HarrisIdentityComponentData
import Langlands.Representation.RealReductive.HarishChandraModule
import Langlands.Representation.RealReductive.RegularCharacter

/-!
# The descent of Harish-Chandra's compact Cartan formula from `G⁰` to `H`

Harish-Chandra's compact Cartan character formula is stated for a linear real reductive group
of inner type with connected `⁰G`, on `⁰G`. For the Harris similitude group it is applied to
the identity component `R° = (harrisSimilitude D C).identityComponent`, whose `⁰G°` is the
multiplier-one group `H = ker ν`, with `S° = R°.zeroReductive` the real reductive structure on
`⁰G°`. Three statements carry the result over to the Harris setting of
`HarrisMultiplierOneCompactCartanCharacterExistenceStatement`:

* `HarrisIdentityComponentTransferStatement D C`: for an irreducible `(𝔤, K)`-summand `S` of
  a Harris discrete series `P`, the action of `G⁰` on the Hilbert closure of `S`
  (`harrisIdentityComponentRepresentation`) is irreducible and square integrable on `⁰G°`
  for the transported Haar measure, the positive real scalars act by a continuous
  character, and every regular character function of this action on `⁰G°` is, read on `H`,
  a regular character function of the multiplier-one action `harrisSummandAction` for the
  Harris test functions.
* `HarrisIdentityComponentTorusStatement D C`: the diagonal torus
  `harrisIdentityComponentTorus D C` is a compact Cartan subalgebra of the Lie algebra of
  `S°`, and a regular Harish-Chandra parameter `λ` on it is given by a coordinate weight
  `lamH` (`IsHarrisTorusWeight`) whose blocks have distinct entries and differ from
  `((n - 1)/2 - c)_c` by integers; and if a function satisfies Harish-Chandra's formula of
  parameter `λ` on the compact Cartan subgroup of `S°`, then it takes at every element of `H`
  whose matrices are diagonal with distinct entries `d` the value of the formula in diagonal
  coordinates of `HarrisMultiplierOneCompactCartanCharacterExistenceStatement`.
* `HarrisIdentityComponentInfinitesimalCharacterStatement D C`: if the Harish-Chandra module
  of the restriction to `⁰G°` of the action on the closure of `S` has the infinitesimal
  character of a parameter `λ` given by `lamH`, then the Gelfand central elements of the block
  `τ` act on `S` by the lower Verma central character of the weight `lamH τ + ρ`.

`HarrisIdentityComponentDescentStatement D C` is their conjunction.
-/

noncomputable section

open Algebra NumberField MeasureTheory MeasureTheory.Measure Set Filter Topology
open scoped Classical TensorProduct

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.RealReductive.Bridge

open Langlands.Archimedean Langlands.Archimedean.HarishChandraPair
open Langlands.Shimura Langlands.Shimura.KottwitzReal

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w h

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [NumberField.IsTotallyReal E]
  [Field F] [NumberField F] [NumberField.IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

local notation "σ" => D.rationalInvolution
local notation "G" => AlgebraInvolution.Points σ ℝ
local notation "G₁" => ↥(normOne σ)
local notation "H" => ↥(multiplier σ).ker
local notation "I" => (E →+* ℝ)
local notation "ε" => (-1 : ℂ) ^ (n - 1)
local notation "hn" => Nat.zero_lt_of_lt D.rank_gt_one
local notation "j" => (harrisPacketUnitaryPairInclusion D C).lieHom
local notation "lift" => UniversalEnvelopingAlgebra.lift ℂ
local notation "R°" => (harrisSimilitude D C).identityComponent
local notation "S°" =>
  (harrisSimilitude D C).identityComponent.zeroReductive (isInnerType_harrisIdentityComponent D C)
local notation "e" => harrisIdentityComponentZeroGroupEquiv D C

private local instance : MeasurableSpace (multiplier D.rationalInvolution).ker := borel _
private local instance : BorelSpace (multiplier D.rationalInvolution).ker := ⟨rfl⟩
private local instance [Module.Finite ℚ A] :
    MeasurableSpace (harrisSimilitude D C).identityComponent.zeroGroup := borel _
private local instance [Module.Finite ℚ A] :
    BorelSpace (harrisSimilitude D C).identityComponent.zeroGroup := ⟨rfl⟩

/-- **Transfer of the summand to the identity component.** Let `P` be a Harris discrete series
with central character `χ⁻¹` and `S` an irreducible `(𝔤, K)`-submodule of its compact-finite
vectors. Then the action `π°` of `G⁰` on the Hilbert closure of `S`
(`harrisIdentityComponentRepresentation`) is irreducible and a discrete series of `R°` for the
Haar measure `μ°` on `⁰G°` transported from `μ` (`harrisIdentityComponentZeroMeasure`), the
split component of `R°` acts by `η⁻¹` for a continuous character `η`, and for every regular
character function `Θ` of `π°` on `⁰G°` (`IsRegularCharacterFunction`), the function
`g ↦ Θ(g)` on `H ≃ ⁰G°` is a regular character function of the multiplier-one action
`harrisSummandAction` (`IsMultiplierOneRegularCharacter`). -/
def HarrisIdentityComponentTransferStatement : Prop :=
  letI : Module.Finite ℚ A := D.finite_rat
  ∀ (χ : Subgroup.center G →* ℂˣ) (μ : Measure G₁), μ.IsHaarMeasure →
    ∀ (P : RealRepresentation.{u,v,w,h} D C) (hP : P.IsDiscreteSeries μ)
      (hχ : KottwitzReal.HasCentralCharacter σ P.linearAction χ⁻¹)
      (S : Submodule ℂ P.finitePart.toSubmodule)
      (hK : ∀ k x, x ∈ S → P.compactAction k x ∈ S) (hL : ∀ X x, x ∈ S → P.lie X x ∈ S),
      IsIrreducibleGKModule (restrictCompactAction P.compactAction S hK)
        (restrictLieAction P.lie S hL) →
        let π := harrisIdentityComponentRepresentation P hP.1 hχ S hK hL
        let μ₀ := harrisIdentityComponentZeroMeasure D C μ
        π.IsIrreducible ∧ IsDiscreteSeries R° π μ₀ ∧
          ∃ η : (R°).splitComponent →* ℂˣ, Continuous η ∧
            (∀ (a : (R°).splitComponent) (x : π.Space),
              π.action (a : Subgroup.connectedComponentOfOne G) x = (↑((η a)⁻¹) : ℂ) • x) ∧
            ∀ Θ : (R°).zeroGroup → ℂ, IsRegularCharacterFunction π η μ₀ Θ →
              IsMultiplierOneRegularCharacter D C
                (fun g => harrisSummandAction P hP.1 hχ S hK hL g) μ χ
                (fun g => Θ ((e).symm g))

/-- **The diagonal torus.** The diagonal torus `𝔱 = harrisIdentityComponentTorus D C` is a
compact Cartan subalgebra of the Lie algebra of `S°`. Let `λ` be a regular Harish-Chandra
parameter on `𝔱`. Then there is a coordinate weight `lamH` giving `λ`
(`IsHarrisTorusWeight`), in every block `lamH τ` has distinct entries and differs from
`((n - 1)/2 - c)_c` by an integral weight, and every function `Θ` on `⁰G°` satisfying
Harish-Chandra's formula of parameter `λ` on the compact Cartan subgroup of `S°`
(`IsDiscreteSeriesCharacterFormula`) takes, at every `g ∈ H` whose matrices are diagonal with
distinct entries `d`, the value
`(-1)^(n-1) Σ_{w ∈ W_K} det(w) ξ_{w lamH - δ}(d) / ∏_{α > 0} (1 - ξ_{-α}(d))` of
`HarrisMultiplierOneCompactCartanCharacterExistenceStatement` at the point `g` of `⁰G°`. -/
def HarrisIdentityComponentTorusStatement : Prop :=
  letI : Module.Finite ℚ A := D.finite_rat
  letI : Fintype (E →+* ℝ) := Fintype.ofFinite I
  (S°).IsCompactCartan (harrisIdentityComponentTorus D C) ∧
  ∀ lam : harrisIdentityComponentTorus D C →ₗ[ℝ] ℂ,
    (S°).IsHarishChandraParameter (harrisIdentityComponentTorus D C) lam →
    (S°).IsRegularParameter (harrisIdentityComponentTorus D C) lam →
    ∃ lamH : I → Fin n → ℝ, IsHarrisTorusWeight D C lam lamH ∧
      (∀ τ, Function.Injective (lamH τ)) ∧
      (∀ τ c, ∃ m : ℤ, lamH τ c = (m : ℝ) + (((n : ℝ) - 1) / 2 - (c.val : ℝ))) ∧
      ∀ Θ : (R°).zeroGroup → ℂ,
        (S°).IsDiscreteSeriesCharacterFormula (harrisIdentityComponentTorus D C) lam
          (fun g => Θ g) →
        ∀ (g : H) (d : I → Fin n → ℂˣ), (∀ τ, Function.Injective (d τ)) →
          (∀ τ, pointMatrices D C g.val τ = Matrix.diagonal (fun i => (d τ i : ℂ))) →
          Θ ((e).symm g) = ε * (∑ k : harrisSignatureWeylSubgroup C.distinguished (hn),
              harrisWeylSign ℂ k.val *
                harrisTorusCharacter
                  (fun τ c => lamH τ ((k.val τ).symm c) - harrisPositiveHalfSum lamH τ c)
                  (fun τ c => (d τ c : ℂ))) /
            harrisPositiveRootProduct lamH (fun τ c => (d τ c : ℂ))

/-- **The infinitesimal character on the summand.** Let `S` be a `(𝔤, K)`-stable subspace of
the compact-finite vectors of a Harris representation `P` unitary on `|ν| = 1` with a central
character, and `δ` the restriction to `⁰G°` of the action of `G⁰` on the Hilbert closure of
`S` (`harrisIdentityComponentZeroRepresentation`). Let `(ρ, dπ)` be the Harish-Chandra module
of `δ` for `S°` on which the centre of the enveloping algebra acts by a character `χ'` that is
the infinitesimal character of the parameter `λ` on the diagonal torus, with respect to the
positive roots of `λ` (`IsInfinitesimalCharacterOfParameter`), and let `λ` be given by the
coordinate weight `lamH`. Then for every block `τ` the Gelfand central element `gel n k` acts
on `S`, through the matrix chart `j` of the multiplier-one Lie algebra, by the lower Verma
central character of the weight `lamH τ - c + (n - 1)/2`. -/
def HarrisIdentityComponentInfinitesimalCharacterStatement : Prop :=
  letI : Module.Finite ℚ A := D.finite_rat
  letI : Fintype (E →+* ℝ) := Fintype.ofFinite I
  ∀ (P : RealRepresentation.{u,v,w,h} D C) (hP : P.IsUnitaryOnNormOne)
    (χ : Subgroup.center G →* ℂˣ) (hχ : KottwitzReal.HasCentralCharacter σ P.linearAction χ)
    (S : Submodule ℂ P.finitePart.toSubmodule)
    (hK : ∀ k x, x ∈ S → P.compactAction k x ∈ S) (hL : ∀ X x, x ∈ S → P.lie X x ∈ S),
    let δ := harrisIdentityComponentZeroRepresentation P hP hχ S hK hL
    let ι := (S°).compactPartInclusion (harrisIdentityComponentTorus D C)
    ∀ (lam : harrisIdentityComponentTorus D C →ₗ[ℝ] ℂ) (lamH : I → Fin n → ℝ),
      IsHarrisTorusWeight D C lam lamH →
    ∀ (ρ : Representation ℂ (S°).maximalCompact (harishChandraSpace (S°) δ.toFrechet))
      (dπ : (S°).complexLieAlgebra →ₗ⁅ℂ⁆
        Module.End ℂ (harishChandraSpace (S°) δ.toFrechet))
      (χ' : (S°).envelopingCenter →ₐ[ℂ] ℂ),
      IsHarishChandraModuleOf (S°) δ.toFrechet ρ dπ →
      (S°).IsInfinitesimalCharacterOfParameter (harrisIdentityComponentTorus D C)
        ((· ∘ₗ ι) '' (S°).positiveRootsOfForm (harrisIdentityComponentTorus D C) lam)
        (lam ∘ₗ ι) 0 χ' →
      (∀ z : (S°).envelopingCenter, Langlands.Archimedean.envelopingAction dπ z =
        algebraMap ℂ (Module.End ℂ (harishChandraSpace (S°) δ.toFrechet)) (χ' z)) →
      ∀ (τ : I) (k : ℕ), lift ((restrictLieAction P.lie S hL).comp j)
          (harrisUnitaryBlockEnvelopingInclusion τ (VermaCentral.gel n k)) =
        VermaShifted.character n
            (fun c => ((lamH τ c : ℝ) : ℂ) - (c.val : ℂ) + ((n : ℂ) - 1) / 2)
          ⟨VermaCentral.gel n k, VermaCentral.gel_mem_center n k⟩ • 1

/-- **The descent statements** from `G⁰` to `H`: the transfer of the summand, the diagonal
torus and the infinitesimal character on the summand. -/
def HarrisIdentityComponentDescentStatement : Prop :=
  HarrisIdentityComponentTransferStatement.{u,v,w,h} D C ∧
    HarrisIdentityComponentTorusStatement D C ∧
    HarrisIdentityComponentInfinitesimalCharacterStatement.{u,v,w,h} D C

end Langlands.RealReductive.Bridge
