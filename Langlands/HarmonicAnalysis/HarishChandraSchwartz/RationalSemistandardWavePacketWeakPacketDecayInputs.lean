import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardWavePacketWeakIntegrabilityInputs
import Langlands.Representation.Plancherel.RationalOrbitSmoothFunctions
import Langlands.Representation.Plancherel.CoefficientTensors

/-! # Inputs of the rapid decay of the common-Levi weak-term packet

Waldspurger bounds the orbit integral `f^w(x) = ∫_O μ(ω) (E^G_P Y_ω)^w_{P̄'}(x) dω` of the
weak constant terms along the opposite parabolic `P̄'` of a parabolic `P'` with the same Levi
`M` as `P` by `c Ξ^M(x) (1 + σ(x))^{-r}` (VI.3 (5), p. 304). His argument has two steps:

* by Proposition V.1.1 and Corollary V.2.3, `μ(ω) (E^G_P Y_ω)^w_{P̄'}` is, for each orbit
  point `ω = χ ⊗ ω₀`, a finite sum of coefficients of the twisted discrete series
  `sχ ⊗ sω₀` of `M`, with coefficients depending smoothly on the twisting character `χ`.
  The Weyl elements `s` in the expansion satisfy `sM = M`.
* a wave packet on `M` built from one discrete series of `M` and a smooth density on the
  unitary unramified characters decreases rapidly modulo `Ξ^M` (VI.3.1 for the group `M`,
  from the Fourier estimate (4) and the coefficient bound of Corollary III.1.2).

The module states the two propositions `CommonLeviWeakTermExpansionStatement` and
`LeviDiscreteSeriesWavePacketDecayStatement`.

See `RationalSemistandardWavePacketWeakPacketDecayReduction` for the implication from
these propositions to `CommonLeviWeakPacketDecayStatement`.
-/

noncomputable section

set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

universe u uV

open AlgebraicGeometry CategoryTheory MeasureTheory Filter Topology
open scoped CategoryTheory.MonObj NNReal
open Langlands.Aubert.General Langlands.GroupScheme Langlands.Haar Langlands.Plancherel

namespace Langlands.HarishChandraSchwartz.RationalSemistandard.WavePacketPairing

open WeylOrbits WeylSections WeylDescent InvariantComparison

attribute [local instance] rationalWeightsIsAffine rationalWeightsTopology
  rationalWeightsTopologicalGroup rationalWeightsT2Field rationalWeightsLocallyCompact
  rationalWeightsMeasurableSpace rationalWeightsBorelSpace rationalInducedSecondCountable
  rationalInducedT2 rationalInducedNonarchimedean

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {S : CommGroupScheme (Spec (CommRingCat.of F))}
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  [LocallyOfFiniteType G.X.hom] {i : S.toGrp ⟶ G}

local instance weakPacketDecayModelAffine {p : SemistandardSpectralIndex i}
    {K : OpenSubgroup (rationalPoints G)} {ν : cocharacterLattice S}
    (s : SemistandardLeviCompactTrace p K ν) : IsAffineHom s.model.scheme.X.hom :=
  s.model.reductive.isAffineHom

variable {hG : IsConnectedReductive G}
  {T : SemistandardSpectralIndex i → CommGroupScheme (Spec (CommRingCat.of F))}
  {a : ∀ p, (T p).toGrp ⟶ (chosenLeviModel p).scheme} {ha : ∀ p, IsSplitComponent (a p)}
  [∀ p, ((chosenLeviModel p).splitCenter (a p)).Normal]
  [∀ p, MeasurableSpace (levi p ⧸ (chosenLeviModel p).splitCenter (a p))]
  {mu : ∀ p, Measure (levi p ⧸ (chosenLeviModel p).splitCenter (a p))}
  [∀ p, (mu p).IsHaarMeasure]
  {d : ∀ p : SemistandardSpectralIndex i, CompactData p}
  (C : WeylSectionComparisonData.{u, uV} a ha mu d hG)

set_option hygiene false in
local notation "Theta" => RationalSemistandardTheta.{u, uV} a ha mu
set_option hygiene false in
local notation "Sections" => rationalSemistandardThetaComponentSpace.{u, uV} a ha mu d
set_option hygiene false in
local notation "Model" p:max => chosenLeviModel p
set_option hygiene false in
local notation "Chars" p:max => unitaryUnramifiedCharacters (chosenLeviModel p).normCharacters
set_option hygiene false in
local notation "twistAt" t:max =>
  discreteSeriesOrbitMap ((chosenLeviModel t.1).splitCenter (a t.1))
    ((chosenLeviModel t.1).splitCenter_le_center (a t.1) (ha t.1)) (mu t.1)
    (chosenLeviModel t.1).normCharacters
    (discreteSeriesClass ((chosenLeviModel t.1).splitCenter (a t.1))
      ((chosenLeviModel t.1).splitCenter_le_center (a t.1) (ha t.1)) (mu t.1)
      (orbitRepresentative (chosenLeviModel t.1) (a t.1) (ha t.1) (mu t.1) t.2)
      (orbitRepresentative_isSquareIntegrable (chosenLeviModel t.1) (a t.1) (ha t.1)
        (mu t.1) t.2))

variable [∀ p, BorelSpace (levi p ⧸ (chosenLeviModel p).splitCenter (a p))]
  [∀ p, IsAffine (T p).X.left] [∀ p, (rationalPoints.map (a p)).range.Normal]
  (hindex : ∀ p, (RenardCartan.splitValuationImage (a p)).FiniteIndex)
  (Q : ∀ t : Theta, OrbitPacketData (C.presentation t.1) (base a ha mu t))

variable {ν : cocharacterLattice S} {K : OpenSubgroup (rationalPoints G)}
  (hK : IsCompact (K : Set (rationalPoints G)))
  (hPK : IsIwasawaPair (standardParabolicPoints i ν ∅) K.toSubgroup)
  {N : ℕ} [Nonempty (Fin N)] (ρ : MatrixRepresentation G (Fin N))
  (hi : IsMaximalSplitTorus i)

/-- **Expansion of the weak terms on the common Levi** (Waldspurger, Proposition V.1.1 and
Corollary V.2.3, as combined on p. 304 for a parabolic `P'` with the same Levi `M` as `P`).
Under the hypotheses of `CommonLeviConstantTermStatement`, let `τ` be a unit with `τⁿ → 0`,
`t` a component with base discrete series `ω₀`, `q` an index with the same literal Levi `M`,
`P̄' = P(χ⁻¹)` the opposite parabolic of the presenting cocharacter `χ` of `q`, and `Y` a
section. There are finitely many

* continuous surjective homomorphisms `θ k` from the unitary unramified characters of the
  model of `t` to those of the model of `q` (the twists `χ ↦ sχ` by Weyl elements `s` with
  `sM = M`),
* functions `φ k` on the unitary unramified characters of `q` that are smooth in the circle
  coordinates `(chosenLeviModel q).unitaryCoordinates` (the products of `μ^M(s(χ ⊗ ω₀))` with
  the coordinates of the vectors `c̃(s) Y_χ`),
* irreducible representations `π k` of `M`, square integrable modulo the split centre
  (the conjugates `sω₀`), and coefficient tensors `c k` of `π k`,

such that for every unitary unramified character `χ` of `t` and every `x ∈ M`,
`μ(χ ⊗ ω₀) (E^G_P Y_{χ ⊗ ω₀})^w_{P̄'}(x) = ∑ k, φ k (θ k χ) (θ k χ)(x) c_k(x)`.
Here `μ` is the packet density `GlobalForm.componentDensity`, `χ ⊗ ω₀` is the orbit point
`discreteSeriesOrbitMap … χ`, the weak constant term is `oppositeWeakConstantTerm`, and
`c_k(x)` is the coefficient `coefficientTensorMap (π k).obj (c k) x`. -/
def CommonLeviWeakTermExpansionStatement : Prop :=
  IsGenericCocharacter i ν → IsClosedSubgroup ρ → WeakExpansion.IsSpecialVertexCompact ν hi K →
  SourceCompactCompatibility hG a ha mu d C.presentation Q (nu := ν) (K := K) →
  (∀ p, SourceLeviQuotientHaar a mu (K := K) p) →
  ComponentSchwartzMembershipStatement hG a ha mu d C.presentation hindex Q hK hPK ρ →
  ∀ τ : Fˣ, Tendsto (fun n : ℕ => (τ : F) ^ n) atTop (𝓝 0) →
  ∀ (t : Theta) (q : SemistandardSpectralIndex i), q.levi = t.1.levi →
    ∀ Y : Sections t, ∃ (n : ℕ) (θ : Fin n → ((Chars t.1) →ₜ* (Chars q)))
      (φ : Fin n → (Chars q) → ℂ)
      (π : Fin n → IrreducibleAdmissibleRep.{0, u, uV} (k := ℂ) (G := levi q))
      (c : ∀ k, CoefficientTensor (π k).obj),
      (∀ k, Function.Surjective (θ k)) ∧
      (∀ k, IsSmoothFiniteTorusFunction (φ k ∘ (Model q).unitaryCoordinates.symm)) ∧
      (∀ k, IsSquareIntegrableModCentralSubgroup ((Model q).splitCenter (a q))
        ((Model q).splitCenter_le_center (a q) (ha q)) (π k).obj.representation (mu q)) ∧
      ∀ (χ : Chars t.1) (x : levi q),
        GlobalForm.componentDensity hG a ha mu C.presentation Q t ((twistAt t) χ) *
            oppositeWeakConstantTerm (C.presentation q) τ
              (C.componentCoefficient t Y ((twistAt t) χ)) x =
          ∑ k, φ k (θ k χ) * (((θ k χ : levi q →ₜ* ℂˣ) x : ℂˣ) : ℂ) *
            coefficientTensorMap (π k).obj (c k) x

variable (a ha mu ν K) in
/-- **Rapid decay of discrete-series wave packets on a Levi** (Waldspurger VI.3.1 for the
group `M` and its parabolic `M`, from the Fourier estimate (4) on p. 303 and Corollary
III.1.2). Let `ν` be generic, `ρ` a closed matrix representation with height `σ`, and `K` the
compact of a special vertex. Let `q` be an index with literal Levi `M`, `s` a model of `M`
carrying the trace of `K`, with spherical function `Ξ^M = s.model.literalXi`, `π` an
irreducible representation of `M` square integrable for Borel Haar measure on the
quotient by the split centre, `c` a coefficient tensor of `π`, `λ` a finite
left-invariant measure on the unitary unramified
characters of `M`, and `φ` a function on them that is smooth in the circle coordinates
`(chosenLeviModel q).unitaryCoordinates`. Then for every real `r` there is `C` such that for
every `x ∈ M`, `|∫ φ(η) η(x) c(x) dλ(η)| ≤ C Ξ^M(x) (1 + σ(x))^{-r}`, where `c(x)` is the
coefficient `coefficientTensorMap π.obj c x`. -/
def LeviDiscreteSeriesWavePacketDecayStatement : Prop :=
  IsGenericCocharacter i ν → IsClosedSubgroup ρ → WeakExpansion.IsSpecialVertexCompact ν hi K →
  ∀ (q : SemistandardSpectralIndex i) (s : SemistandardLeviCompactTrace q K ν)
    (π : IrreducibleAdmissibleRep.{0, u, uV} (k := ℂ) (G := levi q)),
    BorelSpace (levi q ⧸ (Model q).splitCenter (a q)) →
    IsSquareIntegrableModCentralSubgroup ((Model q).splitCenter (a q))
      ((Model q).splitCenter_le_center (a q) (ha q)) π.obj.representation (mu q) →
    ∀ (c : CoefficientTensor π.obj) (lam : Measure (Chars q)), IsFiniteMeasure lam →
      lam.IsMulLeftInvariant → ∀ φ : (Chars q) → ℂ,
      IsSmoothFiniteTorusFunction (φ ∘ (Model q).unitaryCoordinates.symm) →
      ∀ r : ℝ, ∃ C : ℝ, ∀ x : levi q,
        ‖∫ z, φ z * (((z : levi q →ₜ* ℂˣ) x : ℂˣ) : ℂ) * coefficientTensorMap π.obj c x
            ∂lam‖ ≤
          C * s.model.literalXi s.isCompact s.iwasawa x *
            (1 + rationalHeight (F := F) ρ (x : rationalPoints G)) ^ (-r)

end Langlands.HarishChandraSchwartz.RationalSemistandard.WavePacketPairing
