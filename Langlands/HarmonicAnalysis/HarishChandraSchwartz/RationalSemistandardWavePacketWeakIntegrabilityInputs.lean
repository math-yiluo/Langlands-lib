import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardWavePacketWeakIntegralInputs
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardLeviSourceWeights

/-! # Inputs of the convergence of the common-Levi weak-term integral

Waldspurger's proof of VI.4.1(ii) (p. 310) shows that the weak integrand
`e'(u') = ∫_O μ(ω) (ρ(u') E^G_P ψ_ω)^w_{P̄'}(m) dω` is integrable on the radical `U'` of a
parabolic `P'` with the same Levi `M` as `P`. He writes `u' = m_{P̄'}(u') ū k` along the
opposite parabolic `P̄'` and a compact `K`, bounds the orbit integral of the weak constant
terms by `c Ξ^M(m m_{P̄'}(u')) (1 + σ(m m_{P̄'}(u')))^{-r}` (VI.3 (5)), and integrates
`δ_{P̄'}(m_{P̄'}(u'))^{1/2}` times this bound over `U'` (Lemma II.4.3).

This module states these two inputs as propositions:

* `CommonLeviWeakPacketDecayStatement`: the orbit integral of the weak constant terms along
  `P̄'` decreases rapidly on the common Levi (VI.3 (5));
* `OppositeIwasawaLeviWeightIntegrabilityStatement`: the weight
  `δ_{P̄'}(z)^{1/2} Ξ^M(m z) (1 + σ(m z))^{-e}`, read at the Levi factor `z` of any
  factorization `u = z n k` along `P̄'` and `K`, is bounded by an integrable function of
  `u ∈ U'` (Lemmas II.4.3, II.3.4 and II.1.2).

It proves neither statement.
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

local instance weakIntegrabilityModelAffine {p : SemistandardSpectralIndex i}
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

variable [∀ p, BorelSpace (levi p ⧸ (chosenLeviModel p).splitCenter (a p))]
  [∀ p, IsAffine (T p).X.left] [∀ p, (rationalPoints.map (a p)).range.Normal]
  (hindex : ∀ p, (RenardCartan.splitValuationImage (a p)).FiniteIndex)
  (Q : ∀ t : Theta, OrbitPacketData (C.presentation t.1) (base a ha mu t))

variable {ν : cocharacterLattice S} {K : OpenSubgroup (rationalPoints G)}
  (hK : IsCompact (K : Set (rationalPoints G)))
  (hPK : IsIwasawaPair (standardParabolicPoints i ν ∅) K.toSubgroup)
  {N : ℕ} [Nonempty (Fin N)] (ρ : MatrixRepresentation G (Fin N))
  (hi : IsMaximalSplitTorus i)

/-- **Rapid decay of the weak-term packet on the common Levi** (Waldspurger VI.3 (5), p. 304,
in the case of a parabolic with the same Levi, as used on p. 310). Under the hypotheses of
`CommonLeviConstantTermStatement`, let `τ` be a unit with `τⁿ → 0`, `t` a component, `q` an
index with the same literal Levi `M`, and `s` a model of `M` carrying the trace of `K`, with
its spherical function `Ξ^M = s.model.literalXi`. For every section `Y` and every real `r`
there is `c` such that for every `x ∈ M`,
`|∫_O μ(ω) (E^G_P Y_ω)^w_{P̄'}(x) dω| ≤ c Ξ^M(x) (1 + σ(x))^{-r}`, where `P̄' = P(χ⁻¹)` is the
opposite parabolic of the presenting cocharacter `χ` of `q` and `σ` is the height of `ρ`. -/
def CommonLeviWeakPacketDecayStatement : Prop :=
  IsGenericCocharacter i ν → IsClosedSubgroup ρ → WeakExpansion.IsSpecialVertexCompact ν hi K →
  SourceCompactCompatibility hG a ha mu d C.presentation Q (nu := ν) (K := K) →
  (∀ p, SourceLeviQuotientHaar a mu (K := K) p) →
  ComponentSchwartzMembershipStatement hG a ha mu d C.presentation hindex Q hK hPK ρ →
  ∀ τ : Fˣ, Tendsto (fun n : ℕ => (τ : F) ^ n) atTop (𝓝 0) →
  ∀ (t : Theta) (q : SemistandardSpectralIndex i), q.levi = t.1.levi →
    ∀ (s : SemistandardLeviCompactTrace q K ν) (Y : Sections t) (r : ℝ), ∃ c : ℝ,
      ∀ x : levi q,
        ‖∫ ω, GlobalForm.componentDensity hG a ha mu C.presentation Q t ω *
            oppositeWeakConstantTerm (C.presentation q) τ (C.componentCoefficient t Y ω) x
          ∂GlobalSynthesis.componentOrbitMeasure a ha mu hindex t‖ ≤
          c * s.model.literalXi s.isCompact s.iwasawa x *
            (1 + rationalHeight (F := F) ρ (x : rationalPoints G)) ^ (-r)

variable (hG ν) in
/-- **Integrable majorant of the opposite Iwasawa weight on the radical** (Waldspurger
Lemma II.4.3, p. 261, for the semi-standard parabolic `P̄'` as allowed by the remark after
Proposition II.4.5, p. 263, combined with Lemmas II.3.4 and II.1.2). Let `ν` be generic, `ρ` a
closed matrix representation with height `σ`, and `K` the compact of a special vertex. For every
index `q` with presenting cocharacter `χ` and every model `s` of the literal Levi `M'` carrying
the trace of `K`, with spherical function `Ξ^{M'} = s.model.literalXi`, there is `e` such that
for every `m ∈ M'` some function `w`, integrable on the radical `U'` of `q` for its Haar measure
normalized by `K`, satisfies
`δ_{P̄'}(z)^{1/2} Ξ^{M'}(m z) (1 + σ(m z))^{-e} ≤ w(u)` whenever `u = z n k` with `u ∈ U'`,
`z ∈ M'`, `n` in the radical `Ū' = U(χ⁻¹)(F)` of the opposite parabolic `P̄' = P(χ⁻¹)` and
`k ∈ K`. Here `δ_{P̄'}(z)^{1/2}` is the absolute value of the half modulus
`Jacquet.dynamicHalfModulus` of `P(χ⁻¹)`. -/
def OppositeIwasawaLeviWeightIntegrabilityStatement : Prop :=
  IsGenericCocharacter i ν → IsClosedSubgroup ρ → WeakExpansion.IsSpecialVertexCompact ν hi K →
  ∀ (q : SemistandardSpectralIndex i) (r : CocharacterPresentation hG q)
    (s : SemistandardLeviCompactTrace q K ν),
    ∃ e : ℝ, ∀ m : levi q, ∃ w : radical q → ℝ,
      Integrable w (subgroupCompactOpenHaar K hK (radical q) (isClosed_radical q)) ∧
      ∀ (u : radical q) (z : levi q) (n k : rationalPoints G),
        n ∈ BruhatTits.DynamicUnipotentContainment.unipotentPoints
          (Dynamic.inverseCocharacter r.hom) →
        k ∈ K → (z : rationalPoints G) * n * k = u →
        ‖Jacquet.dynamicHalfModulus (Dynamic.inverseCocharacter r.hom)
            ⟨(z : rationalPoints G), levi_le_oppositeDynamicLevi r z.2⟩‖ *
          s.model.literalXi s.isCompact s.iwasawa (m * z) *
          (1 + rationalHeight (F := F) ρ ((m * z : levi q) : rationalPoints G)) ^ (-e) ≤ w u

end Langlands.HarishChandraSchwartz.RationalSemistandard.WavePacketPairing
