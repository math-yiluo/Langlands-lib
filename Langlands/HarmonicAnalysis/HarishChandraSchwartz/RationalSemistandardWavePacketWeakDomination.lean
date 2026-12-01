import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardWavePacketWeakRegularization
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardWavePacketWeakIntegralInputs

/-! # Domination of the common-Levi weak terms by a Levi weight

Waldspurger's proof of the absolute convergence of the double integrals (7) in VI.4.1(ii)
(printed p. 310) bounds the weak constant terms `(E^G_P ψ_ω)^w_{P̄'}` along the opposite
parabolic by `c Ξ^{M'}` on the common Levi `M'` (Proposition V.1.1, Corollary V.2.3 and
Corollary III.1.2) and integrates `δ_{P̄'}(m_{P̄'}(u))^{1/2+ε} Ξ^{M'}(m m_{P̄'}(u))` over the
radical `U'` (Lemmas II.3.4 and II.4.3). This module defines the Levi component
`m_{P̄'}(g)` of the chosen Iwasawa factorization along `P̄'` as a point of the literal Levi of
the index and states the two estimates for an unspecified nonnegative weight on that Levi
(`CommonLeviWeakTermDominationStatement`). It does not prove the statement.
-/

noncomputable section

set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

universe u uV

open AlgebraicGeometry CategoryTheory MeasureTheory Filter Topology
open scoped CategoryTheory.MonObj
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
  [LocallyOfFiniteType G.X.hom] {i : S.toGrp ⟶ G} {hG : IsConnectedReductive G}

section Levi

variable {q : SemistandardSpectralIndex i} (r : CocharacterPresentation hG q)
  (K : OpenSubgroup (rationalPoints G))

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [IsAffineHom G.X.hom]
  [LocallyOfFiniteType G.X.hom] in
/-- The Levi `Z(χ⁻¹)(F)` of the opposite dynamic parabolic `P(χ⁻¹)` lies in the literal Levi
`M' = Z(χ)(F)` of `q`, for a presenting cocharacter `χ` of `q`. With
`levi_le_oppositeDynamicLevi` the two subgroups are equal. -/
theorem oppositeDynamicLevi_le_levi :
    (Dynamic.centralizer (Dynamic.inverseCocharacter r.hom)).carrier
        (Over.mk (𝟙 (Spec (CommRingCat.of F)))) ≤ levi q := by
  intro g hg
  rw [Dynamic.centralizer_inverseCocharacter, r.levi_eq] at hg
  exact hg

/-- **The Levi component `m_{P̄'}(g)` of the opposite Iwasawa factorization.** Write
`g = p k` with `p` in the opposite dynamic parabolic `P̄' = P(χ⁻¹)` and `k` in `K` as chosen
from `hFactor`, and `p = m ū` with `m` in the Levi `Z(χ⁻¹)(F)` and `ū` in the radical
`Ū' = U(χ⁻¹)(F)`. This is `m`, as a point of the literal Levi `M'` of `q`. The modulus
`oppositeIwasawaModulus` is the modulus of conjugation by this point on `Ū'`. -/
def oppositeIwasawaLevi (hFactor : OppositeIwasawaFactorization r K) (g : rationalPoints G) :
    levi q :=
  Subgroup.inclusion (oppositeDynamicLevi_le_levi r)
    (sourceIwasawaCoordinates
      (dynamic_isSemidirectDecomposition (Dynamic.inverseCocharacter r.hom)
        (Over.mk (𝟙 (Spec (CommRingCat.of F)))))
      (continuous_dynamic_projection F G (Dynamic.inverseCocharacter r.hom)) K hFactor g).1

end Levi

variable {T : SemistandardSpectralIndex i → CommGroupScheme (Spec (CommRingCat.of F))}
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

/-- **Domination of the weak terms by a Levi weight** (Waldspurger VI.4.1, proof of (ii),
the absolute convergence of (7) on printed p. 310). Under the hypotheses of
`CommonLeviConstantTermStatement`, for every unit `τ` with `τⁿ → 0`, every component `t`,
every index `q` with the same literal Levi `M'` and every Iwasawa factorization along the
opposite parabolic `P̄'`, there is a nonnegative function `Φ` on `M'` such that

* for every section `Y` there is `c` with `|μ(ω) (E^G_P Y_ω)^w_{P̄'}(x)| ≤ c Φ(x)` for every
  orbit point `ω` and every `x ∈ M'`, where `μ` is the packet density and the weak constant
  term is `oppositeWeakConstantTerm`;
* for every `m ∈ M'` and every `ε > 0`, the function
  `u ↦ δ_{P̄'}(m_{P̄'}(u))^{1/2+ε} Φ(m m_{P̄'}(u))` is integrable on the radical `U'` for its
  Haar measure `subgroupCompactOpenHaar`, with `δ_{P̄'}(m_{P̄'}(u))` the opposite Iwasawa
  modulus `oppositeIwasawaModulus` and `m_{P̄'}(u)` the Levi component
  `oppositeIwasawaLevi`.

Waldspurger takes `Φ = Ξ^{M'}`: the first estimate follows from Proposition V.1.1, Corollary
V.2.3 and Corollary III.1.2, the second from Lemmas II.3.4 and II.4.3. -/
def CommonLeviWeakTermDominationStatement : Prop :=
  IsGenericCocharacter i ν → IsClosedSubgroup ρ → WeakExpansion.IsSpecialVertexCompact ν hi K →
  SourceCompactCompatibility hG a ha mu d C.presentation Q (nu := ν) (K := K) →
  (∀ p, SourceLeviQuotientHaar a mu (K := K) p) →
  ComponentSchwartzMembershipStatement hG a ha mu d C.presentation hindex Q hK hPK ρ →
  ∀ τ : Fˣ, Tendsto (fun n : ℕ => (τ : F) ^ n) atTop (𝓝 0) →
  ∀ (t : Theta) (q : SemistandardSpectralIndex i), q.levi = t.1.levi →
    ∀ hFactor : OppositeIwasawaFactorization (C.presentation q) K,
      ∃ Φ : levi q → ℝ, (∀ x, 0 ≤ Φ x) ∧
        (∀ Y : Sections t, ∃ c : ℝ, ∀ (ω : GlobalForm.OrbitPoint a ha mu t) (x : levi q),
          ‖GlobalForm.componentDensity hG a ha mu C.presentation Q t ω *
              oppositeWeakConstantTerm (C.presentation q) τ (C.componentCoefficient t Y ω) x‖ ≤
            c * Φ x) ∧
        ∀ (m : levi q) (ε : ℝ), 0 < ε →
          Integrable (fun u : radical q =>
              oppositeIwasawaModulus (C.presentation q) K hFactor (u : rationalPoints G) ^
                  ((1 : ℝ) / 2 + ε) *
                Φ (m * oppositeIwasawaLevi (C.presentation q) K hFactor (u : rationalPoints G)))
            (subgroupCompactOpenHaar K hK (radical q) (isClosed_radical q))

end Langlands.HarishChandraSchwartz.RationalSemistandard.WavePacketPairing
