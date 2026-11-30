import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardWavePacketConstantTerm
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardOrbitIntegralTransport
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalOrbitPositiveConstantTerm
import Langlands.Representation.Jacquet.DynamicCasselmanConstantTerm

/-! # The weak-term integral in the common-Levi constant term

For an actual semistandard wave packet `f = ∫_O μ(ω) E^G_P ψ_ω dω` and a parabolic `P'` with
the same literal Levi `M`, Waldspurger's proof of VI.4.1(ii) writes the constant term
`f^{(P')}(m)` as the integral over `U'` of the packet of weak constant terms along the
opposite parabolic `P̄'`. This module defines that integrand and states the two halves of the
computation: the constant term equals the integral (`CommonLeviWeakIntegralStatement`), and the
integral equals the scaled sum over Weyl conjugates
(`CommonLeviWeakIntegralIdentityStatement`).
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

section Opposite

variable {q : SemistandardSpectralIndex i} (r : CocharacterPresentation hG q)

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [IsAffineHom G.X.hom]
  [LocallyOfFiniteType G.X.hom] in
/-- The literal Levi `M' = Z(χ)(F)` of `q` lies in the Levi `Z(χ⁻¹)(F)` of the opposite
dynamic parabolic `P(χ⁻¹)`, for a presenting cocharacter `χ` of `q`. -/
theorem levi_le_oppositeDynamicLevi :
    levi q ≤ Jacquet.dynamicLeviPoints (Dynamic.inverseCocharacter r.hom) := by
  intro g hg
  change g ∈ (Dynamic.centralizer (Dynamic.inverseCocharacter r.hom)).carrier _
  rw [Dynamic.centralizer_inverseCocharacter, r.levi_eq]
  exact hg

/-- **The weak constant term along the opposite parabolic.** For a presenting cocharacter `χ`
of `q`, a unit `τ` and a function `φ` on `G(F)`, this is the weak part, along right translation
by the powers of `χ(τ)⁻¹`, of the constant term of `φ` along the opposite dynamic parabolic
`P̄' = P(χ⁻¹)` taken along the powers of `χ(τ)⁻¹`, evaluated at a point of the literal Levi
`M'`. For a coefficient of a tempered representation and `τ` with `τⁿ → 0` this is
Waldspurger's weak constant term `φ^w_{P̄'}` (III.5); this module does not prove that agreement. -/
def oppositeWeakConstantTerm (τ : Fˣ) (φ : rationalPoints G → ℂ) (m : levi q) : ℂ :=
  weakPart (zpowersHom _ (Jacquet.dynamicCocharPoint (Dynamic.inverseCocharacter r.hom) τ))
    (Jacquet.dynamicConstantTerm (Dynamic.inverseCocharacter r.hom) τ φ)
    ⟨(m : rationalPoints G), levi_le_oppositeDynamicLevi r m.2⟩

end Opposite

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

/-- **Waldspurger's integrand `e'(u')`.** For a unit `τ`, a component `t`, an index `q`, a
section `v`, a point `m` of the literal Levi of `q` and `u` in its radical, this is
`∫_O μ(ω) (ρ(u) E^G_P ψ_ω)^w_{P̄'}(m) dω`: the orbit integral, against the packet density, of
the weak constant term along the opposite parabolic of the right translate by `u` of the orbit
coefficient. -/
def commonLeviWeakIntegrand (τ : Fˣ) (t : Theta) (q : SemistandardSpectralIndex i)
    (v : Sections t) (m : levi q) (u : radical q) : ℂ :=
  ∫ ω, GlobalForm.componentDensity hG a ha mu C.presentation Q t ω *
      oppositeWeakConstantTerm (C.presentation q) τ
        (fun g => C.componentCoefficient t v ω (g * (u : rationalPoints G))) m
    ∂GlobalSynthesis.componentOrbitMeasure a ha mu hindex t

variable {ν : cocharacterLattice S} {K : OpenSubgroup (rationalPoints G)}
  (hK : IsCompact (K : Set (rationalPoints G)))
  (hPK : IsIwasawaPair (standardParabolicPoints i ν ∅) K.toSubgroup)
  {N : ℕ} [Nonempty (Fin N)] (ρ : MatrixRepresentation G (Fin N))
  (hi : IsMaximalSplitTorus i)

set_option hygiene false in
local notation "packet" => GlobalSynthesis.componentPacket hG a ha mu d C.presentation hindex Q

/-- **The constant term as a weak-term integral** (Waldspurger VI.4.1, proof of (ii), steps
(1)–(5) and the convergence of `X^w`). Under the hypotheses of
`CommonLeviConstantTermStatement`, for every unit `τ` with `τⁿ → 0`, every component `t`, every
index `q` with the same literal Levi, every section `v` and every `m` in that Levi, the weak
integrand is integrable on the radical `U'` and the constant term of the packet at the pair of
identities is its integral. -/
def CommonLeviWeakIntegralStatement : Prop :=
  IsGenericCocharacter i ν → IsClosedSubgroup ρ → WeakExpansion.IsSpecialVertexCompact ν hi K →
  SourceCompactCompatibility hG a ha mu d C.presentation Q (nu := ν) (K := K) →
  (∀ p, SourceLeviQuotientHaar a mu (K := K) p) →
  ComponentSchwartzMembershipStatement hG a ha mu d C.presentation hindex Q hK hPK ρ →
  ∀ τ : Fˣ, Tendsto (fun n : ℕ => (τ : F) ^ n) atTop (𝓝 0) →
  ∀ (t : Theta) (q : SemistandardSpectralIndex i), q.levi = t.1.levi →
    ∀ (v : Sections t) (m : levi q),
      Integrable (commonLeviWeakIntegrand C hindex Q τ t q v m)
          (subgroupCompactOpenHaar K hK (radical q) (isClosed_radical q)) ∧
        constantTermInd (subgroupCompactOpenHaar K hK (radical q) (isClosed_radical q))
            (semistandardUnipotentModulus q) (packet t v) 1 m =
          ∫ u, commonLeviWeakIntegrand C hindex Q τ t q v m u
            ∂subgroupCompactOpenHaar K hK (radical q) (isClosed_radical q)

/-- **The weak-term integral as the Weyl sum** (Waldspurger VI.4.1, proof of (ii), the
calculation of `X^w` from Proposition V.1.1 and steps (6)–(10)). Under the hypotheses of
`CommonLeviConstantTermStatement`, for every unit `τ` with `τⁿ → 0` and every compatible system
of compact Weyl lifts, if the weak integrand is integrable on the radical `U'` then its integral
is `γ(G|M) c(G|M)²` times the orbit integral of the sum over Weyl conjugates of the normalized
comparisons at the pair of identities. -/
def CommonLeviWeakIntegralIdentityStatement : Prop :=
  IsGenericCocharacter i ν → IsClosedSubgroup ρ → WeakExpansion.IsSpecialVertexCompact ν hi K →
  SourceCompactCompatibility hG a ha mu d C.presentation Q (nu := ν) (K := K) →
  (∀ p, SourceLeviQuotientHaar a mu (K := K) p) →
  ComponentSchwartzMembershipStatement hG a ha mu d C.presentation hindex Q hK hPK ρ →
  ∀ τ : Fˣ, Tendsto (fun n : ℕ => (τ : F) ^ n) atTop (𝓝 0) →
  ∀ (t : Theta) (q : SemistandardSpectralIndex i),
    q.levi = t.1.levi → LeviNormalizationMatches hG a ha mu C.presentation t (C.normalization t) →
    letI := hG.finite_relativeWeylGroup i hi
    let W := SemistandardWeylConjugacyQuotient i t.1.toLevi q.toLevi (C.centralizer_le t.1)
    ∀ (lift : W → C.Lift t q),
      (∀ w, liftClass (d t.1) (C.centralizer_le t.1) (lift w) = w) →
      ∀ (v : Sections t) (m : levi q),
        Integrable (commonLeviWeakIntegrand C hindex Q τ t q v m)
            (subgroupCompactOpenHaar K hK (radical q) (isClosed_radical q)) →
          ∫ u, commonLeviWeakIntegrand C hindex Q τ t q v m u
              ∂subgroupCompactOpenHaar K hK (radical q) (isClosed_radical q) =
            sourceWeylScale hG C.presentation hK t.1 •
              ∫ ω, semistandardWeylConjugacySum i t.1.toLevi q.toLevi (C.centralizer_le t.1)
                (fun w => constantTermWeylOrbit C (lift w) v ω 1 m)
                ∂GlobalSynthesis.componentOrbitMeasure a ha mu hindex t

end Langlands.HarishChandraSchwartz.RationalSemistandard.WavePacketPairing
