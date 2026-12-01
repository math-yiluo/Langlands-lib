import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardWavePacketWeakIntegral
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardWavePacketRadicalAverage

/-! # Analytic inputs of the common-Levi weak-term integral

Waldspurger's proof of VI.4.1(ii) computes the constant term `f^{(P')}(m)` of an actual wave
packet `f` along a parabolic `P'` with the same literal Levi from the radical average of
VI.4.1(1)–(2), using four analytic facts about the orbit coefficients `E^G_P ψ_ω` and their
constant terms along the opposite parabolic `P̄' = P(χ⁻¹)`, read along the powers of
`χ(τ)⁻¹`:

* the threshold of I.4.3 and I.5, uniform over all sections fixed by a given compact open
  subgroup in both factors and over the orbit (`OppositeConstantTermThresholdStatement`);
* the bound (4) of p. 308 on the non-weak part of the constant term of the compressed
  sections (`OppositePositiveConstantTermDecayStatement`);
* the integrability over the orbit of the weak constant terms
  (`OppositeWeakConstantTermIntegrabilityStatement`);
* the integrability over the radical `U'` of Waldspurger's integrand `e'`, from VI.3(5) and
  Lemma II.4.3 (`CommonLeviWeakIntegrabilityStatement`).

This module defines the point `χ(τ)` of the literal Levi and the positive constant term along
`P̄'`, and states the four inputs as propositions.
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
  [LocallyOfFiniteType G.X.hom] {i : S.toGrp ⟶ G} {hG : IsConnectedReductive G}

section Opposite

variable {q : SemistandardSpectralIndex i} (r : CocharacterPresentation hG q)

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [IsAffineHom G.X.hom]
  [LocallyOfFiniteType G.X.hom] in
/-- The value `χ(τ)` of a presenting cocharacter `χ` of `q` lies in the literal Levi `M'`. -/
theorem cocharPoint_mem_levi (τ : Fˣ) :
    BruhatTits.DynamicUnipotentContainment.cocharPoint r.hom τ ∈ levi q := by
  change _ ∈ q.levi.carrier _
  rw [← r.levi_eq]
  exact BruhatTits.DynamicUnipotentContainment.cocharPoint_mem_centralizer r.hom τ

/-- **The point `a = χ(τ)` of the literal Levi** `M'` of `q`, for a presenting cocharacter
`χ` of `q` and a unit `τ`. When `τⁿ → 0` its powers contract the radical `U'` under
conjugation; it is Waldspurger's element `a` in the proof of VI.4.1. -/
def presentationPoint (τ : Fˣ) : levi q :=
  ⟨BruhatTits.DynamicUnipotentContainment.cocharPoint r.hom τ, cocharPoint_mem_levi r τ⟩

/-- **The positive constant term along the opposite parabolic.** For a presenting cocharacter
`χ` of `q`, a unit `τ` and a function `φ` on `G(F)`, this is the positive part (the complement
of the weak part `oppositeWeakConstantTerm`), along right translation by the powers of
`χ(τ)⁻¹`, of the constant term of `φ` along `P̄' = P(χ⁻¹)` taken along the powers of
`χ(τ)⁻¹`, evaluated at a point of the Levi `Z(χ⁻¹)(F)`. When `τⁿ → 0` and `φ` is a coefficient
of a tempered representation, it is Waldspurger's `φ^+_{P̄'} = φ_{P̄'} - φ^w_{P̄'}` (§VI.2,
p. 299). The hypothesis `τⁿ → 0` is needed: for `τ = 1` the translations are trivial, every
function lies in the weak part, and the positive part defined here is zero. -/
def oppositePositiveConstantTerm (τ : Fˣ) (φ : rationalPoints G → ℂ)
    (x : Jacquet.dynamicLeviPoints (Dynamic.inverseCocharacter r.hom)) : ℂ :=
  positivePart (zpowersHom _ (Jacquet.dynamicCocharPoint (Dynamic.inverseCocharacter r.hom) τ))
    (Jacquet.dynamicConstantTerm (Dynamic.inverseCocharacter r.hom) τ φ) x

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
set_option hygiene false in
local notation "act" t:max => SourceForm.smoothAction (chosenLeviModel t.1) (d t.1)
  (orbitRepresentative (chosenLeviModel t.1) (a t.1) (ha t.1) (mu t.1) t.2)

variable [∀ p, BorelSpace (levi p ⧸ (chosenLeviModel p).splitCenter (a p))]
  [∀ p, IsAffine (T p).X.left] [∀ p, (rationalPoints.map (a p)).range.Normal]
  (hindex : ∀ p, (RenardCartan.splitValuationImage (a p)).FiniteIndex)
  (Q : ∀ t : Theta, OrbitPacketData (C.presentation t.1) (base a ha mu t))

variable {ν : cocharacterLattice S} {K : OpenSubgroup (rationalPoints G)}
  (hK : IsCompact (K : Set (rationalPoints G)))
  (hPK : IsIwasawaPair (standardParabolicPoints i ν ∅) K.toSubgroup)
  {N : ℕ} [Nonempty (Fin N)] (ρ : MatrixRepresentation G (Fin N))
  (hi : IsMaximalSplitTorus i)

/-- **The uniform constant-term threshold along the opposite parabolic** (Waldspurger I.4.3
and I.5, as used in the proof of VI.4.1, p. 307). Under the hypotheses of
`CommonLeviConstantTermStatement`, for every unit `τ` with `τⁿ → 0`, every component `t`, every
index `q` with presenting cocharacter `χ` and every compact open subgroup `H` of `G(F)`, there is
a threshold `N` such that for every section `Y` fixed by `H` in both factors, every orbit point
`ω` and every `n ≥ N`, the orbit coefficient `f = E^G_P Y_ω` satisfies
`δ_{Ū'}(χ(τ)⁻ⁿ)^{-1/2} f(χ(τ)⁻ⁿ) = f_{P̄'}(χ(τ)⁻ⁿ)`, where `f_{P̄'}` is its constant term along
`P̄' = P(χ⁻¹)` read along the powers of `χ(τ)⁻¹` and `δ_{Ū'}` is the modulus of the radical
`Ū' = U(χ⁻¹)(F)`. -/
def OppositeConstantTermThresholdStatement : Prop :=
  IsGenericCocharacter i ν → IsClosedSubgroup ρ → WeakExpansion.IsSpecialVertexCompact ν hi K →
  SourceCompactCompatibility hG a ha mu d C.presentation Q (nu := ν) (K := K) →
  (∀ p, SourceLeviQuotientHaar a mu (K := K) p) →
  ComponentSchwartzMembershipStatement hG a ha mu d C.presentation hindex Q hK hPK ρ →
  ∀ τ : Fˣ, Tendsto (fun n : ℕ => (τ : F) ^ n) atTop (𝓝 0) →
  ∀ (t : Theta) (q : SemistandardSpectralIndex i) (H : OpenSubgroup (rationalPoints G)),
    IsCompact (H : Set (rationalPoints G)) →
    ∃ N : ℕ, ∀ Y : Sections t,
      (∀ h ∈ H, (act t) (h, 1) Y = Y) → (∀ h ∈ H, (act t) (1, h) Y = Y) →
      ∀ (ω : GlobalForm.OrbitPoint a ha mu t) (n : ℕ), N ≤ n →
        (Jacquet.dynamicHalfModulus (Dynamic.inverseCocharacter (C.presentation q).hom)
            (Jacquet.dynamicCocharPoint (Dynamic.inverseCocharacter (C.presentation q).hom) τ ^ n))⁻¹ *
          C.componentCoefficient t Y ω
            ((Jacquet.dynamicCocharPoint (Dynamic.inverseCocharacter (C.presentation q).hom) τ ^ n :
              Jacquet.dynamicLeviPoints (Dynamic.inverseCocharacter (C.presentation q).hom)) :
                rationalPoints G) =
        Jacquet.dynamicConstantTerm (Dynamic.inverseCocharacter (C.presentation q).hom) τ
          (C.componentCoefficient t Y ω)
          (Jacquet.dynamicCocharPoint (Dynamic.inverseCocharacter (C.presentation q).hom) τ ^ n)

/-- **Decay of the positive constant term of the compressed sections** (Waldspurger's bound (4)
in the proof of VI.4.1, p. 308, from Lemmas VI.2.2, VI.2.3 and II.1.1). Under the hypotheses of
`CommonLeviConstantTermStatement`, let `τ` be a unit with `τⁿ → 0`, `t` a component, `q` an
index with presenting cocharacter `χ`, `a = χ(τ)`, and `H` a compact open subgroup with an
Iwahori factorization `H = (H ∩ Ū')(H ∩ M')(H ∩ U')` contracted by `a`
(`IsIwahoriContraction H U' M' Ū' a`, with `Ū' = U(χ⁻¹)(F)`). For every section `w` fixed by
`H` in both factors there are `N`, `A` and `0 ≤ r < 1` such that, writing `ψ_n = T^n w` for the
compressed action `T` of `a` on the `H`-fixed sections of the first factor,
`|(E^G_P ψ_{n,ω})^+_{P̄'}(a⁻ⁿ)| ≤ A δ_{P'}(a)^{n/2} rⁿ` for all `n ≥ N` and all `ω`.
Waldspurger's bound (4) (p. 308, proof on pp. 308–309) has the factor
`(1 + σ(aⁿ))^d e^{-ε|H_0(aⁿ)|}` in place of `rⁿ`. If `P'` is proper, some root `α` of `P'`
satisfies `|α(a)|_F < 1`, so `⟨α, H_0(a)⟩ ≠ 0` and `H_0(a) ≠ 0`. Since `σ(aⁿ) ≤ n σ(a)` and
`H_0(aⁿ) = n H_0(a)`, that factor is then at most a multiple of `rⁿ` for any `r` with
`e^{-ε|H_0(a)|} < r < 1`. If `P' = G`, the positive part is zero because the centre acts
unitarily on the coefficients (Lemma VI.2.3, p. 299), and any `r` works. -/
def OppositePositiveConstantTermDecayStatement : Prop :=
  IsGenericCocharacter i ν → IsClosedSubgroup ρ → WeakExpansion.IsSpecialVertexCompact ν hi K →
  SourceCompactCompatibility hG a ha mu d C.presentation Q (nu := ν) (K := K) →
  (∀ p, SourceLeviQuotientHaar a mu (K := K) p) →
  ComponentSchwartzMembershipStatement hG a ha mu d C.presentation hindex Q hK hPK ρ →
  ∀ τ : Fˣ, Tendsto (fun n : ℕ => (τ : F) ^ n) atTop (𝓝 0) →
  ∀ (t : Theta) (q : SemistandardSpectralIndex i) (H : OpenSubgroup (rationalPoints G))
    (hH : IsCompact (H : Set (rationalPoints G))),
    Jacquet.IsIwahoriContraction H (radical q) (levi q)
      (BruhatTits.DynamicUnipotentContainment.unipotentPoints
        (Dynamic.inverseCocharacter (C.presentation q).hom))
      ((presentationPoint (C.presentation q) τ : levi q) : rationalPoints G) →
    ∀ w : fixedVectors (componentFirstAction a ha mu d t) H.toSubgroup,
      (∀ h ∈ H, (act t) (1, h) w.val = w.val) →
      ∃ (N : ℕ) (A r : ℝ), 0 ≤ r ∧ r < 1 ∧ ∀ n : ℕ, N ≤ n →
        ∀ ω : GlobalForm.OrbitPoint a ha mu t,
          ‖oppositePositiveConstantTerm (C.presentation q) τ
              (C.componentCoefficient t
                ((Jacquet.compressedAction (componentFirstAction a ha mu d t)
                    (componentFirstAction_isSmooth a ha mu d t) H hH
                    ((presentationPoint (C.presentation q) τ : levi q) : rationalPoints G) ^ n) w :
                  Sections t) ω)
              (Jacquet.dynamicCocharPoint (Dynamic.inverseCocharacter (C.presentation q).hom) τ ^ n)‖ ≤
            A * (NNReal.sqrt (semistandardUnipotentModulus q
              (presentationPoint (C.presentation q) τ) : ℝ≥0) : ℝ) ^ n * r ^ n

/-- **Integrability of the weak constant terms over the orbit.** Under the hypotheses of
`CommonLeviConstantTermStatement`, for every unit `τ` with `τⁿ → 0`, every component `t`, every
index `q`, every section `Y` and every point `x` of the literal Levi of `q`, the function
`ω ↦ μ(ω) (E^G_P Y_ω)^w_{P̄'}(x)` is integrable on the orbit. Waldspurger integrates these
functions over `O` on pp. 307 and 309. By Lemma VI.2.1(ii) (p. 296, proof pp. 297–298), for a
semi-standard parabolic `P'` and `m' ∈ M'` the map `ω ↦ (E^G_P ψ_ω)^w_{P'}(m')` is `C^∞` on
`O` for every smooth section `ψ`; its proof writes the weak constant term of a specialized
generator as a regular rational function on `Im X(M)`. With the continuous density `μ` and the compact orbit, which has
finite measure, this gives integrability. -/
def OppositeWeakConstantTermIntegrabilityStatement : Prop :=
  IsGenericCocharacter i ν → IsClosedSubgroup ρ → WeakExpansion.IsSpecialVertexCompact ν hi K →
  SourceCompactCompatibility hG a ha mu d C.presentation Q (nu := ν) (K := K) →
  (∀ p, SourceLeviQuotientHaar a mu (K := K) p) →
  ComponentSchwartzMembershipStatement hG a ha mu d C.presentation hindex Q hK hPK ρ →
  ∀ τ : Fˣ, Tendsto (fun n : ℕ => (τ : F) ^ n) atTop (𝓝 0) →
  ∀ (t : Theta) (q : SemistandardSpectralIndex i) (Y : Sections t) (x : levi q),
    Integrable (fun ω => GlobalForm.componentDensity hG a ha mu C.presentation Q t ω *
        oppositeWeakConstantTerm (C.presentation q) τ (C.componentCoefficient t Y ω) x)
      (GlobalSynthesis.componentOrbitMeasure a ha mu hindex t)

/-- **Convergence of `X^w`** (Waldspurger VI.3(5) and Lemma II.4.3, in the proof of
VI.4.1(ii), p. 310). Under the hypotheses of `CommonLeviConstantTermStatement`, for every unit
`τ` with `τⁿ → 0`, every component `t`, every index `q` with the same literal Levi, every
section `v` and every `m` in that Levi, the weak integrand `e'` is integrable on the radical
`U'`. -/
def CommonLeviWeakIntegrabilityStatement : Prop :=
  IsGenericCocharacter i ν → IsClosedSubgroup ρ → WeakExpansion.IsSpecialVertexCompact ν hi K →
  SourceCompactCompatibility hG a ha mu d C.presentation Q (nu := ν) (K := K) →
  (∀ p, SourceLeviQuotientHaar a mu (K := K) p) →
  ComponentSchwartzMembershipStatement hG a ha mu d C.presentation hindex Q hK hPK ρ →
  ∀ τ : Fˣ, Tendsto (fun n : ℕ => (τ : F) ^ n) atTop (𝓝 0) →
  ∀ (t : Theta) (q : SemistandardSpectralIndex i), q.levi = t.1.levi →
    ∀ (v : Sections t) (m : levi q),
      Integrable (commonLeviWeakIntegrand C hindex Q τ t q v m)
        (subgroupCompactOpenHaar K hK (radical q) (isClosed_radical q))

end Langlands.HarishChandraSchwartz.RationalSemistandard.WavePacketPairing
