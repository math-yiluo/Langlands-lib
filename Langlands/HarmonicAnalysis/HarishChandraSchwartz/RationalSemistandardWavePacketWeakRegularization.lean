import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardWavePacketWeakIntegral
import Langlands.Representation.Plancherel.RationalDynamicSourceHaar

/-! # The regularized weak-term integral in the common-Levi constant term

Waldspurger's evaluation of `X^w = ∫_{U'} e'(u) du` in the proof of VI.4.1(ii) inserts the
factor `δ_{P̄'}(m_{P̄'}(u))^ε`, exchanges the integrals over `U'` and the orbit `O`, and lets
`ε` tend to `0`. This module defines the regularizing factor, the regularized integrand on
`U' × O` and its inner integral over `U'`. It proves that the regularizing factor is
positive, that the Iwasawa factorization along the opposite parabolic follows from compact
data for the index of the negated cocharacter, and that at `ε = 0` the regularized integrand
is the function whose orbit integral is `commonLeviWeakIntegrand`. It states the two
analytic inputs: the regularized integrand is integrable on `U' × O` for every `ε > 0`
(`CommonLeviRegularizedWeakIntegrabilityStatement`), and its inner integral is bounded for
small `ε` and tends to `γ(G|M) c(G|M)²` times the Weyl sum at almost every `ω`
(`CommonLeviRegularizedWeakLimitStatement`). It proves neither statement.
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

section Modulus

variable {q : SemistandardSpectralIndex i} (r : CocharacterPresentation hG q)
  (K : OpenSubgroup (rationalPoints G))

/-- **The Iwasawa factorization along the opposite parabolic.** Every point of `G(F)` is a
product `p k` with `p` in the opposite dynamic parabolic `P̄' = P(χ⁻¹)` of the presenting
cocharacter `χ` of `q` and `k` in `K`. -/
def OppositeIwasawaFactorization : Prop :=
  ∀ g : rationalPoints G,
    ∃ p : (Dynamic.parabolic (Dynamic.inverseCocharacter r.hom)).rationalPointSubgroup,
      ∃ k : K, g = (p : rationalPoints G) * (k : rationalPoints G)

/-- **The opposite Iwasawa modulus `δ_{P̄'}(m_{P̄'}(g))`.** Write `g = p k` with the parabolic
factor `p` in `P̄' = P(χ⁻¹)` and `k` in `K` chosen from `hFactor`, and `p = ū m` with `ū` in
the radical `Ū'` and `m` in the Levi `M'`. This is the modulus of conjugation by `m` on `Ū'`,
evaluated at that chosen factorization. When `K` is compact, as in the statements of this
module, the value does not depend on the factorization, since the modulus pulled back to
`P̄'` is trivial on the compact group `P̄' ∩ K`. For a noncompact open subgroup `K` it may
depend on the choice. -/
def oppositeIwasawaModulus (hFactor : OppositeIwasawaFactorization r K)
    (g : rationalPoints G) : ℝ :=
  RationalDynamicSource.iwasawaModulus (Dynamic.inverseCocharacter r.hom) K hFactor g

/-- The opposite Iwasawa modulus is positive. -/
theorem oppositeIwasawaModulus_pos (hFactor : OppositeIwasawaFactorization r K)
    (g : rationalPoints G) : 0 < oppositeIwasawaModulus r K hFactor g := by
  unfold oppositeIwasawaModulus RationalDynamicSource.iwasawaModulus
  exact sourceIwasawaModulus_pos _ _ _ _ _ _

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [IsAffineHom G.X.hom]
  [LocallyOfFiniteType G.X.hom] in
/-- The negated presenting cocharacter composed with the torus is the inverse cocharacter. -/
theorem groupHom_neg_cocharacter_comp :
    CommGroupScheme.groupHom (-r.cocharacter) ≫ i = Dynamic.inverseCocharacter r.hom := by
  have hν : Gm.powerHom (Spec (CommRingCat.of F)) (-1) ≫ r.cocharacter = -r.cocharacter := by
    simp only [Gm.powerHom_apply, neg_one_zsmul, Preadditive.neg_comp, Category.id_comp]
  rw [Dynamic.inverseCocharacter, CocharacterPresentation.hom, ← Category.assoc]
  change CommGroupScheme.groupHom (-r.cocharacter) ≫ i =
    CommGroupScheme.groupHom (Gm.powerHom _ (-1) ≫ r.cocharacter) ≫ i
  rw [hν]

omit [ValuativeRel F] [IsNonarchimedeanLocalField F] [LocallyOfFiniteType G.X.hom] in
/-- **The opposite Iwasawa factorization from compact data.** Compact data on the index of
the negated presenting cocharacter, whose parabolic is `P̄' = P(χ⁻¹)`, with compact `K`
factor every point of `G(F)` along `P̄'` and `K`. -/
theorem oppositeIwasawaFactorization_of_compactData
    (dbar : CompactData (SemistandardSpectralIndex.ofCocharacter (i := i) hG (-r.cocharacter)))
    (hd : dbar.compact = K) : OppositeIwasawaFactorization r K := by
  subst hd
  intro g
  obtain ⟨x, k, hg⟩ := dbar.factorization g
  have hx : (x : rationalPoints G) ∈
      (Dynamic.parabolic (Dynamic.inverseCocharacter r.hom)).rationalPointSubgroup := by
    have hx' := x.2
    change (x : rationalPoints G) ∈
      (Dynamic.parabolic (CommGroupScheme.groupHom (-r.cocharacter) ≫ i)).rationalPointSubgroup
      at hx'
    rwa [groupHom_neg_cocharacter_comp] at hx'
  exact ⟨⟨x, hx⟩, k, hg⟩

end Modulus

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

/-- **The weak term `(ρ(u) E^G_P ψ_ω)^w_{P̄'}(m)`.** For a unit `τ`, a component `t`, an
index `q`, a section `v`, a point `m` of the literal Levi of `q`, a point `ω` of the orbit
and `u` in the radical of `q`, this is the weak constant term along the opposite parabolic
of the right translate by `u` of the orbit coefficient. The integrand
`commonLeviWeakIntegrand` is its orbit integral against the packet density. -/
def commonLeviWeakTerm (τ : Fˣ) (t : Theta) (q : SemistandardSpectralIndex i)
    (v : Sections t) (m : levi q) (ω : GlobalForm.OrbitPoint a ha mu t) (u : radical q) : ℂ :=
  oppositeWeakConstantTerm (C.presentation q) τ
    (fun g => C.componentCoefficient t v ω (g * (u : rationalPoints G))) m

/-- The weak integrand `e'(u)` of `RationalSemistandardWavePacketWeakIntegral` is, by
definition, the orbit integral of the packet density times the weak term. -/
theorem commonLeviWeakIntegrand_eq_integral_weakTerm (τ : Fˣ) (t : Theta)
    (q : SemistandardSpectralIndex i) (v : Sections t) (m : levi q) (u : radical q) :
    commonLeviWeakIntegrand C hindex Q τ t q v m u =
      ∫ ω, GlobalForm.componentDensity hG a ha mu C.presentation Q t ω *
          commonLeviWeakTerm C τ t q v m ω u
        ∂GlobalSynthesis.componentOrbitMeasure a ha mu hindex t :=
  rfl

variable {K : OpenSubgroup (rationalPoints G)}
  (hK : IsCompact (K : Set (rationalPoints G)))

/-- **The regularized integrand on `U' × O`.** For `ε : ℝ` and a pair `(u, ω)`, this is
`δ_{P̄'}(m_{P̄'}(u))^ε μ(ω) (ρ(u) E^G_P ψ_ω)^w_{P̄'}(m)`, with the opposite Iwasawa modulus
`oppositeIwasawaModulus`, the packet density `GlobalForm.componentDensity` and the weak term
`commonLeviWeakTerm`. -/
def commonLeviRegularizedWeakIntegrand (τ : Fˣ) (t : Theta) (q : SemistandardSpectralIndex i)
    (hFactor : OppositeIwasawaFactorization (C.presentation q) K) (ε : ℝ)
    (v : Sections t) (m : levi q) (x : radical q × GlobalForm.OrbitPoint a ha mu t) : ℂ :=
  ((oppositeIwasawaModulus (C.presentation q) K hFactor (x.1 : rationalPoints G) ^ ε : ℝ) : ℂ) *
    (GlobalForm.componentDensity hG a ha mu C.presentation Q t x.2 *
      commonLeviWeakTerm C τ t q v m x.2 x.1)

omit [∀ p, BorelSpace (levi p ⧸ (chosenLeviModel p).splitCenter (a p))]
  [∀ p, IsAffine (T p).X.left] [∀ p, (rationalPoints.map (a p)).range.Normal] in
/-- At `ε = 0` the regularizing factor is `1`, and the regularized integrand is the packet
density times the weak term. -/
theorem commonLeviRegularizedWeakIntegrand_zero (τ : Fˣ) (t : Theta)
    (q : SemistandardSpectralIndex i)
    (hFactor : OppositeIwasawaFactorization (C.presentation q) K)
    (v : Sections t) (m : levi q) (x : radical q × GlobalForm.OrbitPoint a ha mu t) :
    commonLeviRegularizedWeakIntegrand C Q τ t q hFactor 0 v m x =
      GlobalForm.componentDensity hG a ha mu C.presentation Q t x.2 *
        commonLeviWeakTerm C τ t q v m x.2 x.1 := by
  rw [commonLeviRegularizedWeakIntegrand, Real.rpow_zero, Complex.ofReal_one, one_mul]

/-- **The inner integral `Y(ω, ε)`.** The integral over the radical `U'`, for its Haar measure
`subgroupCompactOpenHaar`, of the regularized integrand at a fixed point `ω` of the orbit. -/
def commonLeviRegularizedWeakInner (τ : Fˣ) (t : Theta) (q : SemistandardSpectralIndex i)
    (hFactor : OppositeIwasawaFactorization (C.presentation q) K) (ε : ℝ)
    (v : Sections t) (m : levi q) (ω : GlobalForm.OrbitPoint a ha mu t) : ℂ :=
  ∫ u, commonLeviRegularizedWeakIntegrand C Q τ t q hFactor ε v m (u, ω)
    ∂subgroupCompactOpenHaar K hK (radical q) (isClosed_radical q)

variable {ν : cocharacterLattice S}
  (hPK : IsIwasawaPair (standardParabolicPoints i ν ∅) K.toSubgroup)
  {N : ℕ} [Nonempty (Fin N)] (ρ : MatrixRepresentation G (Fin N))
  (hi : IsMaximalSplitTorus i)

/-- **Integrability of the regularized integrand** (Waldspurger VI.4.1, proof of (ii), the
absolute convergence of (7) from Lemmas II.3.4 and II.4.3). Under the hypotheses of
`CommonLeviConstantTermStatement`, for every unit `τ` with `τⁿ → 0`, every component `t`,
every index `q` with the same literal Levi, every Iwasawa factorization along the opposite
parabolic, every section `v`, every `m` in the Levi and every `ε > 0`, the regularized
integrand is integrable on `U' × O` for the product of the radical Haar measure and the orbit
measure. -/
def CommonLeviRegularizedWeakIntegrabilityStatement : Prop :=
  IsGenericCocharacter i ν → IsClosedSubgroup ρ → WeakExpansion.IsSpecialVertexCompact ν hi K →
  SourceCompactCompatibility hG a ha mu d C.presentation Q (nu := ν) (K := K) →
  (∀ p, SourceLeviQuotientHaar a mu (K := K) p) →
  ComponentSchwartzMembershipStatement hG a ha mu d C.presentation hindex Q hK hPK ρ →
  ∀ τ : Fˣ, Tendsto (fun n : ℕ => (τ : F) ^ n) atTop (𝓝 0) →
  ∀ (t : Theta) (q : SemistandardSpectralIndex i), q.levi = t.1.levi →
    ∀ (hFactor : OppositeIwasawaFactorization (C.presentation q) K) (v : Sections t)
      (m : levi q) (ε : ℝ), 0 < ε →
      Integrable (commonLeviRegularizedWeakIntegrand C Q τ t q hFactor ε v m)
        ((subgroupCompactOpenHaar K hK (radical q) (isClosed_radical q)).prod
          (GlobalSynthesis.componentOrbitMeasure a ha mu hindex t))

/-- **The limit of the inner integrals** (Waldspurger VI.4.1, proof of (ii), assertion (8)
summed over `W(G|M)` with (6), and its proof (9)–(10)). Under the hypotheses of
`CommonLeviConstantTermStatement`, for every unit `τ` with `τⁿ → 0`, every compatible system
of compact Weyl lifts, every Iwasawa factorization along the opposite parabolic, every section
`v` and every `m` in the Levi, there are `ε₀ > 0` and `B` such that for `0 < ε < ε₀` the inner
integral `Y(ω, ε)` is bounded by `B` at almost every `ω`, and at almost every `ω` it tends, as
`ε → 0⁺`, to `γ(G|M) c(G|M)²` times the sum over Weyl conjugates of the normalized comparisons
at the pair of identities. -/
def CommonLeviRegularizedWeakLimitStatement : Prop :=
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
      ∀ (hFactor : OppositeIwasawaFactorization (C.presentation q) K) (v : Sections t)
        (m : levi q), ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∃ B : ℝ,
          (∀ ε ∈ Set.Ioo 0 ε₀, ∀ᵐ ω ∂GlobalSynthesis.componentOrbitMeasure a ha mu hindex t,
            ‖commonLeviRegularizedWeakInner C Q hK τ t q hFactor ε v m ω‖ ≤ B) ∧
          ∀ᵐ ω ∂GlobalSynthesis.componentOrbitMeasure a ha mu hindex t,
            Tendsto (fun ε => commonLeviRegularizedWeakInner C Q hK τ t q hFactor ε v m ω)
              (𝓝[>] 0)
              (𝓝 (sourceWeylScale hG C.presentation hK t.1 •
                semistandardWeylConjugacySum i t.1.toLevi q.toLevi (C.centralizer_le t.1)
                  (fun w => constantTermWeylOrbit C (lift w) v ω 1 m)))

end Langlands.HarishChandraSchwartz.RationalSemistandard.WavePacketPairing
