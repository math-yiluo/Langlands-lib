import Langlands.Covering.KazhdanPatterson.KPGlobalLiftStatement
import Langlands.Covering.KazhdanPatterson.KPHeckeIntegralStatement
import Langlands.Representation.Character.Basic
import Langlands.JacquetLanglands.RegularElliptic
import Langlands.Group.GL.Blocks

/-! # Comparison of the trace formulas of `GL_r` and of the Kazhdan–Patterson cover

The statement `KPTraceComparisonStatement` of the spectral identity (20.1) of Flicker and
Kazhdan, *Metaplectic correspondence*, Proposition of §20, obtained from the comparison of the
simple trace formulas of `GL_r(𝔸_K)` and of the number field Kazhdan–Patterson cover (Corollary
of §18): for a cuspidal automorphic representation `π` of `GL_r(𝔸_K)` and a finite set `V` of
finite places outside which everything is unramified, the product over `V` of the traces of the
local components of `π` against matching test functions is a fixed multiple of a sum, over
discrete automorphic representations of the cover lifting `π` outside `V`, of the products of the
traces of their local components.

The module defines:

* `glCentralAverage` and `centerAverage`: the averages `f_ω(g) = ∫ f(z g) ω(z) dz` of a function
  over the scalars of `GL_r(F)`, and over the center of a group, against a character `ω`;
* `AreKPCentralAverageMatching`: matching of a function on `GL_r(F)` with a function on the
  twisted cover, in the sense of Flicker and Kazhdan (§8), applied to their central averages:
  the identities `HI` of Kazhdan and Patterson (`KPHeckeIntegralIdentity`) at the star images of
  all `x` with `xⁿ` regular semisimple;
* `IsGLSupercuspForm` and `IsCoverSupercuspForm`: the integrals along the unipotent radicals of
  the proper standard parabolic subgroups, and along their lifts to a cover, vanish;
* `HasVanishingNonEllipticOrbitalIntegrals` and `HasVanishingNonEllipticCoverOrbitalIntegrals`:
  the orbital integrals vanish at the regular semisimple elements that are not elliptic.

The statement is not proved here. -/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Filter MeasureTheory Langlands.Global NumberField IsDedekindDomain KTheory
open GlobalClassFieldTheory.Reciprocity Langlands.Covering.GenuineAutomorphic
open Langlands.GeneralLinear Langlands.Automorphic Langlands.HarmonicAnalysis
open NormalizedTwoCocycle.Extension (projection inl sectionMap)
open Langlands.JacquetLanglands (IsRegularSemisimple IsRegularElliptic)
open Langlands.QuotientIntegration (LeftQuotient rightTranslate)
open Langlands.TraceFormula (orbitalIntegral)
open Langlands.Classification (HasScalarCharacter)

attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField
attribute [local instance high] BaseChange.leftQuotientMeasurableSpace

section CentralAverage

/-- The average `f_ω(g) = ∫_{Fˣ} f(z g) ω(z) dμ_Z(z)` of a function `f` on `GL_r(F)` over the
scalar matrices `z`, against a character `ω` of `Fˣ`. When `ω` is the central character of a
representation `π`, the operator `π(f)` only depends on `f_ω`, which transforms under the
scalars by `ω⁻¹`. -/
def glCentralAverage {F : Type*} [Field F] [MeasurableSpace Fˣ] {r : ℕ} (μZ : Measure Fˣ)
    (ω : Fˣ →* ℂˣ) (f : GeneralLinear r F → ℂ) (g : GeneralLinear r F) : ℂ :=
  ∫ z, f (GeneralLinear.scalar z * g) * (ω z : ℂ) ∂μZ

/-- The average `f_ω(g) = ∫_{Z} f(z g) ω(z) dμ_Z(z)` of a function `f` on a group over its
center `Z`, against a character `ω` of `Z`. -/
def centerAverage {G : Type*} [Group G] [MeasurableSpace (Subgroup.center G)]
    (μZ : Measure (Subgroup.center G)) (ω : Subgroup.center G →* ℂˣ) (f : G → ℂ) (g : G) : ℂ :=
  ∫ z, f ((z : G) * g) * (ω z : ℂ) ∂μZ

end CentralAverage

section LocalConditions

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {r n : ℕ}

/-- The function `f` on `GL_r(F)` and the function `ft` on the cover `G = K · (det, det)^c` match
for the character `ω` of `Fˣ`, in the sense of Flicker and Kazhdan (§8) applied to central
averages. Flicker and Kazhdan fix a genuine character `ωt` of the center `Z̃` of the cover and the
character `ω(z) = ωt(s(zⁿ))` of `Fˣ`, and match functions transforming under the centers by `ω⁻¹`
and `ωt⁻¹`. Here, for every character `ωt` of `Z̃` that is genuine (`ωt(ζ) = ε(ζ)` on the
coefficients) and satisfies `ωt(s(zⁿ)) = ω(z)`, the central averages
`f_ω = glCentralAverage μZ ω f` and `ft_ωt = centerAverage μZt ωt ft` satisfy, for every `x` with
`xⁿ` regular semisimple, the Hecke integral identity `KPHeckeIntegralIdentity` at `x` and at its
star image `x* = kpTwistedStarMap x`: `Δ(xⁿ) Φ(x*, ft_ωt) = Δ(x) Φ(x, f_ω)` for the orbital
integrals `Φ` over the quotient of `GL_r(F)` by the centralizer of `x`, with the same measure on
both sides. -/
def AreKPCentralAverageMatching (hn : (n : F) ≠ 0)
    (K : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
    (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ) (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))
    [MeasurableSpace Fˣ]
    [MeasurableSpace (Subgroup.center (K.pointwiseMul (determinantTwist H c)).Extension)]
    (μZ : Measure Fˣ)
    (μZt : Measure (Subgroup.center (K.pointwiseMul (determinantTwist H c)).Extension))
    (ω : Fˣ →* ℂˣ) (f : GeneralLinear r F → ℂ)
    (ft : (K.pointwiseMul (determinantTwist H c)).Extension → ℂ) : Prop :=
  ∀ ωt : Subgroup.center (K.pointwiseMul (determinantTwist H c)).Extension →* ℂˣ,
    (∀ a : rootsOfUnity n F,
      ωt ⟨inl (K.pointwiseMul (determinantTwist H c)) a,
        (K.pointwiseMul (determinantTwist H c)).inl_mem_center a⟩ = ε.val a) →
    (∀ (z : Fˣ) (h : scalarPowerLift (K.pointwiseMul (determinantTwist H c)) n z ∈
        Subgroup.center (K.pointwiseMul (determinantTwist H c)).Extension),
      ωt ⟨_, h⟩ = ω z) →
    ∀ x : GeneralLinear r F, IsRegularSemisimple (x ^ n) →
      KPHeckeIntegralIdentity (K.pointwiseMul (determinantTwist H c)) (glCentralAverage μZ ω f)
        (centerAverage μZt ωt ft) x (kpTwistedStarMap hn K H c x)

/-- The function `f` on `GL_r(F)` is a supercusp form: its integrals
`∫_N f(x m y) dm` along the unipotent radical `N` of every proper standard parabolic subgroup
vanish, for every Haar measure on `N` and all `x`, `y`. -/
def IsGLSupercuspForm [MeasurableSpace (GeneralLinear r F)] (f : GeneralLinear r F → ℂ) : Prop :=
  ∀ B : GeneralLinear.BlockShape r, 1 < B.length →
    ∀ μN : Measure (B.unipotentSubgroup F), μN.IsHaarMeasure →
      ∀ x y : GeneralLinear r F, ∫ m, f (x * m * y) ∂μN = 0

/-- The function `f` on the cover defined by `σ` is a supercusp form: its integrals along every
subgroup of the cover that the projection maps injectively onto the unipotent radical of a
proper standard parabolic subgroup of `GL_r(F)` vanish, for every Haar measure on the subgroup
and all `x`, `y`. -/
def IsCoverSupercuspForm {A : Type*} [CommGroup A] (σ : CentralTwoCocycle (GeneralLinear r F) A)
    [TopologicalSpace σ.Extension] [MeasurableSpace σ.Extension] (f : σ.Extension → ℂ) : Prop :=
  ∀ B : GeneralLinear.BlockShape r, 1 < B.length →
    ∀ N : Subgroup σ.Extension, N.map (projection σ) = B.unipotentSubgroup F →
      Set.InjOn (projection σ) N →
      ∀ μN : Measure N, μN.IsHaarMeasure →
        ∀ x y : σ.Extension, ∫ m, f (x * m * y) ∂μN = 0

/-- The orbital integrals of the function `f` on `GL_r(F)` vanish at the regular semisimple
elements that are not elliptic, for every regular right-invariant measure on the quotient by the
centralizer. -/
def HasVanishingNonEllipticOrbitalIntegrals (f : GeneralLinear r F → ℂ) : Prop :=
  ∀ x : GeneralLinear r F, IsRegularSemisimple x → ¬ IsRegularElliptic x →
    ∀ ν : Measure (LeftQuotient (BaseChange.glCentralizer x)), ν.Regular →
      (∀ g, MeasurePreserving (rightTranslate (BaseChange.glCentralizer x) g) ν ν) →
      orbitalIntegral x ν f = 0

/-- The orbital integrals `coverOrbitalIntegral` of the function `f` on the cover defined by `σ`
vanish at the elements `δ` over regular semisimple, non-elliptic elements of `GL_r(F)` that commute
with the section over the centralizer of their projection (the good elements), for every regular
right-invariant measure on the quotient by the centralizer. -/
def HasVanishingNonEllipticCoverOrbitalIntegrals {A : Type*} [CommGroup A]
    (σ : CentralTwoCocycle (GeneralLinear r F) A) (f : σ.Extension → ℂ) : Prop :=
  ∀ δ : σ.Extension, IsRegularSemisimple (projection σ δ) →
    ¬ IsRegularElliptic (projection σ δ) →
    (∀ c ∈ BaseChange.glCentralizer (projection σ δ), Commute (sectionMap σ c) δ) →
    ∀ ν : Measure (LeftQuotient (BaseChange.glCentralizer (projection σ δ))), ν.Regular →
      (∀ g, MeasurePreserving (rightTranslate (BaseChange.glCentralizer (projection σ δ)) g) ν ν) →
      coverOrbitalIntegral σ (projection σ δ) δ ν f = 0

end LocalConditions

/-- **Flicker–Kazhdan, Proposition of §20 and (20.1): comparison of the trace formulas.**

The setting is that of `KPGlobalLiftStatement`. Let `π` (`S`) be a cuspidal automorphic
representation of `GL_r(𝔸_K)`, trivial on the split centre and spherical at the infinite places,
and `V` a finite set of finite places containing distinct places `u₀`, `u₁`, such that `|n|_v = 1`
and `π` has a `GL_r(𝒪_v)`-fixed vector at every finite `v ∉ V`. For `v ∈ V` let `τ v` be the
local component of `π` at `v`, with central character `ω v` trivial on `μ_n(K_v)`, and fix Haar
measures on `GL_r(K_v)`, on the twisted local cover, and on their centers. Then there are a
constant `C ≠ 0` and a family of genuine discrete automorphic representations `Vi i` of the
cover, lifting `π` at every finite place outside `V`, with irreducible local components `τt i v`
at the places of `V`, such that for all locally constant compactly supported `f v`, `ft v`
(`v ∈ V`) matching through their central averages, supercusp forms at `u₀`, with orbital
integrals vanishing off the elliptic set at `u₀` and `u₁`, and vanishing on the singular set at
`u₁`, the family `i ↦ ∏_{v ∈ V} tr τt i v (ft v)` is summable and
`∏_{v ∈ V} tr τ v (f v) = C · ∑' i, ∏_{v ∈ V} tr τt i v (ft v)`. -/
def KPTraceComparisonStatement : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [CompactSpace (AdeleQuotient K)] (n : ℕ) [NeZero n]
    (hζ : (primitiveRoots n K).Nonempty) (r' : ℕ), 0 < r' →
  ∀ (c : ℤ)
    (hc : ∀ v : KTheory.NumberFieldPlace K,
      (typeASteinbergProjection (r' + 1) (placeCompletion K v)).ker ≤
        Subgroup.center (TypeASteinbergGroup (r' + 1) (placeCompletion K v)))
    (ρ : ∀ v : KTheory.NumberFieldPlace K,
      (typeASteinbergProjection (r' + 1) (placeCompletion K v)).ker →* rootsOfUnity n K)
    (J : ∀ v : KTheory.NumberFieldPlace K,
      Subgroup (Matrix.SpecialLinearGroup (Fin (r' + 1 + 1)) (placeCompletion K v)))
    (hJ : ∀ v ∈ kpNumberFieldTamePlaces (K := K) n,
      J v = integralSpecialLinear (r' + 1 + 1) (kpNumberFieldIntegralRings v))
    (s : ∀ v : KTheory.NumberFieldPlace K,
      J v →* (steinbergPushoutCocycle (hc v) (ρ v)).Extension)
    (hs : ∀ v (x : J v), (s v x).right = x.val)
    (hcoeff : ∀ v : KTheory.NumberFieldPlace K, ∀ (α : TypeARoot (r' + 1 + 1))
      (a b : (placeCompletion K v)ˣ),
      ρ v (typeASteinbergDefect α a b) =
        (WeilHilbertSymbol.kpNumberFieldPlacePairing hζ v a b)⁻¹)
    (hTor : Function.Injective (typeATorusQuotientProjection (r' + 1) K))
    [∀ v, TopologicalSpace
      ((WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs).localCocycle
        v).Extension]
    [∀ v, IsTopologicalGroup
      ((WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs).localCocycle
        v).Extension],
    (∀ᶠ v in cofinite,
      IsOpen ((WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs).liftedLevel v :
        Set ((WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs).localCocycle
          v).Extension)) →
    (∀ v, IsLocalHomeomorph
      (projection ((WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs).localCocycle
        v))) →
  ∀ (ε : rootsOfUnity n K →* ℂˣ) (hε : Function.Injective ε)
    (e : ∀ v : HeightOneSpectrum (𝓞 K),
      FiniteCompletion K v ≃+* (HeightOneSpectrum.adicAbv K v).Completion),
    (∀ v, Continuous (e v) ∧ Continuous (e v).symm) →
    (∀ v (x : K), e v (algebraMap K (FiniteCompletion K v) x) =
      algebraMap K (HeightOneSpectrum.adicAbv K v).Completion x) →
  ∀ (ν : Measure (KPAutomorphicQuotient
      (WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs)
      (WeilHilbertSymbol.kpNumberFieldAdelicRationalLift hζ c hc ρ hJ s hs hcoeff hTor)))
    (hν : IsKPQuotientRightInvariant _ _ ν), ν ≠ 0 → IsFiniteMeasure ν →
  -- The cuspidal representation `π` and the finite set `V` of finite places.
  ∀ S : CuspidalOperatorRealization K r', CuspidalPairPoles.IsTrivialOnSplitCentre S →
    IsCuspidalRealizationSphericalAtInfinity S →
  ∀ (V : Finset (HeightOneSpectrum (𝓞 K))) (u₀ u₁ : HeightOneSpectrum (𝓞 K)),
    u₀ ∈ V → u₁ ∈ V → u₀ ≠ u₁ →
    (∀ v ∉ V, HeightOneSpectrum.adicAbv K v (n : K) = 1) →
    (∀ v ∉ V, ∃ φ : S.realization.Space, φ ≠ 0 ∧
      ∀ k ∈ FiniteAdelicGL.localIntegral K (r' + 1) v,
        S.realization.localRepresentation v k φ = φ) →
  -- The local components of `π` at the places of `V`, with their central characters.
  ∀ (W : V → Type) [∀ v, AddCommGroup (W v)] [∀ v, Module ℂ (W v)]
    (τ : ∀ v : V, Representation ℂ
      (GeneralLinear (r' + 1) (HeightOneSpectrum.adicAbv K v.1).Completion) (W v))
    (hτ : ∀ v, IsAdmissible (τ v))
    (ω : ∀ v : V, (HeightOneSpectrum.adicAbv K v.1).Completionˣ →* ℂˣ),
    (∀ v, (τ v).IsIrreducible ∧
      IsCuspidalRealizationLocalComponent S v.1
        (MonoidHom.comp (τ v) (Matrix.GeneralLinearGroup.map (e v.1).toRingHom)) ∧
      HasScalarCharacter (τ v) GeneralLinear.scalar (ω v) ∧
      ∀ ζ : rootsOfUnity n (HeightOneSpectrum.adicAbv K v.1).Completion,
        ω v (ζ : (HeightOneSpectrum.adicAbv K v.1).Completionˣ) = 1) →
  -- Borel σ-algebras on `GL_r(K_v)` and `K_vˣ`.
  letI : ∀ v : V,
      MeasurableSpace (GeneralLinear (r' + 1) (HeightOneSpectrum.adicAbv K v.1).Completion) :=
    fun _ => borel _
  haveI : ∀ v : V,
      BorelSpace (GeneralLinear (r' + 1) (HeightOneSpectrum.adicAbv K v.1).Completion) :=
    fun _ => ⟨rfl⟩
  letI : ∀ v : V,
      MeasurableSpace (HeightOneSpectrum.adicAbv K v.1).Completionˣ := fun _ => borel _
  haveI : ∀ v : V,
      BorelSpace (HeightOneSpectrum.adicAbv K v.1).Completionˣ := fun _ => ⟨rfl⟩
  haveI : ∀ v : V,
      TotallyDisconnectedSpace
        (GeneralLinear (r' + 1) (HeightOneSpectrum.adicAbv K v.1).Completion) :=
    fun _ => LocalFieldTopology.generalLinear_totallyDisconnectedSpace _ _
  -- The local covers at the places of `V`, with the topology of the factors of the adelic cover.
  ∀ [∀ v : V, TopologicalSpace (kpFinitePlaceTwistedCocycle hζ v.1 c hc ρ).Extension]
    [∀ v : V, IsTopologicalGroup (kpFinitePlaceTwistedCocycle hζ v.1 c hc ρ).Extension]
    [∀ v : V, T2Space (kpFinitePlaceTwistedCocycle hζ v.1 c hc ρ).Extension]
    [∀ v : V, LocallyCompactSpace (kpFinitePlaceTwistedCocycle hζ v.1 c hc ρ).Extension]
    [∀ v : V, TotallyDisconnectedSpace (kpFinitePlaceTwistedCocycle hζ v.1 c hc ρ).Extension],
    (∀ v : V, IsHomeomorph
      ((WeilHilbertSymbol.kpFinitePlaceCoverEquiv hζ v.1 c hc ρ hJ s hs).trans
        (kpFinitePlaceTwistedCoverEquiv hζ v.1 c hc ρ).symm)) →
  letI : ∀ v : V, MeasurableSpace (kpFinitePlaceTwistedCocycle hζ v.1 c hc ρ).Extension :=
    fun _ => borel _
  haveI : ∀ v : V, BorelSpace (kpFinitePlaceTwistedCocycle hζ v.1 c hc ρ).Extension :=
    fun _ => ⟨rfl⟩
  -- Haar measures on the groups and on their centers.
  ∀ (μ : ∀ v : V, Measure (GeneralLinear (r' + 1) (HeightOneSpectrum.adicAbv K v.1).Completion))
    [∀ v, (μ v).IsHaarMeasure]
    (μt : ∀ v : V, Measure (kpFinitePlaceTwistedCocycle hζ v.1 c hc ρ).Extension)
    [∀ v, (μt v).IsHaarMeasure]
    (μZ : ∀ v : V, Measure (HeightOneSpectrum.adicAbv K v.1).Completionˣ)
    [∀ v, (μZ v).IsHaarMeasure]
    (μZt : ∀ v : V, Measure (Subgroup.center (kpFinitePlaceTwistedCocycle hζ v.1 c hc ρ).Extension))
    [∀ v, (μZt v).IsHaarMeasure],
  ∃ C : ℂ, C ≠ 0 ∧
  -- The discrete automorphic representations of the cover lifting `π` outside `V`, with their
  -- local components at the places of `V`.
  ∃ (ι : Type) (Vi : ι → Submodule ℂ (Lp ℂ 2 ν)) (Wt : ι → V → Type)
    (_ : ∀ i v, AddCommGroup (Wt i v)) (_ : ∀ i v, Module ℂ (Wt i v))
    (τt : ∀ i (v : V),
      Representation ℂ (kpFinitePlaceTwistedCocycle hζ v.1 c hc ρ).Extension (Wt i v))
    (hτt : ∀ i v, IsAdmissible (τt i v)),
    (∀ i, IsKPDiscreteAutomorphicRepresentation ν hν ε (Vi i) ∧
      (∀ v ∉ V, IsKPFinitePlaceGlobalLift hζ v c hc ρ hJ s hs ε hε e ν hν S (Vi i)) ∧
      ∀ v : V, IsKPL2RightTranslationIsotypic ν hν (τt i v)
          (kpFinitePlaceTwistedAdelicEmbedding hζ v.1 c hc ρ hJ s hs) (Vi i) ∧
        (τt i v).IsIrreducible) ∧
    -- The identity for matching test functions at the places of `V`.
    ∀ (f : ∀ v : V, SchwartzBruhat
        (GeneralLinear (r' + 1) (HeightOneSpectrum.adicAbv K v.1).Completion))
      (ft : ∀ v : V, SchwartzBruhat (kpFinitePlaceTwistedCocycle hζ v.1 c hc ρ).Extension),
      (∀ v : V, AreKPCentralAverageMatching (kpFinitePlace_natCast_ne_zero v.1)
        (WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ v.1 0 hc ρ)
        (WeilHilbertSymbol.kpFinitePlaceHilbertPairing hζ v.1) c
        (kpFinitePlaceCoefficientCharacter hζ v.1 ε hε) (μZ v) (μZt v) (ω v) (f v) (ft v)) →
      -- Supercusp forms at `u₀`.
      (∀ v : V, v.1 = u₀ →
        IsGLSupercuspForm (f v) ∧
          IsCoverSupercuspForm (kpFinitePlaceTwistedCocycle hζ v.1 c hc ρ) (ft v)) →
      -- Orbital integrals vanishing off the elliptic set at `u₀` and `u₁`.
      (∀ v : V, (v.1 = u₀ ∨ v.1 = u₁) →
        HasVanishingNonEllipticOrbitalIntegrals (f v) ∧
        HasVanishingNonEllipticCoverOrbitalIntegrals (kpFinitePlaceTwistedCocycle hζ v.1 c hc ρ)
          (ft v)) →
      -- Vanishing on the singular set at `u₁`.
      (∀ v : V, v.1 = u₁ →
        (∀ g, ¬ IsRegularSemisimple g → f v g = 0) ∧
        ∀ g, ¬ IsRegularSemisimple (projection (kpFinitePlaceTwistedCocycle hζ v.1 c hc ρ) g) →
          ft v g = 0) →
      Summable (fun i => ∏ v : V, Character.distribution (μt v) (τt i v) (hτt i v) (ft v)) ∧
      ∏ v : V, Character.distribution (μ v) (τ v) (hτ v) (f v) =
        C * ∑' i, ∏ v : V, Character.distribution (μt v) (τt i v) (hτt i v) (ft v)

end Langlands.KazhdanPatterson
