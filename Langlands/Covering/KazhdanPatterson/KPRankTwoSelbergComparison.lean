import Langlands.Covering.KazhdanPatterson.KPRankTwoNonexceptional
import Langlands.Automorphic.CuspidalSpectralPresentation
import Langlands.Covering.KazhdanPatterson.KPRankTwoPolynomialTrace

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Filter MeasureTheory Langlands.Global Langlands.Covering.GenuineAutomorphic
open Langlands.GeneralLinear Langlands.Automorphic NumberField Langlands.Unramified
open IsDedekindDomain KTheory GlobalClassFieldTheory.Reciprocity
open NormalizedTwoCocycle.Extension (projection inl)
open Langlands.HarmonicAnalysis MeasureTheory.Measure Langlands.HarmonicAnalysis.Distribution
open scoped ContDiff

attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

open GeneralLinear.Iwasawa (diagonalUnits)

open scoped ComplexConjugate

/-- The remaining term in the comparison is a sum of absolutely integrable lines.
The two generators act on each such line by a cosine and a constant. -/
def KPIntertwiningLines {H : Type} [Ring H] [Algebra ℂ H] [Star H]
    (U V : H) (τ : H →ₐ[ℂ] ℂ) (M : ℝ) (E : H → ℂ) : Prop :=
  ∃ (L : Type) (ρ : L → ℝ → H →ₐ[ℂ] ℂ) (d : L → ℝ → ℂ),
    (∀ l s, ρ l s (star U) = conj (ρ l s U) ∧ ρ l s (star V) = conj (ρ l s V)) ∧
    (∀ l, ∃ (a b : ℂ) (freq θ : ℝ), a ≠ 0 ∧ freq ≠ 0 ∧
      ∀ s, ρ l s U = a * Real.cos (freq * s + θ) ∧ ρ l s V = b) ∧
    (∀ l s, ‖ρ l s U - τ U‖ ^ 2 + ‖ρ l s V - τ V‖ ^ 2 ≤ M) ∧
    (∀ l, Integrable (d l)) ∧ (Summable fun l => ∫ s, ‖d l s‖) ∧
    ∀ f : H, HasSum (fun l => ∫ s, ρ l s f * d l s) (E f)

/-- The unscaled comparison for finite spherical insertions and one free test at
an outside place. The auxiliary coefficients include the signs of their terms. -/
def KPRankTwoSelbergComparison {K : Type} [Field K] [NumberField K]
    [CompactSpace (AdeleQuotient K)] (S : CuspidalOperatorRealization K 1)
    (t : SpectralSystem (Global.FinitePlace K) 2) (V : Finset (Global.FinitePlace K))
    {I F G : Type} (source : I → Global.FinitePlace K → (Fin 2 → ℂˣ) → Prop)
    (P : F → G → Prop) (p : I → G → ℂ) (q : F → ℂ) : Prop :=
  let W := {v // v ∉ V}
  ∃ (J : Type) (w₀ : W) (H : W → Type) (_ : ∀ w, Ring (H w))
    (_ : ∀ w, Algebra ℂ (H w)) (_ : ∀ w, Star (H w)) (U D : ∀ w, H w)
    (χ : I ⊕ J → ∀ w, H w →ₐ[ℂ] ℂ) (τ : ∀ w, H w →ₐ[ℂ] ℂ) (M : W → ℝ)
    (z : I ⊕ J → W → Fin 2 → ℂˣ) (y : W → Fin 2 → ℂˣ),
    (∀ w, 0 < M w) ∧
    (∀ k w, ‖χ k w (U w) - τ w (U w)‖ ^ 2 + ‖χ k w (D w) - τ w (D w)‖ ^ 2 ≤ M w) ∧
    (∀ k w, χ k w (star (U w)) = conj (χ k w (U w)) ∧
      χ k w (star (D w)) = conj (χ k w (D w))) ∧
    (∀ w, τ w (star (U w)) = conj (τ w (U w)) ∧ τ w (star (D w)) = conj (τ w (D w))) ∧
    (∀ k w, χ k w (U w) = (z k w 0 : ℂ) + z k w 1 ∧
      χ k w (D w) = (z k w 0 : ℂ) * z k w 1) ∧
    (∀ w, τ w (U w) = (y w 0 : ℂ) + y w 1 ∧ τ w (D w) = (y w 0 : ℂ) * y w 1) ∧
    (∀ w : W, ∀ ht : w.val ∉ t.exceptional,
      (Eigenvalues.ofTuple (y w)).eulerPolynomial = t.eulerPolynomial w.val ht) ∧
    (∀ i w, source i w.val (z (.inl i) w)) ∧
    (∀ j, ∃ (B : IsobaricData K) (u : SpectralSystem (Global.FinitePlace K) B.rank),
      B ≠ IsobaricData.ofCuspidal (PositiveRankCuspidalClass.ofFixedRank S.isoClass) ∧
      IsobaricData.HasSpectralSystem.{0, 0} B u ∧
      ∀ᶠ v in cofinite, ∀ (hv : v ∉ V) (hu : v ∉ u.exceptional),
        (Eigenvalues.ofTuple (z (.inr j) ⟨v, hv⟩)).eulerPolynomial = u.eulerPolynomial v hu) ∧
    ∃ (b : ℂ) (a : I → ℂ), b ≠ 0 ∧ ∀ f ft, P f ft → ∃ c : J → ℂ,
      ∀ (T : Finset W) (h : ∀ w, H w),
        let A := fun k => (∏ w ∈ T, χ k w (h w)) * Sum.elim (fun i => a i * p i ft) c k
        let B := (∏ w ∈ T, τ w (h w)) * (b * q f)
        Summable A ∧ (∀ g, Summable fun k => χ k w₀ g * A k) ∧
        KPIntertwiningLines (U w₀) (D w₀) (τ w₀) (M w₀)
          (fun g => (∑' k, χ k w₀ g * A k) - τ w₀ g * B)

set_option maxHeartbeats 1500000 in
/-- Unramified power parameters of an inducing character for a principal
series containing an irreducible model of the local component. -/
def KPOutsidePrincipalEmbedding {K : Type} [Field K] [NumberField K] [CompactSpace (AdeleQuotient K)]
    {n : ℕ} [NeZero n] (hζ : (primitiveRoots n K).Nonempty) (v : HeightOneSpectrum (𝓞 K))
    (hc : ∀ v : KTheory.NumberFieldPlace K,
      (typeASteinbergProjection 2 (placeCompletion K v)).ker ≤
        Subgroup.center (TypeASteinbergGroup 2 (placeCompletion K v)))
    (ρ : ∀ v : KTheory.NumberFieldPlace K,
      (typeASteinbergProjection 2 (placeCompletion K v)).ker →* rootsOfUnity n K)
    {J : ∀ v : KTheory.NumberFieldPlace K,
      Subgroup (Matrix.SpecialLinearGroup (Fin 3) (placeCompletion K v))}
    (hJ : ∀ v ∈ kpNumberFieldTamePlaces (K := K) n,
      J v = integralSpecialLinear 3 (kpNumberFieldIntegralRings v))
    (s : ∀ v : KTheory.NumberFieldPlace K,
      J v →* (steinbergPushoutCocycle (hc v) (ρ v)).Extension)
    (hs : ∀ v (x : J v), (s v x).right = x.val)
    [∀ w, TopologicalSpace
      ((WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ 0 hc ρ hJ s hs).localCocycle
        w).Extension]
    (ε : rootsOfUnity n K →* ℂˣ) (hε : Function.Injective ε)
    {σ : RationalGL K 2 →*
      (WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ 0 hc ρ hJ s hs).cocycle.Extension}
    (ν : Measure (KPAutomorphicQuotient
      (WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ 0 hc ρ hJ s hs) σ))
    (hν : IsKPQuotientRightInvariant _ _ ν)
    (Y : Submodule ℂ (Lp ℂ 2 ν)) (z : Fin 2 → ℂˣ) : Prop :=
  let F := (HeightOneSpectrum.adicAbv K v).Completion
  let H := WeilHilbertSymbol.kpFinitePlaceHilbertPairing hζ v
  let G := kpFinitePlaceTwistedCocycle hζ v 0 hc ρ
  ∃ (D : LocalSplitData (projection G))
    (hG : ∀ t u : Fin 2 → Fˣ, G (diagonalUnits t, diagonalUnits u) = torusPairing H 0 t u)
    (P : KPPrincipalSeriesCharacter G D (kpFinitePlaceCoefficientCharacter hζ v ε hε)),
    letI := D.topology
    @IsHomeomorph _ _ _ D.topology
      ((WeilHilbertSymbol.kpFinitePlaceCoverEquiv hζ v 0 hc ρ hJ s hs).trans
        (kpFinitePlaceTwistedCoverEquiv hζ v 0 hc ρ).symm) ∧
    (∀ i (a : Fˣ), P.rankTwoParameter H hG (kpFinitePlace_rootsOfUnity_pow v) i a =
      z i ^ (LocalFieldData.ofInstances F).ord (a : F)) ∧
    ∃ L : KPGenuineSmoothRep.{0,0} G D.topology (kpFinitePlaceCoefficientCharacter hζ v ε hε),
      L.obj.IsIrreducible ∧ IsKPL2RightTranslationIsotypic ν hν L.obj.representation
        (kpFinitePlaceTwistedAdelicEmbedding hζ v 0 hc ρ hJ s hs) Y ∧
      SmoothRep.IsSubrepresentation L.obj (P.principalSeries (kpFinitePlace_natCast_ne_zero v)).obj

set_option maxHeartbeats 6000000 in
/-- Spherical trace formula with an explicit continuous remainder for even degree at twist zero. -/
def KPRankTwoSelbergComparisonStatement : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [CompactSpace (AdeleQuotient K)] (n : ℕ) [NeZero n] (_hn : Even n)
    (hζ : (primitiveRoots n K).Nonempty)
    (hc : ∀ v : KTheory.NumberFieldPlace K,
      (typeASteinbergProjection 2 (placeCompletion K v)).ker ≤
        Subgroup.center (TypeASteinbergGroup 2 (placeCompletion K v)))
    (ρ : ∀ v : KTheory.NumberFieldPlace K,
      (typeASteinbergProjection 2 (placeCompletion K v)).ker →* rootsOfUnity n K)
    (J : ∀ v : KTheory.NumberFieldPlace K,
      Subgroup (Matrix.SpecialLinearGroup (Fin 3) (placeCompletion K v)))
    (hJ : ∀ v ∈ kpNumberFieldTamePlaces (K := K) n,
      J v = integralSpecialLinear 3 (kpNumberFieldIntegralRings v))
    (s : ∀ v : KTheory.NumberFieldPlace K,
      J v →* (steinbergPushoutCocycle (hc v) (ρ v)).Extension)
    (hs : ∀ v (x : J v), (s v x).right = x.val)
    (hcoeff : ∀ v : KTheory.NumberFieldPlace K, ∀ (α : TypeARoot 3)
      (a b : (placeCompletion K v)ˣ),
      ρ v (typeASteinbergDefect α a b) =
        (WeilHilbertSymbol.kpNumberFieldPlacePairing hζ v a b)⁻¹)
    (hTor : Function.Injective (typeATorusQuotientProjection 2 K))
    [∀ v, TopologicalSpace
      ((WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ 0 hc ρ hJ s hs).localCocycle
        v).Extension]
    [∀ v, IsTopologicalGroup
      ((WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ 0 hc ρ hJ s hs).localCocycle
        v).Extension],
    (∀ᶠ v in cofinite,
      IsOpen ((WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ 0 hc ρ hJ s hs).liftedLevel v :
        Set ((WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ 0 hc ρ hJ s hs).localCocycle
          v).Extension)) →
    (∀ v, IsLocalHomeomorph
      (projection ((WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ 0 hc ρ hJ s hs).localCocycle
        v))) →
  ∀ (ε : rootsOfUnity n K →* ℂˣ) (hε : Function.Injective ε)
    (e : ∀ v : HeightOneSpectrum (𝓞 K),
      FiniteCompletion K v ≃+* (HeightOneSpectrum.adicAbv K v).Completion),
    (∀ v, Continuous (e v) ∧ Continuous (e v).symm) →
    (∀ v (x : K), e v (algebraMap K (FiniteCompletion K v) x) =
      algebraMap K (HeightOneSpectrum.adicAbv K v).Completion x) →
  ∀ (ν : Measure (KPAutomorphicQuotient
      (WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ 0 hc ρ hJ s hs)
      (WeilHilbertSymbol.kpNumberFieldAdelicRationalLift hζ 0 hc ρ hJ s hs hcoeff hTor)))
    (hν : IsKPQuotientRightInvariant _ _ ν), ν ≠ 0 → IsFiniteMeasure ν →
  ∀ S : CuspidalOperatorRealization K 1, CuspidalPairPoles.IsTrivialOnSplitCentre S →
    IsCuspidalRealizationSphericalAtInfinity S →
    (∀ v, IsKPMeticLocalComponent n S v (e v)) →
  ∀ (t : SpectralSystem (Global.FinitePlace K) 2),
    CuspidalOperatorRealization.IsoClass.HasSpectralSystem.{0, 0} S.isoClass t →
  ∃ V₀ : Finset (HeightOneSpectrum (𝓞 K)),
  ∀ (V : Finset (HeightOneSpectrum (𝓞 K))), V₀ ⊆ V →
  let G := fun v : V => (kpFinitePlaceTwistedCocycle hζ v.1 0 hc ρ).Extension
  ∀ (W : V → Type) [∀ v, AddCommGroup (W v)] [∀ v, Module ℂ (W v)]
    (τ : ∀ v : V, Representation ℂ
      (GeneralLinear 2 (HeightOneSpectrum.adicAbv K v.1).Completion) (W v))
    (D : ∀ v : V, LocalSplitData (projection (kpFinitePlaceTwistedCocycle hζ v.1 0 hc ρ)))
    (hτ : ∀ v, IsAdmissible (τ v)),
    (∀ v : V, (τ v).IsIrreducible ∧ IsCuspidalRealizationLocalComponent S v.1
        (MonoidHom.comp (τ v) (Matrix.GeneralLinearGroup.map (e v.1).toRingHom)) ∧
      @IsHomeomorph _ _ _ (D v).topology
        ((WeilHilbertSymbol.kpFinitePlaceCoverEquiv hζ v.1 0 hc ρ hJ s hs).trans
          (kpFinitePlaceTwistedCoverEquiv hζ v.1 0 hc ρ).symm)) →
  letI : ∀ v, TopologicalSpace (G v) := fun v => (D v).topology
  haveI : ∀ v, IsTopologicalGroup (G v) := fun v => (D v).isTopologicalGroup
  haveI : ∀ v, T2Space (G v) := fun v => (D v).t2Space
  haveI : ∀ v, LocallyCompactSpace (G v) := fun v => (D v).locallyCompactSpace
  haveI : ∀ v, TotallyDisconnectedSpace (G v) := fun v => by
    let F := (HeightOneSpectrum.adicAbv K v.1).Completion
    have := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F 2
    exact (D v).totallyDisconnectedSpace
  letI : ∀ v, MeasurableSpace (G v) := fun _ => borel _
  haveI : ∀ v, BorelSpace (G v) := fun _ => ⟨rfl⟩
  let L := fun v : V => GeneralLinear 2 (HeightOneSpectrum.adicAbv K v.1).Completion
  haveI : ∀ v, T2Space (L v) := fun _ => LocalFieldTopology.generalLinear_t2Space _ 2
  haveI : ∀ v, LocallyCompactSpace (L v) := fun _ => LocalFieldTopology.generalLinear_locallyCompactSpace _ 2
  haveI : ∀ v, TotallyDisconnectedSpace (L v) := fun _ => LocalFieldTopology.generalLinear_totallyDisconnectedSpace _ 2
  letI : ∀ v, MeasurableSpace (L v) := fun _ => borel _
  haveI : ∀ v, BorelSpace (L v) := fun _ => ⟨rfl⟩
  ∀ (μ : ∀ v, Measure (G v)) [∀ v, IsHaarMeasure (μ v)],
  ∃ (m : ∀ v, Measure (L v)) (_ : ∀ v, IsHaarMeasure (m v))
    (ι : Type) (X : ι → Submodule ℂ (Lp ℂ 2 ν)),
    (∀ i, IsKPDiscreteAutomorphicRepresentation ν hν ε (X i)) ∧
    ∀ (U : ι → V → Type)
    (_ : ∀ i v, AddCommGroup (U i v)) (_ : ∀ i v, Module ℂ (U i v))
    (π : ∀ i v, Representation ℂ (G v) (U i v)) (hπ : ∀ i v, IsAdmissible (π i v)),
    (∀ i (v : V), IsKPL2RightTranslationIsotypic ν hν (π i v)
        (kpFinitePlaceTwistedAdelicEmbedding hζ v.1 0 hc ρ hJ s hs) (X i) ∧
        (π i v).IsIrreducible) →
    KPRankTwoSelbergComparison S t V
      (fun i v => KPOutsidePrincipalEmbedding hζ v hc ρ hJ s hs ε hε ν hν (X i))
      (fun (f : ∀ v, SchwartzBruhat (L v)) (ft : ∀ v, SchwartzBruhat (G v)) =>
        ∀ v : V, IsAntiGenuine (inl (kpFinitePlaceTwistedCocycle hζ v.1 0 hc ρ))
          (kpFinitePlaceCoefficientCharacter hζ v.1 ε hε).val (ft v) ∧
        ∀ x : L v, JacquetLanglands.IsRegularSemisimple (x ^ n) →
          KPHeckeIntegralIdentity (kpFinitePlaceTwistedCocycle hζ v.1 0 hc ρ) (f v) (ft v) x
            (kpTwistedStarMap (kpFinitePlace_natCast_ne_zero v.1)
              (WeilHilbertSymbol.kpFinitePlaceLocalCocycle (r := 2) hζ v.1 0 hc ρ)
              (WeilHilbertSymbol.kpFinitePlaceHilbertPairing hζ v.1) 0 x))
      (fun i ft => ∏ v, Character.distribution (μ v) (π i v) (hπ i v) (ft v))
      (fun f => ∏ v, Character.distribution (m v) (τ v) (hτ v) (f v))

end Langlands.KazhdanPatterson
