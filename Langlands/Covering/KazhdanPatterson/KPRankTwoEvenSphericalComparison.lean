import Langlands.Covering.KazhdanPatterson.KPRankTwoLiftedTraceIdentityStatement
import Langlands.Covering.KazhdanPatterson.KPCuspidalLiftedTraceIdentityStatement
import Langlands.TraceFormula.BoundedCharacterSeparationProof

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Filter MeasureTheory Langlands.Global Langlands.Covering.GenuineAutomorphic
open Langlands.GeneralLinear Langlands.Automorphic NumberField
open IsDedekindDomain KTheory GlobalClassFieldTheory.Reciprocity
open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

open Langlands.HarmonicAnalysis MeasureTheory.Measure

/-- A signed trace expansion with a distinguished joint eigensystem. The
coefficients on its fibre have a common nonzero normalization. -/
def KPWeightedSphericalComparison (W ι F : Type) (p : F → ι → ℂ) (q : F → ℂ) : Prop :=
  ∃ (J : Type) (R : W → Type) (_ : ∀ w, Semiring (R w)) (_ : ∀ w, Algebra ℂ (R w))
    (χ : J → ∀ w, R w →ₐ[ℂ] ℂ) (c : F → J → ℂ) (j₀ : J)
    (e : Option ι ≃ {j // ∀ w, χ j w = χ j₀ w}) (a : ℂ),
    a ≠ 0 ∧ (e none).val = j₀ ∧
    (∀ f, c f j₀ = -(a * q f)) ∧ (∀ f i, c f (e (some i)).val = a * p f i) ∧
    (∀ w (h : R w), ∃ C : ℝ, ∀ j, ‖χ j w h‖ ≤ C) ∧
    (∀ w (h : R w), ∃ h' : R w, ∀ j, χ j w h' = starRingEnd ℂ (χ j w h)) ∧
    ∀ f (T : Finset W) (h : ∀ w, R w),
      HasSum (fun j => c f j * ∏ w ∈ T, χ j w (h w)) 0

/-- Isolate the specified fibre, remove the signed term, and undo the normalization. -/
theorem KPWeightedSphericalComparison.hasSum {W ι F : Type} {p : F → ι → ℂ} {q : F → ℂ}
    (h : KPWeightedSphericalComparison W ι F p q) (f : F) : HasSum (p f) (q f) := by
  classical
  obtain ⟨J, R, sR, aR, χ, c, j₀, e, a, ha, he, hq, hp, hb, hc, hsum⟩ := h
  let _ := sR
  let _ := aR
  have hs : Summable (c f) := by
    simpa using (hsum f ∅ (fun _ => 1)).summable
  have hzero := TraceFormula.boundedCharacterSeparation J W R χ (c f) hs hb hc (hsum f) j₀
  have hopt : HasSum (fun k => c f (e k).val) 0 := e.hasSum_iff.mpr hzero
  let d : Option ι → ℂ := fun k => c f (e k).val + if k = none then a * q f else 0
  have hd : HasSum d (a * q f) := by
    simpa only [zero_add] using hopt.add (hasSum_ite_eq (none : Option ι) (a * q f))
  have hd' : HasSum (d ∘ some) (a * q f) := by
    refine (Function.Injective.hasSum_iff (g := @some ι) (by exact Option.some_injective _) ?_).mpr hd
    rintro (_ | i) hne
    · simp [d, he, hq]
    · exact (hne ⟨i, rfl⟩).elim
  simpa [Function.comp_def, d, hp, ← mul_assoc, ha] using hd'.mul_left a⁻¹

set_option maxHeartbeats 1600000 in
/-- The rank-two signed spherical comparison in even degree, for all sufficiently large sets. -/
def KPRankTwoEvenSphericalComparisonStatement : Prop :=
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
  ∃ V₀ : Finset (HeightOneSpectrum (𝓞 K)),
  ∀ (V : Finset (HeightOneSpectrum (𝓞 K))), V₀ ⊆ V →
  let G := fun v : V => (kpFinitePlaceTwistedCocycle hζ v.1 0 hc ρ).Extension
  ∀ (W : V → Type) [∀ v, AddCommGroup (W v)] [∀ v, Module ℂ (W v)]
    (τ : ∀ v : V, Representation ℂ
      (GeneralLinear 2 (HeightOneSpectrum.adicAbv K v.1).Completion) (W v))
    (D : ∀ v : V, LocalSplitData (projection (kpFinitePlaceTwistedCocycle hζ v.1 0 hc ρ)))
    (Wt : V → Type) [∀ v, AddCommGroup (Wt v)] [∀ v, Module ℂ (Wt v)]
    (τt : ∀ v, Representation ℂ (G v) (Wt v)),
    (∀ v : V, IsCuspidalRealizationLocalComponent S v.1
        (MonoidHom.comp (τ v) (Matrix.GeneralLinearGroup.map (e v.1).toRingHom)) ∧
      @IsHomeomorph _ _ _ (D v).topology
        ((WeilHilbertSymbol.kpFinitePlaceCoverEquiv hζ v.1 0 hc ρ hJ s hs).trans
          (kpFinitePlaceTwistedCoverEquiv hζ v.1 0 hc ρ).symm) ∧
      IsKPCharacterLift (kpFinitePlace_natCast_ne_zero v.1)
        (WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ v.1 0 hc ρ)
        (WeilHilbertSymbol.kpFinitePlaceHilbertPairing hζ v.1) 0 (D v)
        (kpFinitePlaceCoefficientCharacter hζ v.1 ε hε) (τt v) (τ v)) →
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
  ∀ (μ : ∀ v, Measure (G v)) [∀ v, IsHaarMeasure (μ v)] (ht : ∀ v, IsAdmissible (τt v)),
  ∃ (ι : Type) (X : ι → Submodule ℂ (Lp ℂ 2 ν)) (U : ι → V → Type)
    (_ : ∀ i v, AddCommGroup (U i v)) (_ : ∀ i v, Module ℂ (U i v))
    (π : ∀ i v, Representation ℂ (G v) (U i v)) (hπ : ∀ i v, IsAdmissible (π i v)),
    (∀ i, IsKPDiscreteAutomorphicRepresentation ν hν ε (X i) ∧
      (∀ v ∉ V, IsKPFinitePlaceGlobalLift hζ v 0 hc ρ hJ s hs ε hε e ν hν S (X i)) ∧
      ∀ v : V, IsKPL2RightTranslationIsotypic ν hν (π i v)
        (kpFinitePlaceTwistedAdelicEmbedding hζ v.1 0 hc ρ hJ s hs) (X i) ∧
        (π i v).IsIrreducible) ∧
    KPWeightedSphericalComparison (Option {v // v ∉ V}) ι (∀ v, SchwartzBruhat (G v))
      (fun f i => ∏ v, Character.distribution (μ v) (π i v) (hπ i v) (f v))
      (fun f => ∏ v, Character.distribution (μ v) (τt v) (ht v) (f v))

set_option maxHeartbeats 2600000 in
/-- The general cuspidal identity suffices in odd degree. In even degree
isolate the desired system in the rank-two spherical comparison. -/
theorem kpRankTwoLiftedTraceIdentity_of_spherical
    (hodd : KPCuspidalLiftedTraceIdentityStatement)
    (heven : KPRankTwoEvenSphericalComparisonStatement) : KPRankTwoLiftedTraceIdentityStatement := by
  intro K _ _ _ n _ hζ hc ρ J hJ s hs hcoeff hTor _ _ hopen hπ
    ε hε e he heK ν hν hne hfin S hsplit hsph hmetic
  rcases Nat.even_or_odd n with hn | hn
  · obtain ⟨V, hV⟩ := heven K n hn hζ hc ρ J hJ s hs hcoeff hTor hopen hπ ε hε e he heK
      ν hν hne hfin S hsplit hsph hmetic
    refine ⟨V, ?_⟩
    intro G W _ _ τ D Wt _ _ τt hl μ _ ht
    obtain ⟨ι, X, U, aU, mU, π, hA, hX, hcomp⟩ := hV V le_rfl W τ D Wt τt hl μ ht
    exact ⟨ι, X, U, aU, mU, π, hA, hX, hcomp.hasSum⟩
  · have hm : KPMezoAssumptionOne n 2 0 := by
      intro i hi hle
      have : i = 2 := by omega
      subst i
      exact ⟨hn.coprime_two_right, by norm_num⟩
    obtain ⟨V, hV⟩ := hodd K n hζ 1 Nat.one_pos 0 hm hc ρ J hJ s hs hcoeff hTor hopen hπ
      ε hε e he heK ν hν hne hfin S hsplit hsph hmetic
    refine ⟨V, ?_⟩
    intro G W _ _ τ D Wt _ _ τt hl μ _ ht
    obtain ⟨ι, X, U, aU, mU, π, hA, hX, _, hsum⟩ := hV V le_rfl W τ D Wt τt hl μ ht
    exact ⟨ι, X, U, aU, mU, π, hA, hX, hsum⟩

end Langlands.KazhdanPatterson
