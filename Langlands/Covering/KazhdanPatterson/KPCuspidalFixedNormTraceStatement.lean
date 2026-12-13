import Langlands.Covering.KazhdanPatterson.KPHeckeMoment
import Langlands.HarmonicAnalysis.Distribution.AntiGenuineProjection
import Langlands.BaseChange.EllipticCharacterCentralProduct
import Langlands.Covering.KazhdanPatterson.KPExceptionalGlobalizationFinitePlace

/-! # Fixed-norm comparison on anti-genuine tests -/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Filter MeasureTheory Langlands.Global Langlands.Covering.GenuineAutomorphic
open Langlands.GeneralLinear Langlands.Automorphic NumberField
open IsDedekindDomain KTheory GlobalClassFieldTheory.Reciprocity
open NormalizedTwoCocycle.Extension (projection inl)
open Langlands.HarmonicAnalysis MeasureTheory.Measure Langlands.HarmonicAnalysis.Distribution

attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

/-- The character of a genuine representation factors through anti-genuine averaging. -/
theorem distribution_antiGenuineProjection {G A W : Type*} [Group G] [Group A] [Fintype A]
    [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G]
    [TotallyDisconnectedSpace G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsHaarMeasure] [AddCommGroup W] [Module ℂ W]
    (π : Representation ℂ G W) (hπ : IsAdmissible π) (j : A →* G) (ε : A →* ℂˣ)
    (h : ∀ a x, π (j a) x = (ε a : ℂ) • x) (f : SchwartzBruhat G) :
    Character.distribution μ π hπ (antiGenuineProjection j ε f) =
      Character.distribution μ π hπ f := by
  have he (a : A) : (ε a : ℂ) * Character.distribution μ π hπ
      (Hecke.TestFunction.pullback (Homeomorph.mulLeft (j a)) f) =
      Character.distribution μ π hπ f := by
    have he' : Hecke.TestFunction.pullback (Homeomorph.mulLeft (j a)) f =
        Hecke.TestFunction.leftTranslate (j a⁻¹) f := by
      ext x
      simp only [Hecke.TestFunction.pullback_apply,
        Hecke.TestFunction.leftTranslate_apply, map_inv, inv_inv]
      rfl
    rw [he', BaseChange.distribution_leftTranslate_of_scalar μ π hπ _ _ (h a⁻¹),
      map_inv, ← mul_assoc, Units.mul_inv, one_mul]
  simp only [antiGenuineProjection, LinearMap.smul_apply, LinearMap.sum_apply, map_smul,
    _root_.map_sum, smul_eq_mul, LinearEquiv.coe_coe, he, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul]
  apply inv_mul_cancel_left₀
  exact_mod_cast (Fintype.card_ne_zero (α := A))

section Local
variable {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n]
  (hζ : (primitiveRoots n K).Nonempty) (v : HeightOneSpectrum (𝓞 K)) {r' : ℕ} (c : ℤ)
  (hc : ∀ w : KTheory.NumberFieldPlace K,
    (typeASteinbergProjection (r' + 1) (placeCompletion K w)).ker ≤
      Subgroup.center (TypeASteinbergGroup (r' + 1) (placeCompletion K w)))
  (ρ : ∀ w : KTheory.NumberFieldPlace K,
    (typeASteinbergProjection (r' + 1) (placeCompletion K w)).ker →* rootsOfUnity n K)
  {J : ∀ w : KTheory.NumberFieldPlace K,
    Subgroup (Matrix.SpecialLinearGroup (Fin (r' + 1 + 1)) (placeCompletion K w))}
  (hJ : ∀ w ∈ kpNumberFieldTamePlaces (K := K) n,
    J w = integralSpecialLinear (r' + 1 + 1) (kpNumberFieldIntegralRings w))
  (s : ∀ w : KTheory.NumberFieldPlace K, J w →* (steinbergPushoutCocycle (hc w) (ρ w)).Extension)
  (hs : ∀ w (x : J w), (s w x).right = x.val)

set_option hygiene false in
local notation "D₀" => WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs

variable [∀ w, TopologicalSpace ((D₀).localCocycle w).Extension]
  {σ : RationalGL K (r' + 1) →* (D₀).cocycle.Extension}
  {ν : Measure (KPAutomorphicQuotient D₀ σ)} {hν : IsKPQuotientRightInvariant D₀ σ ν}
  {ε : rootsOfUnity n K →* ℂˣ} (hε : Function.Injective ε)

set_option maxHeartbeats 1200000 in
/-- An irreducible isotypic component of a genuine summand is genuine for the
local coefficient character transported along the completion embedding. -/
theorem kpFinitePlace_genuine_of_isotypic {W : Type} [AddCommGroup W] [Module ℂ W]
    {π : Representation ℂ (kpFinitePlaceTwistedCocycle hζ v c hc ρ).Extension W}
    {X : Submodule ℂ (Lp ℂ 2 ν)} (hX : IsKPDiscreteAutomorphicRepresentation ν hν ε X)
    (hπ : IsKPL2RightTranslationIsotypic ν hν π
      (kpFinitePlaceTwistedAdelicEmbedding hζ v c hc ρ hJ s hs) X) (hi : π.IsIrreducible) :
    ∀ a x, π (inl _ a) x = ((kpFinitePlaceCoefficientCharacter hζ v ε hε).val a : ℂ) • x := by
  let j := kpFinitePlaceTwistedAdelicEmbedding hζ v c hc ρ hJ s hs
  obtain ⟨T, ⟨hT, hτ⟩, hn⟩ := hπ.1
  let F : π.IntertwiningMap (MonoidHom.comp (kpL2RightAction ν hν) j) :=
    ⟨T, fun a => LinearMap.ext (hτ a)⟩
  have hinj : Function.Injective T := (Representation.IsIrreducible.injective_or_eq_zero F).resolve_right
    fun he => hn (congrArg Representation.IntertwiningMap.toLinearMap he)
  intro a x
  have he : kpFinitePlaceTwistedCoverEquiv hζ v c hc ρ (inl _ a) = inl _ a := by
    apply NormalizedTwoCocycle.Extension.ext
    · exact mul_one a
    · rfl
  apply hinj
  rw [hτ, map_smul, kpFinitePlaceTwistedAdelicEmbedding, MonoidHom.comp_apply,
    MulEquiv.coe_toMonoidHom, he, WeilHilbertSymbol.kpFinitePlaceAdelicEmbedding_inl]
  exact hX.1 (hT x) _

end Local

/-- It suffices to compare on a subset of tests that realizes all coefficient families. -/
theorem KPFixedNormHeckeComparison.of_restriction {K : Type} [Field K] [NumberField K]
    [CompactSpace (AdeleQuotient K)] {C : PositiveRankCuspidalClass K}
    {V : Finset (Global.FinitePlace K)} {ι F : Type} {c : F → Option ι → ℂ} {P : F → Prop}
    (hc : KPFixedNormHeckeComparison C V ι {f // P f} (fun f => c f.val))
    (hp : ∀ f, ∃ f', P f' ∧ ∀ i, c f' i = c f i) :
    KPFixedNormHeckeComparison C V ι F c := by
  obtain ⟨ms, bs, m, hm, H, ng, ip, cp, σ, A, hσ, hA, d, h⟩ := hc
  refine ⟨ms, bs, m, hm, H, ng, ip, cp, σ, A, hσ, hA, d, ?_⟩
  intro t f g
  obtain ⟨f', hf', he⟩ := hp f
  simpa only [he] using h t ⟨f', hf'⟩ g

set_option maxHeartbeats 2600000 in
/-- Fixed-norm comparison on anti-genuine tests for arbitrary specified local
components in the genuine discrete fibre. -/
def KPCuspidalFixedNormTraceStatement : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [CompactSpace (AdeleQuotient K)] (n : ℕ) [NeZero n]
    (hζ : (primitiveRoots n K).Nonempty) (r' : ℕ), 0 < r' →
  ∀ (c : ℤ), KPMezoAssumptionOne n (r' + 1) c →
  ∀ (hc : ∀ v : KTheory.NumberFieldPlace K,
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
  ∀ S : CuspidalOperatorRealization K r', CuspidalPairPoles.IsTrivialOnSplitCentre S →
    IsCuspidalRealizationSphericalAtInfinity S →
    (∀ v, IsKPMeticLocalComponent n S v (e v)) →
  ∃ V₀ : Finset (HeightOneSpectrum (𝓞 K)),
  ∀ (V : Finset (HeightOneSpectrum (𝓞 K))), V₀ ⊆ V →
  let G := fun v : V => (kpFinitePlaceTwistedCocycle hζ v.1 c hc ρ).Extension
  ∀ (W : V → Type) [∀ v, AddCommGroup (W v)] [∀ v, Module ℂ (W v)]
    (τ : ∀ v : V, Representation ℂ
      (GeneralLinear (r' + 1) (HeightOneSpectrum.adicAbv K v.1).Completion) (W v))
    (D : ∀ v : V, LocalSplitData (projection (kpFinitePlaceTwistedCocycle hζ v.1 c hc ρ)))
    (Wt : V → Type) [∀ v, AddCommGroup (Wt v)] [∀ v, Module ℂ (Wt v)]
    (τt : ∀ v, Representation ℂ (G v) (Wt v)),
    (∀ v : V, IsCuspidalRealizationLocalComponent S v.1
        (MonoidHom.comp (τ v) (Matrix.GeneralLinearGroup.map (e v.1).toRingHom)) ∧
      @IsHomeomorph _ _ _ (D v).topology
        ((WeilHilbertSymbol.kpFinitePlaceCoverEquiv hζ v.1 c hc ρ hJ s hs).trans
          (kpFinitePlaceTwistedCoverEquiv hζ v.1 c hc ρ).symm) ∧
      IsKPCharacterLift (kpFinitePlace_natCast_ne_zero v.1)
        (WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ v.1 0 hc ρ)
        (WeilHilbertSymbol.kpFinitePlaceHilbertPairing hζ v.1) c (D v)
        (kpFinitePlaceCoefficientCharacter hζ v.1 ε hε) (τt v) (τ v)) →
  letI : ∀ v, TopologicalSpace (G v) := fun v => (D v).topology
  haveI : ∀ v, IsTopologicalGroup (G v) := fun v => (D v).isTopologicalGroup
  haveI : ∀ v, T2Space (G v) := fun v => (D v).t2Space
  haveI : ∀ v, LocallyCompactSpace (G v) := fun v => (D v).locallyCompactSpace
  haveI : ∀ v, TotallyDisconnectedSpace (G v) := fun v => by
    let F := (HeightOneSpectrum.adicAbv K v.1).Completion
    have := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F (r' + 1)
    exact (D v).totallyDisconnectedSpace
  letI : ∀ v, MeasurableSpace (G v) := fun _ => borel _
  haveI : ∀ v, BorelSpace (G v) := fun _ => ⟨rfl⟩
  ∀ (μ : ∀ v, Measure (G v)) [∀ v, IsHaarMeasure (μ v)] (ht : ∀ v, IsAdmissible (τt v)),
  ∀ (B : Set (Submodule ℂ (Lp ℂ 2 ν))),
    (∀ X ∈ B, Langlands.Analysis.IsIrreducibleSubrepresentation (kpL2RightAction ν hν) X) →
    B.Pairwise (fun X Y => X ⟂ Y) →
    (sSup B).topologicalClosure = Langlands.Analysis.discretePart (kpL2RightAction ν hν) →
  let ι := {X // X ∈ B ∧ IsKPDiscreteAutomorphicRepresentation ν hν ε X ∧
    ∀ v ∉ V, IsKPFinitePlaceGlobalLift hζ v c hc ρ hJ s hs ε hε e ν hν S X}
  ∀ (U : ι → V → Type) [∀ i v, AddCommGroup (U i v)] [∀ i v, Module ℂ (U i v)]
    (π : ∀ i v, Representation ℂ (G v) (U i v)) (hπ : ∀ i v, IsAdmissible (π i v)),
    (∀ i (v : V), IsKPL2RightTranslationIsotypic ν hν (π i v)
      (kpFinitePlaceTwistedAdelicEmbedding hζ v.1 c hc ρ hJ s hs) i.val ∧
        (π i v).IsIrreducible) →
    KPFixedNormHeckeComparison (PositiveRankCuspidalClass.ofFixedRank S.isoClass) V ι
      {f : ∀ v, SchwartzBruhat (G v) // ∀ v : V,
        IsAntiGenuine (inl (kpFinitePlaceTwistedCocycle hζ v.1 c hc ρ))
          (kpFinitePlaceCoefficientCharacter hζ v.1 ε hε).val (f v)}
      (fun f k => Option.elim k (-(∏ v, Character.distribution (μ v) (τt v) (ht v) (f.val v)))
        (fun i => ∏ v, Character.distribution (μ v) (π i v) (hπ i v) (f.val v)))

set_option maxHeartbeats 1500000 in
/-- For genuine local characters, comparison at fixed norm on anti-genuine
products gives unrestricted spectral comparison. -/
theorem KPFixedNormHeckeComparison.toComparison_of_antiGenuine
    {K : Type} [Field K] [NumberField K] [CompactSpace (AdeleQuotient K)]
    {C : PositiveRankCuspidalClass K} {V : Finset (Global.FinitePlace K)}
    {P : Type} [Fintype P] {G A : P → Type} [∀ v, Group (G v)] [∀ v, Group (A v)]
    [∀ v, Finite (A v)] [∀ v, TopologicalSpace (G v)] [∀ v, IsTopologicalGroup (G v)]
    [∀ v, T2Space (G v)] [∀ v, LocallyCompactSpace (G v)] [∀ v, TotallyDisconnectedSpace (G v)]
    [∀ v, MeasurableSpace (G v)] [∀ v, BorelSpace (G v)]
    (μ : ∀ v, Measure (G v)) [∀ v, IsHaarMeasure (μ v)]
    (j : ∀ v, A v →* G v) (ε : ∀ v, A v →* ℂˣ)
    {ι : Type} {W : P → Type} [∀ v, AddCommGroup (W v)] [∀ v, Module ℂ (W v)]
    (τ : ∀ v, Representation ℂ (G v) (W v)) (ht : ∀ v, IsAdmissible (τ v))
    {U : ι → P → Type} [∀ i v, AddCommGroup (U i v)] [∀ i v, Module ℂ (U i v)]
    (π : ∀ i v, Representation ℂ (G v) (U i v)) (hπ : ∀ i v, IsAdmissible (π i v))
    (hi : ∀ i v, (π i v).IsIrreducible)
    (hτg : ∀ v a x, τ v (j v a) x = (ε v a : ℂ) • x)
    (hπg : ∀ i v a x, π i v (j v a) x = (ε v a : ℂ) • x)
    (hc : KPFixedNormHeckeComparison C V ι
      {f : ∀ v, SchwartzBruhat (G v) // ∀ v, IsAntiGenuine (j v) (ε v) (f v)}
      (fun f k => Option.elim k (-(∏ v, Character.distribution (μ v) (τ v) (ht v) (f.val v)))
        (fun i => ∏ v, Character.distribution (μ v) (π i v) (hπ i v) (f.val v)))) :
    KPHeckeSpectralComparison K C.rank {v // v ∉ V} ι (∀ v, SchwartzBruhat (G v))
      (fun f k => Option.elim k (-(∏ v, Character.distribution (μ v) (τ v) (ht v) (f v)))
        (fun i => ∏ v, Character.distribution (μ v) (π i v) (hπ i v) (f v))) := by
  classical
  let _ : ∀ v, Fintype (A v) := fun v => Fintype.ofFinite _
  refine KPFixedNormHeckeComparison.toComparison (C := C) (V := V) ?_
    (fun i => exists_integral_product_test μ π hπ i (hi i))
  refine KPFixedNormHeckeComparison.of_restriction (P := fun f =>
    ∀ v, IsAntiGenuine (j v) (ε v) (f v)) hc ?_
  intro f
  refine ⟨fun v => antiGenuineProjection (j v) (ε v) (f v),
    fun v => isAntiGenuine_antiGenuineProjection (j v) (ε v) (f v), ?_⟩
  rintro (_ | i)
  · exact congrArg Neg.neg (Finset.prod_congr rfl fun v _ =>
      distribution_antiGenuineProjection (μ v) (τ v) (ht v) (j v) (ε v) (hτg v) (f v))
  · exact Finset.prod_congr rfl fun v _ =>
      distribution_antiGenuineProjection (μ v) (π i v) (hπ i v) (j v) (ε v) (hπg i v) (f v)

end Langlands.KazhdanPatterson
