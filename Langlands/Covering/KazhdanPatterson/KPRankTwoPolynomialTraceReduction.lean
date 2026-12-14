import Langlands.Covering.KazhdanPatterson.KPRankTwoOrdinaryParameters
import Langlands.Covering.KazhdanPatterson.KPRankTwoSelbergComparison
import Langlands.Covering.KazhdanPatterson.KPRankTwoHeckeDistance
import Langlands.Covering.KazhdanPatterson.KPRankTwoLiftTransport
import Langlands.Covering.KazhdanPatterson.KPRankTwoLinearIrreducibility
import Langlands.Covering.KazhdanPatterson.KPDiscreteFiniteComponentProof
import Langlands.Automorphic.Unramified.CuspidalSpectralAttachmentExistenceProof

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

open _root_.Polynomial in
private theorem pair_euler_eq {z y : Fin 2 → ℂˣ}
    (hs : (z 0 : ℂ) + z 1 = (y 0 : ℂ) + y 1) (hp : (z 0 : ℂ) * z 1 = (y 0 : ℂ) * y 1) :
    (Eigenvalues.ofTuple z).eulerPolynomial = (Eigenvalues.ofTuple y).eulerPolynomial := by
  have he (a : Fin 2 → ℂˣ) : (Eigenvalues.ofTuple a).eulerPolynomial =
      1 - C ((a 0 : ℂ) + a 1) * X + C ((a 0 : ℂ) * a 1) * X ^ 2 := by
    rw [Eigenvalues.eulerPolynomial_ofTuple, Fin.prod_univ_two, map_add, map_mul]
    ring
  rw [he z, he y, hs, hp]

set_option maxHeartbeats 1800000 in
/-- Evaluate polynomial tests in both marked elements and their adjoints.
Zero distance gives the required Euler polynomial. -/
theorem KPRankTwoSelbergComparison.polynomial {K : Type} [Field K] [NumberField K]
    [CompactSpace (AdeleQuotient K)] {S : CuspidalOperatorRealization K 1}
    {t : SpectralSystem (Global.FinitePlace K) 2} {V : Finset (Global.FinitePlace K)}
    {I F G : Type} {source : I → Global.FinitePlace K → (Fin 2 → ℂˣ) → Prop}
    {P : F → G → Prop} {p : I → G → ℂ} {q : F → ℂ}
    (h : KPRankTwoSelbergComparison S t V source P p q)
    (ht : CuspidalOperatorRealization.IsoClass.HasSpectralSystem.{0, 0} S.isoClass t)
    (hV : t.exceptional ⊆ V) (pair : I → Global.FinitePlace K → Prop)
    (hp : ∀ i v (hv : v ∉ V) z, source i v z →
      (Eigenvalues.ofTuple z).eulerPolynomial = t.eulerPolynomial v (fun h => hv (hV h)) → pair i v) :
    KPRankTwoPolynomialTrace (PositiveRankCuspidalClass.ofFixedRank S.isoClass) V pair P p q := by
  obtain ⟨J, w₀, H, ringH, algH, starH, U, D, χ, τ, M, z, y, hM, hbound, hχ, hτ,
    hz, hy, hyt, hi, hj, b, a, hb, htrace⟩ := h
  let := ringH
  let := algH
  let := starH
  let W := {v // v ∉ V}
  let x := fun k (w : W) => kpHeckeDistance (M w) (τ w (U w)) (τ w (D w)) (χ k w (U w)) (χ k w (D w))
  have he (k) (w : W) (hx : x k w = 0) :
      (Eigenvalues.ofTuple (z k w)).eulerPolynomial = (Eigenvalues.ofTuple (y w)).eulerPolynomial := by
    obtain ⟨hs, hd⟩ := (kpHeckeDistance_zero (hM w) _ _ _ _).mp hx
    exact pair_euler_eq ((hz k w).1.symm.trans (hs.trans (hy w).1))
      ((hz k w).2.symm.trans (hd.trans (hy w).2))
  refine ⟨J, w₀, x, fun _ => 0, fun _ => ⟨le_rfl, zero_le_one⟩,
    fun k w => kpHeckeDistance_mem (hM w) (hbound k w), ?_, ?_, b, a, hb, ?_⟩
  · intro i w hw
    exact hp i w.val w.property _ (hi i w) ((he _ w hw).trans (hyt w _))
  · intro j
    obtain ⟨B, u, hB, hu, heq⟩ := hj j
    refine ⟨B, t, u, hB, ht, hu, ?_⟩
    filter_upwards [heq] with v hv
    intro h₁ h₂ h₃ hx
    exact (hyt ⟨v, h₁⟩ h₂).symm.trans ((he (.inr j) ⟨v, h₁⟩ hx).symm.trans (hv h₁ h₃))
  · intro f ft hf
    obtain ⟨c, hc⟩ := htrace f ft hf
    refine ⟨c, ?_⟩
    intro T R
    let g := fun w => kpHeckeDistanceTest (M w) (τ w (U w)) (τ w (D w)) (U w) (D w) (R w)
    have h₁ (k) (w : W) : χ k w (g w) = Complex.ofReal ((R w).eval (x k w)) :=
      kpHeckeDistanceTest_eval _ _ _ _ _ _ _ (hχ k w).1 (hχ k w).2
    have h₂ (w : W) : τ w (g w) = Complex.ofReal ((R w).eval 0) := by
      unfold g
      rw [kpHeckeDistanceTest_eval _ _ _ _ _ _ _ (hτ w).1 (hτ w).2,
        (kpHeckeDistance_zero (hM w) _ _ _ _).mpr ⟨rfl, rfl⟩]
    obtain ⟨hs, -, L, ρ, d, hρ, hline, hr, hd, hsum, hdiff⟩ := hc T g
    have hh := kpHeckeDistance_bound (hM w₀) (U w₀) (D w₀) (fun k => χ k w₀) (τ w₀) ρ
      (fun k => hχ k w₀) (hτ w₀) hρ hline hr _ _ d hs hd hsum hdiff
    simpa only [h₁, h₂, ← Complex.ofReal_prod, ← Complex.real_smul] using hh

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
private theorem principalPair_of_embedding {K : Type} [Field K] [NumberField K] [CompactSpace (AdeleQuotient K)]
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
    (e : ∀ w : HeightOneSpectrum (𝓞 K),
      FiniteCompletion K w ≃+* (HeightOneSpectrum.adicAbv K w).Completion)
    {σ : RationalGL K 2 →*
      (WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ 0 hc ρ hJ s hs).cocycle.Extension}
    (ν : Measure (KPAutomorphicQuotient
      (WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ 0 hc ρ hJ s hs) σ))
    (hν : IsKPQuotientRightInvariant _ _ ν) (S : CuspidalOperatorRealization K 1)
    (Y : Submodule ℂ (Lp ℂ 2 ν))
    (hcoeff : ∀ v : KTheory.NumberFieldPlace K, ∀ (α : TypeARoot 3)
      (a b : (placeCompletion K v)ˣ),
      ρ v (typeASteinbergDefect α a b) =
        (WeilHilbertSymbol.kpNumberFieldPlacePairing hζ v a b)⁻¹)
    (z : Fin 2 → ℂˣ) (hz : KPOutsidePrincipalEmbedding hζ v hc ρ hJ s hs ε hε ν hν Y z)
    (ho : ∀ χ, KPHasUnramifiedPair (F := (HeightOneSpectrum.adicAbv K v).Completion) χ z →
      IsRankTwoNonexceptional χ ∧ IsCuspidalRealizationLocalComponent S v
        (MonoidHom.comp (rankTwoLinearPrincipal χ) (Matrix.GeneralLinearGroup.map (e v).toRingHom))) :
    KPOutsidePrincipalPair hζ v hc ρ hJ s hs ε hε e ν hν S Y := by
  obtain ⟨D, hG, P, htop, hu, L, hi, hiso, f, hf⟩ := hz
  let := D.topology
  let F := (HeightOneSpectrum.adicAbv K v).Completion
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  let H := WeilHilbertSymbol.kpFinitePlaceHilbertPairing hζ v
  have hn : (n : F) ≠ 0 := kpFinitePlace_natCast_ne_zero v
  have hA := kpFinitePlace_rootsOfUnity_pow (n := n) v
  obtain ⟨hg, hS⟩ := ho (P.rankTwoParameter H hG hA) hu
  have : L.obj.representation.IsIrreducible := hi
  have hirr : (P.principalSeries hn).obj.representation.IsIrreducible :=
    P.rankTwo_irreducible hn (primitiveRoots_finitePlaceCompletion_nonempty hζ v) hA H (Or.inr rfl)
      (hc (.inl v)) (kpFinitePlaceKernelCharacter hζ v ρ)
      (WeilHilbertSymbol.kpFinitePlaceKernelCharacter_defect hζ v ρ hcoeff)
      (rankTwo_zero_twist H (WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ v 0 hc ρ)) hG hg
  refine ⟨D, hG, P, htop, hirr,
    rankTwoLinearPrincipal_irreducible _ (P.rankTwoParameter_open H hG hn hA) hg,
    hiso.of_precomp_equiv ((SmoothRep.hom f).ofBijective ?_).symm, hS⟩
  apply (Representation.IsIrreducible.bijective_or_eq_zero (SmoothRep.hom f)).resolve_right
  intro he
  have : Nontrivial L.obj := CuspidalSupport.nontrivial_of_isIrreducible L.obj.representation
  obtain ⟨v, hv⟩ := exists_ne (0 : L.obj)
  exact hv (hf (by rw [he]; rfl))

/-- Two sufficient inputs for the polynomial trace comparison. -/
def KPRankTwoPolynomialTraceReductionStatement : Prop :=
  KPRankTwoOrdinaryParametersStatement → KPRankTwoSelbergComparisonStatement →
    KPRankTwoPolynomialTraceStatement

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
/-- Recover the direct polynomial trace comparison from the unscaled Selberg identity
and the ordinary local identification at almost all finite places. -/
theorem kpRankTwoPolynomialTrace_of_selberg : KPRankTwoPolynomialTraceReductionStatement := by
  intro ho h
  classical
  intro K _ _ _ n _ hn hζ hc ρ J hJ s hs hcoeff hTor _ _ hopen hloc ε hε e he he' ν hν
    hν₀ hfin S htriv hsph hmetic
  obtain ⟨t, ht⟩ := Langlands.Automorphic.Unramified.cuspidalSpectralAttachmentExistence.{0,0} K 1 S
  obtain ⟨V₀, hV₀⟩ := h K n hn hζ hc ρ J hJ s hs hcoeff hTor hopen hloc ε hε e he he' ν hν
    hν₀ hfin S htriv hsph hmetic t ht
  have bad := Filter.eventually_cofinite.mp (ho K S t ht e he he')
  refine ⟨V₀ ∪ (t.exceptional ∪ bad.toFinset), ?_⟩
  intro V hV G W _ _ τ D hτ hlocal L μ hμ
  let : ∀ v, TopologicalSpace (G v) := fun v => (D v).topology
  have : ∀ v, IsTopologicalGroup (G v) := fun v => (D v).isTopologicalGroup
  have : ∀ v, T2Space (G v) := fun v => (D v).t2Space
  have : ∀ v, LocallyCompactSpace (G v) := fun v => (D v).locallyCompactSpace
  have : ∀ v, TotallyDisconnectedSpace (G v) := fun v => by
    let F := (HeightOneSpectrum.adicAbv K v.1).Completion
    have := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F 2
    exact (D v).totallyDisconnectedSpace
  let : ∀ v, MeasurableSpace (G v) := fun _ => borel _
  have : ∀ v, BorelSpace (G v) := fun _ => ⟨rfl⟩
  obtain ⟨m, hm, I, X, hX, htrace⟩ := hV₀ V (fun _ hv => hV (Finset.mem_union_left _ hv))
    W τ D hτ hlocal μ
  choose U aU mU π hπ hp using fun (i : I) (v : V) =>
    kpDiscreteFiniteComponent K n hζ 1 0 hc ρ J hJ s hs hcoeff hTor hopen hloc ν hν hfin
      v.val (D v) (hlocal v).2.2 (X i) (hX i).2
  let := aU
  let := mU
  have htV : t.exceptional ⊆ V := fun _ hv =>
    hV (Finset.mem_union_right _ (Finset.mem_union_left _ hv))
  refine ⟨m, hm, I, X, U, aU, mU, π, hπ, fun i => ⟨hX i, hp i⟩,
    (htrace U aU mU π hπ hp).polynomial ht htV _ ?_⟩
  intro i v hv z hz heq
  have hgood : v ∉ bad.toFinset := fun hv' =>
    hv (hV (Finset.mem_union_right _ (Finset.mem_union_right _ hv')))
  rw [Set.Finite.mem_toFinset] at hgood
  exact principalPair_of_embedding hζ v hc ρ hJ s hs ε hε e ν hν S (X i) hcoeff z hz
    (fun χ hu => (not_not.mp hgood) _ z χ hu heq)

end Langlands.KazhdanPatterson
