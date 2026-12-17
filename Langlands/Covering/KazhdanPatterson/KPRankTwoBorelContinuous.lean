import Langlands.Covering.KazhdanPatterson.KPRankTwoBorelPoleLocal
import Langlands.Covering.KazhdanPatterson.KPRankTwoBorelHeckePair
import Langlands.Covering.KazhdanPatterson.KPRankTwoOrdinarySupport
import Langlands.Automorphic.RankOneHeckeRealization
noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory Set
open scoped CategoryTheory.MonObj NNReal CompactlySupported
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 300000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

namespace Langlands.KazhdanPatterson.RankTwoMoments
open Langlands.GroupScheme Langlands.Global Langlands.Global.AdelicGroupPoints
  Langlands.Global.GeneralLinearStandardFamily Langlands.Global.RestrictionSplitCentre
  Langlands.GeneralLinear.BlockShape Langlands.Correspondence Langlands.Unramified
  Langlands.Conductor.UnramifiedPrincipalSeries CompletionPadic

variable (F : Type) [Field F] [NumberField F]
open Langlands.Automorphic.GroupSchemeFunctions Langlands.Global.ArthurParabolicSpaces
  Langlands.Global.ArthurTruncation Langlands.Aubert.General.RepresentedParabolic

local notation "G" => GroupScheme.GeneralLinear.groupScheme (Fin 2) (CommRingCat.of F)
local notation "H" => AdelicGroupPoints F G
local notation "𝓕" => family F 2
private local instance : IsAffine (G).X.left :=
  GroupScheme.GeneralLinear.isAffine_groupScheme (Fin 2) _
private local instance : Smooth (G).X.hom := GroupScheme.GeneralLinear.smoothStatement (Fin 2) _
attribute [local instance] StandardParabolicFamily.isClosedImmersion_p
open Filter Langlands.GroupScheme.RealTorusSpace
open scoped Classical Real _root_.Topology
attribute [local irreducible] inducedHilbertSpace relativeSymmetricFamilySpace
local notation "hG" => (StandardParabolicFamily.connectedReductive 𝓕)
local notation "hi" => (StandardParabolicFamily.maximalSplit 𝓕)
local notation "D" => (StandardParabolicFamily.coroots 𝓕)
local notation "AI" => ArthurTruncation.StandardIndex hG hi (StandardParabolicFamily.ν 𝓕)
local notation "J" => borelTruncationIndex F
local notation "P[" S "]" => Standard.parabolicScheme (StandardParabolicFamily.i 𝓕) (StandardParabolicFamily.ν 𝓕) (ArthurTruncation.StandardIndex.roots S)
local notation "M[" S "]" => Standard.leviScheme (StandardParabolicFamily.i 𝓕) (StandardParabolicFamily.ν 𝓕) (ArthurTruncation.StandardIndex.roots S)
local notation "p[" S "]" => Standard.parabolicHom (StandardParabolicFamily.i 𝓕) (StandardParabolicFamily.ν 𝓕) (ArthurTruncation.StandardIndex.roots S)
local notation "l[" S "]" => Standard.leviToParabolic (StandardParabolicFamily.i 𝓕) (StandardParabolicFamily.ν 𝓕) (ArthurTruncation.StandardIndex.roots S)
local notation "u[" S "]" => Standard.unipotentToParabolic (StandardParabolicFamily.i 𝓕) (StandardParabolicFamily.ν 𝓕) (ArthurTruncation.StandardIndex.roots S)
local notation "Λ" => ComplexCharacterParameter F P[J]
local notation "std" => MatrixRepresentation.standard (Fin 2) (CommRingCat.of F)
local notation "α₀" => Subtype.val (borelRoot F)
local notation "ι₀" => StandardParabolicFamily.i 𝓕
local notation "ν₀" => StandardParabolicFamily.ν 𝓕
local notation "X₁" => (Fin 1 → ℝ)
open Langlands.Automorphic

/-- Two character factors give an auxiliary isobaric datum even if the characters agree. -/
theorem IsHeckePair.blocks {F : Type} [Field F] [NumberField F] [CompactSpace (AdeleQuotient F)]
    {V : Finset (FinitePlace F)} (S : CuspidalOperatorRealization F 1)
    {z : {v // v ∉ V} → Pair} (h : IsHeckePair V z) : OtherBlocks (V := V) S z := by
  obtain ⟨χ,hχ⟩ := h
  refine ⟨2, fun i => PositiveRankCuspidalClass.ofFixedRank (RankOneHecke.cuspidal (χ i)).isoClass,
    ?_, fun i => (RankOneHecke.presentation.{0,0} (χ i)).spectralSystem,
    fun i => ⟨_,RankOneHecke.presentation.{0,0} (χ i),rfl,rfl⟩, ?_⟩
  · intro he
    have := congrArg Multiset.card he
    simp [IsobaricData.ofCuspidal] at this
  filter_upwards with v hv hs
  rw [Eigenvalues.eulerPolynomial_ofTuple]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [RankOneHecke.presentation_eulerPolynomial, hχ]

theorem LeftFixedAtInfinity.leftFinite {K : Subgroup H} {u : C_c(H, ℂ)}
    (h : LeftFixedAtInfinity K u) (hu : IsAdelicTestFunction F G u) :
    IsLeftFiniteTestFunction F G (K.comap (ofInfinite F G).toMonoidHom) u := by
  refine ⟨u.continuous, hu.2.1, FiniteDimensional.span_of_finite ℂ ?_, hu.2.2⟩
  refine (Set.finite_singleton (⇑u)).subset ?_
  rintro _ ⟨k,rfl⟩
  exact Set.mem_singleton_iff.mpr (funext (h k.val k.property))

/-- Common cutoffs and a common list of character pairs for the ordinary continuous
spectrum. The fixed terms have absolutely summable coefficients. -/
def BorelContinuous : Prop :=
  ∃ (K : Subgroup H) (hK₀ : IsIwasawaCompact (Standard.parabolicHom ι₀ ν₀ ∅) K)
    (hρ : Function.Bijective (restrictToTorus F ι₀ ν₀ ∅)),
    IsMaximalCompactSubgroup F G K ∧
    let C := canonicalHeightCutoff hG hi hK₀ hρ α₀ (corootVector D α₀)
    (∀ R, MeasurableSet (C R)) ∧ (∀ R, IsCompact (C R)) ∧
    Tendsto (fun R => canonicalMeasure F G (C R)ᶜ) atTop (𝓝 0) ∧
    ∀ V : Finset (FinitePlace F),
    let W := {v // v ∉ V}
    ∃ (I : Type) (z : I → W → Pair),
      (∀ j w, Hermitian (z j w) ∧ ‖trace (z j w)‖ ≤ 2) ∧ (∀ j, IsHeckePair V (z j)) ∧
      ∀ u : C_c(H, ℂ), IsAdelicTestFunction F G u → LeftFixedAtInfinity K u → LeftFixedOutside V u →
      ∃ U : List (W × ℕ × ℤ) → C_c(H, ℂ), (∀ l, IsAdelicTestFunction F G (U l)) ∧
        (∀ l, RealizesSectionWord V l u (U l)) ∧
      ∀ v : C_c(H, ℂ), IsAdelicTestFunction F G v → LeftFixedAtInfinity K v →
      ∃ c : I → ℂ, Summable c ∧ LineAsymptotic atTop id (fun R l =>
        continuousDiagonal (discreteSpectrum F G hG) (canonicalRow hG (U l)) (canonicalRow hG v) (C R) -
        ∑' j, word l (z j) * c j)

/-- Extraction of the fixed terms from the two crossed Weyl coefficients. -/
theorem borelContinuous : BorelContinuous F := by
  obtain ⟨d,hs,hc,K,hK,hK₀,hρ,proj,er,L,Z,hk,hp,_,hL,_,hm,htop,htend,
    κ,_,s,b,φ,E,hφ,he,_,h⟩ := borelAsymptotic F
  refine ⟨K,hK₀,hρ,hk,hm,htop,htend,fun V => ?_⟩
  obtain ⟨z,hz,ht,hz'⟩ := h V
  refine ⟨s,fun j => z j 0, fun j w => (hz j w).bounds 0, fun j => ?_, ?_⟩
  · have hne : φ j ≠ 0 := by
      intro heq
      apply b.orthonormal.ne_zero j
      apply Subtype.ext
      apply Lp.ext
      refine (hφ j).2.trans ?_
      rw [heq]
      exact (Lp.coeFn_zero ℂ 2 _).symm
    apply heckePair_at_empty V (familyIndex (𝓕) J) (borelTruncationIndex_roots F) (hK J)
      hne (he j) (hφ j).1.2.1 (hφ j).1.1.1
    have hz0 := ht j 0
    rw [show (fun _ : Fin 1 => (0 : ℝ)) = 0 from rfl, map_zero] at hz0
    simpa using hz0
  intro u hu hui huo
  obtain ⟨U,hU,hr,_,hB⟩ := hz' u (hui.leftFinite F hu) hu huo
  refine ⟨U,hU,hr,fun v hv hvi => ?_⟩
  obtain ⟨B,B',A,A',_,_,σ,σ',hσ,hσ',hline⟩ := hB v (hvi.leftFinite F hv) hv
  let W₀ := fun j => weylGram hG hi D J hK std hs hc proj (fun S => (L S).measure) (fun S => (L S).n)
    (fun S => (L S).e) (fun S => (L S).β) Z.c (A j) (A' j) (corootPath (L J).e er)
  have h₀ := borelPoleLocal hK hs hc proj er L Z hk (hp J) hL b hφ he hu hui hv hvi A A' false
    (fun j => σ j false) (fun j => σ' j true) (fun j => hσ j false) (fun j => hσ' j true)
  have h₁ := borelPoleLocal hK hs hc proj er L Z hk (hp J) hL b hφ he hu hui hv hvi A A' true
    (fun j => σ j true) (fun j => σ' j false) (fun j => hσ j true) (fun j => hσ' j false)
  let m := (Z.haarFactor : ℂ) * (4 * π : ℂ) * (κ : ℂ)^2
  let f := fun j t => W₀ j (σ j false) (σ' j true) t t
  let c := fun j => (π : ℂ) * f j 0 / m
  have ha (l) : weylAtom z f m l = ∑' j, word l (z j 0) * c j := by
    rw [weylAtom, ← tsum_mul_left, ← tsum_div_const]
    refine tsum_congr fun j => ?_
    unfold c
    ring
  refine ⟨c, (h₀.1.mul_left _).div_const _, ?_⟩
  simp_rw [← ha]
  exact hline h₀ h₁

end Langlands.KazhdanPatterson.RankTwoMoments
