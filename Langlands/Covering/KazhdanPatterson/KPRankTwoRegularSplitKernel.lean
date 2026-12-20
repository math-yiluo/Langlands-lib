import Langlands.Covering.KazhdanPatterson.KPRankTwoSplitPairClasses
import Langlands.Covering.KazhdanPatterson.KPRankTwoRationalClassKernel
import Langlands.Covering.KazhdanPatterson.KPRankTwoSplitAffineOrbit
noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory Set Filter
open scoped CategoryTheory.MonObj NNReal Classical
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 350000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

namespace Langlands.KazhdanPatterson.RankTwoMoments
open Langlands.GroupScheme Langlands.Global Langlands.Global.AdelicGroupPoints
  Langlands.Global.GeneralLinearStandardFamily Langlands.Global.GeneralLinearGroupPoints
  Langlands.Global.ArthurParabolicSpaces Langlands.Global.ArthurTruncation
  Langlands.Global.AdelicSiegelFactors Langlands.GroupScheme.RealTorusSpace
  Langlands.Global.RestrictionSplitCentre Langlands.TraceFormula Langlands.QuotientIntegration
  JacquetLanglands
open scoped CompactlySupported
attribute [local instance high] BaseChange.leftQuotientMeasurableSpace
attribute [local instance] BaseChange.leftQuotient_borelSpace
variable (F : Type) [Field F] [NumberField F]
local notation "𝕜" => CommRingCat.of F
local notation "G" => GroupScheme.GeneralLinear.groupScheme (Fin 2) 𝕜
local notation "H" => AdelicGroupPoints F G
local notation "𝓕" => family F 2
private local instance : IsAffine (G).X.left := GroupScheme.GeneralLinear.isAffine_groupScheme (Fin 2) _
private local instance : Smooth (G).X.hom := GroupScheme.GeneralLinear.smoothStatement (Fin 2) _
local notation "N" => AdelicGL.determinantNormOne F 2
local notation "Δ" => adelicDeterminantNormOneRational F 2
local notation "Z" => ordinaryDiagonal F
local notation "Λ" => Subgroup.subgroupOf Δ Z
local notation "π₀" => leftQuotientMap Z
private local instance : T2Space (N) :=
  (normOneAdelicHomeomorph F 2).symm.toHomeomorph.isEmbedding.t2Space
private local instance : DiscreteTopology (Δ) := kpTraceNormOneRational_discrete F 2
local notation "σ" => kpTraceNormOneEmbedding F 2
local notation "δ" => GroupScheme.GeneralLinear.diagonalMatrixUnits (n := Fin 2) F
local notation "D" => ConjClasses (RationalGL F 2)
local notation "P" => RegularSplitPair F
local notation "Σ₀" => rationalClassKernel Δ σ

theorem finite_ordinaryClassSupport (u : C_c(↥N, ℂ)) :
    (rationalClassSupport (σ) u).Finite :=
  finite_rationalClassSupport (σ) (N).subtype continuous_subtype_val (fun _ => rfl) u

/-- The finite set of rational classes with a nonzero term for some conjugator. -/
def ordinaryClasses (u : C_c(↥N, ℂ)) : Finset D := (finite_ordinaryClassSupport F u).toFinset

local notation "S" => ordinaryClasses F

theorem splitOrbitTest_eq_zero (u : C_c(↥N, ℂ)) {s : P}
    (hs : s ∉ splitPairsOver (S u)) : splitOrbitTest F s.val u = 0 := by
  funext q
  obtain ⟨g,rfl⟩ := Quotient.exists_rep q
  change u (g⁻¹ * σ (δ s.val) * g) = 0
  by_contra hg
  exact hs ((mem_splitPairsOver _ _).mpr ((finite_ordinaryClassSupport F u).mem_toFinset.mpr
    ⟨δ s.val,rfl,g,hg⟩))

theorem splitClassKernel_eq_series (s : P) (u : C_c(↥N, ℂ)) :
    Σ₀ u (splitPairClass s) = rationalOrbitSeries Δ Z (splitOrbitTest F s.val u) :=
  rationalClassKernel_eq_series kpTraceNormOneEmbedding_injective kpTraceNormOneEmbedding_range
    (Z) (δ s.val) (mem_ordinaryDiagonal_iff F s.val s.property) u (splitOrbitTest_mk F s.val u)

/-- Ordinary diagonal orbital integral for an ordered pair of distinct eigenvalues. -/
def splitOrbitIntegral (νZ : Measure (LeftQuotient Z)) (u : C_c(↥N, ℂ)) (s : P) : ℂ :=
  ∫ q, splitOrbitTest F s.val u q ∂νZ

/-- Truncated sum over the classes other than the regular split classes. -/
def outsideSplitIntegral (νΔ : Measure (LeftQuotient Δ)) (u : C_c(↥N, ℂ))
    (A : Set (LeftQuotient Δ)) : ℂ :=
  ∑ c ∈ S u with c ∉ Set.range splitPairClass, ∫ p in A, Σ₀ u c p ∂νΔ

attribute [local irreducible] family
variable {K : Subgroup (AdelicGroupPoints F (GroupScheme.GeneralLinear.groupScheme (Fin 2) (CommRingCat.of F)))}
  (hK : IsIwasawaCompact (Standard.parabolicHom (family F 2).i (family F 2).ν ∅) K)
  (hρ : Function.Bijective (restrictToTorus F (family F 2).i (family F 2).ν ∅))
local notation "C" => splitQuotientCutoff F hK hρ

/-- Orbital integral with the translated sum of opposite heights. -/
def weightedSplitOrbitIntegral (b : H) (νZ : Measure (LeftQuotient Z)) (u : C_c(↥N, ℂ)) (s : P) : ℂ :=
  ∫ q, (splitOrbitWeight F hK hρ b q : ℂ) * splitOrbitTest F s.val u q ∂νZ

local notation "I₀" => splitOrbitIntegral F
local notation "I₁" => weightedSplitOrbitIntegral F hK hρ

theorem splitOrbitIntegral_support (b : H) (νZ : Measure (LeftQuotient Z)) (u : C_c(↥N, ℂ))
    (s : P) (hs : s ∉ splitPairsOver (S u)) : I₀ νZ u s = 0 ∧ I₁ b νZ u s = 0 := by
  simp [splitOrbitIntegral, weightedSplitOrbitIntegral, splitOrbitTest_eq_zero F u hs]

variable [MeasurableSpace (AdelicGL.determinantNormOne F 2)]
  [BorelSpace (AdelicGL.determinantNormOne F 2)]
  [LocallyCompactSpace (AdelicGL.determinantNormOne F 2)]
  [SecondCountableTopology (AdelicGL.determinantNormOne F 2)]

/-- The complete regular split contribution to the truncated diagonal kernel. -/
theorem integral_kernel_regularSplit
    {μN : Measure (N)} [μN.IsHaarMeasure] [μN.IsMulRightInvariant]
    {μZ : Measure (Z)} [μZ.IsMulRightInvariant] [IsFiniteMeasureOnCompacts μZ]
    {νΔ : Measure (LeftQuotient Δ)} {νZ : Measure (LeftQuotient Z)}
    {νQ : Measure (LeftQuotient Λ)}
    (hνΔ : IsCompatible Δ μN Measure.count νΔ) (hνZ : IsCompatible Z μN μZ νZ)
    (hνQ : IsCompatible Λ μZ Measure.count νQ) (b : H) (u : C_c(↥N, ℂ)) :
    ∀ᶠ R : ℝ in atTop,
      (∫ p in C b R, twistedKernelDiagonal Δ (MonoidHom.id _) (fun _ h => h) u p ∂νΔ) =
        outsideSplitIntegral F νΔ u (C b R) +
          (splitDegreeFactor F νQ : ℂ) * (2 * (R : ℂ) * (∑' s, I₀ νZ u s) - ∑' s, I₁ b νZ u s) / 2 := by
  let J := fun (s : P) (R : ℝ) => ∫ p in C b R, Σ₀ u (splitPairClass s) p ∂νΔ
  have he : ∀ᶠ R : ℝ in atTop, ∀ s ∈ splitPairsOver (S u),
      J s R = (splitDegreeFactor F νQ : ℂ) * (2 * (R : ℂ) * I₀ νZ u s - I₁ b νZ u s) := by
    refine (eventually_all_finset _).mpr fun s _ => ?_
    filter_upwards [integral_splitOrbitSeries F hK hρ hνΔ hνZ hνQ b s.val s.property u] with R hR
    unfold J
    rw [splitClassKernel_eq_series]
    exact hR.2
  filter_upwards [he] with R hR
  have ht := integral_eq_sum_rationalClassKernel kpTraceNormOneEmbedding_injective
    kpTraceNormOneEmbedding_range hνΔ u (finite_ordinaryClassSupport F u)
    (isCompact_splitQuotientCutoff F hK hρ b R)
  refine ht.trans ((sum_splitPairsOver (S u) (fun c => ∫ p in C b R, Σ₀ u c p ∂νΔ)).trans ?_)
  have hv := splitOrbitIntegral_support F hK hρ b νZ u
  rw [tsum_eq_sum (fun s hs => (hv s hs).1), tsum_eq_sum (fun s hs => (hv s hs).2),
    Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
  exact congrArg (fun z : ℂ => outsideSplitIntegral F νΔ u (C b R) + z / 2)
    (Finset.sum_congr rfl hR)

end Langlands.KazhdanPatterson.RankTwoMoments
