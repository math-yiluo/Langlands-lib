import Langlands.Covering.KazhdanPatterson.KPCoverHaarRowsStatement
import Langlands.Covering.KazhdanPatterson.KPCoverWordCellProof
import Langlands.Covering.KazhdanPatterson.KPRankTwoRegularSupportProof

/-! # Transfer of continuous rows across outside Haar choices -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 320000
set_option maxRecDepth 8192

namespace Langlands.KazhdanPatterson
open _root_.MeasureTheory Global KTheory GlobalClassFieldTheory.Reciprocity IsDedekindDomain
open NumberField hiding FinitePlace InfinitePlace
open Langlands.Analysis Langlands.TraceFormula Langlands.HarmonicAnalysis RestrictedTensor
open Langlands.Archimedean Langlands.UnitaryOccurrence KPArchRadial KPTraceCoverData
open Langlands.Covering.CentralCover Langlands.Covering.GenuineAutomorphic
open NormalizedTwoCocycle.Extension (projection inl)
open scoped Classical Manifold ContDiff
attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

open _root_.MeasureTheory.Measure Langlands.QuotientIntegration Langlands.GroupScheme
open Langlands.Global.AdelicGroupPoints Langlands.Global.RestrictionSplitCentre
open Langlands.Global.GeneralLinearGroupPoints JacquetLanglands BaseChange RankTwoMoments
open Langlands.Analysis.OperatorIdeals Filter
open scoped _root_.Topology NNReal
attribute [local instance high] BaseChange.leftQuotientMeasurableSpace
attribute [local instance] BaseChange.leftQuotient_borelSpace
private local instance : MeasurableSpace ℝ≥0ˣ := borel _
private local instance : BorelSpace ℝ≥0ˣ := ⟨rfl⟩
private local instance : SecondCountableTopology ℝ≥0ˣ := Units.isEmbedding_val₀.secondCountableTopology
open private KPTraceCoverData.normalized_action from Langlands.Covering.KazhdanPatterson.KPCoverWordCellProof
open private split_anti from Langlands.Covering.KazhdanPatterson.KPRankTwoRegularSupportProof
open Hecke.HeckeAlgebra.Corner
open scoped ComplexConjugate

/-- The compact mass in a normalized double coset cancels the change of
Haar measure, including when the adjoint flag is set. -/
theorem kpTraceCornerLetter.integral_haar {X E : Type} [Group X] [TopologicalSpace X]
    [IsTopologicalGroup X] [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X] [NormedAddCommGroup E] [NormedSpace ℂ E]
    (μ η : Measure X) [μ.IsHaarMeasure] [η.IsHaarMeasure]
    (U : OpenSubgroup X) (hU : IsCompact (U : Set X)) (g : X) (b : Bool)
    {c : ℂ} (hc : conj c = c) (f : X → E) :
    (∫ x, kpTraceCornerLetter (c • doubleCoset U hU μ g) b x • f x ∂μ) =
      ∫ x, kpTraceCornerLetter (c • doubleCoset U hU η g) b x • f x ∂η := by
  rw [kpTraceCornerLetter.doubleCoset_apply g b hc, kpTraceCornerLetter.doubleCoset_apply g b hc]
  simp only [Hecke.HeckeAlgebra.Corner.doubleCoset_apply]
  let a := haarScalarFactor μ η
  have ha : ((a : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (haarScalarFactor_pos_of_isHaarMeasure μ η).ne'
  have hμ : μ = a • η := isMulLeftInvariant_eq_smul μ η
  rw [hμ, integral_smul_nnreal_measure, NNReal.smul_def, ← Complex.coe_smul, ← integral_smul]
  apply integral_congr_ae
  refine Eventually.of_forall fun x => ?_
  dsimp only
  rw [smul_smul, measureReal_nnreal_smul_apply, Complex.ofReal_mul, mul_inv]
  apply congrArg (fun t : ℂ => t • f x)
  rw [mul_left_comm _ c, mul_assoc ((a : ℝ) : ℂ)⁻¹, mul_inv_cancel_left₀ ha]

/-- Changing the normalization in both the test and its integral leaves
an individual local operator unchanged. -/
theorem kpLocalHeckeOperator.doubleCoset_haar
    {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n] {r : ℕ} {A : Type} [CommGroup A]
    {D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
      (kpNumberFieldTamePlaces (K := K) n) r) A}
    {σ : RationalGL K r →* D.cocycle.Extension}
    [∀ v, TopologicalSpace (D.localCocycle v).Extension]
    {ν : Measure (KPAutomorphicQuotient D σ)} (hν : IsKPQuotientRightInvariant D σ ν)
    {X : Type} [Group X] [TopologicalSpace X] [IsTopologicalGroup X] [T2Space X]
    [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    (μ η : Measure X) [μ.IsHaarMeasure] [η.IsHaarMeasure]
    (j : X →* D.cocycle.Extension) (horb : ∀ x, Continuous fun g => kpL2RightAction ν hν (j g) x)
    (U : OpenSubgroup X) (hU : IsCompact (U : Set X)) (g : X) (b : Bool)
    (c : ℂ) (hc : conj c = c) :
    let B := fun (m : Measure X) [m.IsHaarMeasure] => c • doubleCoset U hU m g
    let T := fun (m : Measure X) [m.IsHaarMeasure] => kpLocalHeckeOperator hν m j horb
      (Hecke.HeckeAlgebra.toTestFunction m (Hecke.HeckeAlgebra.Corner.toHeckeAlgebra m U hU
        (if b then star (B m) else B m)))
    T μ = T η := by
  intro B T
  ext1 x
  exact kpTraceCornerLetter.integral_haar μ η U hU g b hc (fun z => kpL2RightAction ν hν (j z) x)

/-- Haar invariance of an ordered product of normalized double cosets
with arbitrary real coefficients and adjoints. -/
theorem kpDiscreteWordOperator.doubleCoset_haar
    {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n] {r : ℕ} {A : Type} [CommGroup A]
    {D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
      (kpNumberFieldTamePlaces (K := K) n) r) A}
    {σ : RationalGL K r →* D.cocycle.Extension}
    [∀ v, TopologicalSpace (D.localCocycle v).Extension]
    {ν : Measure (KPAutomorphicQuotient D σ)} (hν : IsKPQuotientRightInvariant D σ ν)
    {W : Type} {G : W → Type} [∀ w, Group (G w)] [∀ w, TopologicalSpace (G w)]
    [∀ w, IsTopologicalGroup (G w)] [∀ w, T2Space (G w)] [∀ w, LocallyCompactSpace (G w)]
    [∀ w, MeasurableSpace (G w)] [∀ w, BorelSpace (G w)] [∀ w, SecondCountableTopology (G w)]
    (μ η : ∀ w, Measure (G w)) [∀ w, (μ w).IsHaarMeasure] [∀ w, (η w).IsHaarMeasure]
    (j : ∀ w, G w →* D.cocycle.Extension)
    (hc : ∀ w x, Continuous fun g => kpL2RightAction ν hν (j w g) x)
    (U : ∀ w, OpenSubgroup (G w)) (hU : ∀ w, IsCompact (U w : Set (G w)))
    {m : ℕ} (g : ∀ w, Fin (m+2) → G w) (c : W → Fin (m+2) → ℂ)
    (he : ∀ w i, conj (c w i) = c w i) (l : List (W × Fin (m+2) × Bool)) :
    kpDiscreteWordOperator (m := m) (G := G) hν μ j hc U hU
      (fun w i => c w i • doubleCoset (U w) (hU w) (μ w) (g w i)) l =
    kpDiscreteWordOperator (m := m) (G := G) hν η j hc U hU
      (fun w i => c w i • doubleCoset (U w) (hU w) (η w) (g w i)) l := by
  unfold kpDiscreteWordOperator kpHeckeProduct
  apply congrArg List.prod
  refine List.map_congr_left fun a _ => ?_
  exact kpLocalHeckeOperator.doubleCoset_haar hν (μ a.1) (η a.1) (j a.1) (hc a.1)
    (U a.1) (hU a.1) (g a.1 a.2.1) a.2.2 (c a.1 a.2.1) (he a.1 a.2.1)

attribute [local irreducible] kpDiscreteWordOperator kpLocalHeckeOperator kpDiagonalHalfModulus kpStandardTuple

/-- The spectral data of the uninserted cover convolution work with all
outside normalizations of the genuine standard tests. -/
theorem kpCoverHaarRows : KPCoverHaarRowsStatement := by
  intro K _ _ n _ hζ C Z cov M hr d G₀ N Δ _ _ _ _ _ _ ν hν hfin α _ β δ hβ A _ p D hm ho c
    V hv τ Fv W G S tG tg t₂ ms bs sc hc μw hμw ϖ j U hU T L Tμ
  let := C.topology
  have := C.group
  let := C.datum.adelicTopology
  have := C.datum.adelic_isTopologicalGroup C.levels
  have : ∀ w, LocallyCompactSpace (G w) := fun w => (S w).locallyCompactSpace
  have hword (l : List L) : Tμ l = C.jointTameOperator hν hv l := by
    let η : ∀ w, Measure (G w) := C.jointTameHaar hv
    have : ∀ w, (η w).IsHaarMeasure := C.jointTameHaar_isHaar hv
    let t := fun (w : W) (i : Fin 3) => kpStandardTuple 1 (ϖ w) i
    let z : ∀ w, Fin 3 → G w := fun w i => NormalizedTwoCocycle.Extension.sectionMap (τ w.val)
      (GeneralLinear.Iwasawa.diagonalUnits (t w i ^ n))
    let e := fun w i => (kpDiagonalHalfModulus (Fv w.val) (t w i ^ n) : ℂ) /
      (kpDiagonalHalfModulus (Fv w.val) (t w i) : ℂ)
    have heq := kpDiscreteWordOperator.doubleCoset_haar (G := G) (m := 1) hν μw η j hc U hU z e
      (fun _ _ => by simp [e]) l
    dsimp only [Tμ, jointTameOperator, T, e, t, z, η, U, j, ϖ, ms, tG, G, τ, Fv, S, W] at heq ⊢
    delta kpCoverStandardTest
    with_reducible_and_instances exact heq
  refine ⟨hword, ?_⟩
  intro k hk hK hg J₀ J hJ I _ _ _ F
  have : β.IsHaarMeasure := hβ.1
  have : SecondCountableTopology M := (kpSplitCentreQuotient_countable_lc C.datum C.levels C.proj).1
  obtain ⟨B,hB,hact⟩ := KPTraceCoverData.normalized_action C hν α β hk hK
  have he : B = J := ContinuousLinearMap.ext fun x => (hB x).trans (hJ x).symm
  subst B
  have hf := split_anti C α k hg
  have hlim : Tendsto (fun r => A.volume (C.periodProjection ⁻¹' D r)ᶜ) atTop (𝓝 0) := by
    refine ho.congr' (Eventually.of_forall fun r => ?_)
    exact ((C.periodProjection_preserving hβ A.compatible).measure_preimage
      (hm r).compl.nullMeasurableSet).symm
  refine ⟨_, _, _, inferInstance, inferInstance, A.volume, inferInstance, p, _, inferInstance,
    inferInstance, F.line, jointMomentScale V, _, _, F.density, F.exterior, F.slope, F.const,
    F.d, jointMomentScale_ne_zero V, ?_, ⟨F.scaled⟩, hlim, F.integrable, F.pole_left,
    F.pole_right, F.eq_zero, F.expansion⟩
  intro r l
  dsimp only
  rw [hword, A.cellRemainder_eq_continuous p hf hact]

end Langlands.KazhdanPatterson
