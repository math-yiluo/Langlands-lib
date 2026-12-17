import Langlands.Covering.KazhdanPatterson.KPRankTwoFiniteTransferStatement
import Langlands.Covering.KazhdanPatterson.KPRankTwoNormalizedTransferProof

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 8192
namespace Langlands.KazhdanPatterson

open _root_.MeasureTheory Global Global.AdelicSiegelFactors IsDedekindDomain KTheory
open NumberField hiding FinitePlace InfinitePlace
open GlobalClassFieldTheory.Reciprocity Langlands.Automorphic
open DiscreteHeckeIsolation GeneralLinearLocalChart
open NormalizedTwoCocycle.Extension (projection projection_surjective)
open scoped Classical NNReal CategoryTheory.MonObj
attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

/-- At rank two the twist-zero centre contributes no degree factor for any `n`. -/
theorem kpRankTwoMatchedTraceScale (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (n : ℕ) [NeZero n] (s : ℝ≥0) :
    kpMatchedTraceScale F 2 n 0 s =
      (LocalField.residueNormalizedAbsoluteValue F (n : F) : ℂ) * (s : ℂ) := by
  have he : kpCenterDegree 2 n 0 = 1 := by norm_num [kpCenterDegree, Int.gcd]
  have hc : kpCharacterLiftConstant F 2 n 0 = LocalField.residueNormalizedAbsoluteValue F (n : F) := by
    norm_num [kpCharacterLiftConstant, he, kpLocalDegreeFactor]
  have ha : (LocalField.residueNormalizedAbsoluteValue F (n : F) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr ((LocalField.residueNormalizedAbsoluteValue F).pos
      (by exact_mod_cast NeZero.ne n)).ne'
  rw [kpMatchedTraceScale, hc, pow_two, inv_mul_cancel_left₀ ha]

section Arithmetic
variable {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n]
set_option quotPrecheck false in
local notation "Fv" => fun v : FinitePlace K => (HeightOneSpectrum.adicAbv K v).Completion

/-- Product formula with only the tame-complement assumption. -/
theorem kpRankTwoMatchedTraceScale_product (V : Finset (FinitePlace K))
    (hv : ∀ w : {v // v ∉ V}, (Sum.inl w.val : KTheory.NumberFieldPlace K) ∈
      kpNumberFieldTamePlaces (K := K) n) (s : V → ℝ≥0) :
    (kpInfinitePowerScale K 2 n : ℂ) * ∏ v : V, kpMatchedTraceScale (Fv v.val) 2 n 0 (s v) =
      ∏ v : V, (s v : ℂ) := by
  have hp := prod_norm_diagonal_eq_one K (show (n : K) ≠ 0 by exact_mod_cast NeZero.ne n)
  have hs : Function.mulSupport (fun v => ‖finiteProjection K v (diagonal K (n : K))‖) ⊆ V := by
    intro v hmem
    by_contra hn
    exact hmem ((kpFinitePlace_residueAbs_natCast v n).symm.trans
      (kpFinitePlace_residueNormalizedAbsoluteValue_natCast v (hv ⟨v, hn⟩)))
  rw [finprod_eq_prod_of_mulSupport_subset _ hs] at hp
  simp only [norm_infiniteProjection_diagonal, NumberField.InfinitePlace.map_natCast,
    ← Finset.prod_attach V, Finset.prod_pow_eq_pow_sum, NumberField.InfinitePlace.sum_mult_eq] at hp
  have hl (v : V) : kpMatchedTraceScale (Fv v.val) 2 n 0 (s v) =
      (‖finiteProjection K v.val (diagonal K (n : K))‖ : ℂ) * (s v : ℂ) := by
    have : CharZero (Fv v.val) := charZero_of_injective_algebraMap (algebraMap K _).injective
    rw [kpRankTwoMatchedTraceScale, kpFinitePlace_residueAbs_natCast]
  rw [show V.attach = (Finset.univ : Finset V) by ext; simp] at hp
  simp_rw [hl]
  rw [Finset.prod_mul_distrib, ← mul_assoc, kpInfinitePowerScale, Real.sq_sqrt (by positivity),
    ← Complex.ofReal_prod, ← Complex.ofReal_mul, hp, Complex.ofReal_one, one_mul]

end Arithmetic

/-- Haar ratios are common to all tests, and each normalized orbital match
works for all admissible lift pairs at that place. -/
theorem kpRankTwoFiniteTransfer : KPRankTwoFiniteTransferStatement := by
  intro K _ _ n _ hζ C Fv e he V hv T B D
  let : ∀ p, MeasurableSpace (GeneralLinear 2 (Fv p)) := fun _ => borel _
  let : ∀ p, TopologicalSpace (B p) := fun p => (D p).topology
  let : ∀ p, MeasurableSpace (B p) := fun _ => borel _
  intro ν hν
  have : ∀ p, BorelSpace (GeneralLinear 2 (Fv p)) := fun _ => ⟨rfl⟩
  have : ∀ p, T2Space (GeneralLinear 2 (Fv p)) :=
    fun p => LocalFieldTopology.generalLinear_t2Space (Fv p) 2
  have : ∀ p, SecondCountableTopology (GeneralLinear 2 (Fv p)) :=
    fun p => LocalFieldTopology.generalLinear_secondCountableTopology (Fv p) 2
  have : ∀ p, LocallyCompactSpace (GeneralLinear 2 (Fv p)) :=
    fun p => LocalFieldTopology.generalLinear_locallyCompactSpace (Fv p) 2
  have : ∀ p, (kpLinearCompletionHaar e he 1 p).IsHaarMeasure := fun p =>
    (kpLinearCompletionChart p (e p) (he p).1 (he p).2 1).isHaarMeasure_map (localHaar K 1 p)
  have hpush (p : V) : ((ν p).map (projection (T p))).IsHaarMeasure := by
    have := (D p).isTopologicalGroup
    have := (D p).t2Space
    have := (D p).locallyCompactSpace
    have : BorelSpace (B p) := ⟨rfl⟩
    have hn := kpFinitePlace_natCast_ne_zero (n := n) p.val
    have : Finite (projection (T p)).ker := finite_ker_projection (T p) hn
    have : SecondCountableTopology (B p) := (D p).secondCountableTopology (projection_surjective (T p))
    exact Measure.isHaarMeasure_map (ν p) (projection (T p)) (D p).continuous_projection
      (projection_surjective (T p))
      (isProperMap_iff_tendsto_cocompact.mp (isProperMap_projection (T p) (D p) hn)).2
  let s := fun p : V => Measure.haarScalarFactor ((ν p).map (projection (T p)))
    (kpLinearCompletionHaar e he 1 p.val)
  refine ⟨s, kpRankTwoMatchedTraceScale_product V hv s, ?_⟩
  intro p
  have hs : (ν p).map (projection (T p)) = s p • kpLinearCompletionHaar e he 1 p.val :=
    Measure.isMulLeftInvariant_eq_smul _ _
  refine ⟨Measure.haarScalarFactor_pos_of_isHaarMeasure _ _, hs, ?_⟩
  intro ft ha
  have : CharZero (Fv p.val) := charZero_of_injective_algebraMap (algebraMap K _).injective
  have key := kpRankTwoNormalizedTransfer (Fv p.val) n
    (primitiveRoots_finitePlaceCompletion_nonempty hζ p.val) (kpFinitePlace_natCast_ne_zero p.val)
    (kpFinitePlace_rootsOfUnity_pow p.val) (WeilHilbertSymbol.kpFinitePlaceHilbertPairing hζ p.val)
    rfl (C.hc (.inl p.val)) (kpFinitePlaceKernelCharacter hζ p.val C.ρ)
    (WeilHilbertSymbol.kpFinitePlaceKernelCharacter_defect hζ p.val C.ρ C.hcoeff) (D p)
    (kpFinitePlaceCoefficientCharacter hζ p.val C.ε.val C.ε.property) ft ha
  refine ⟨key.1, ?_⟩
  intro f hm
  exact @key.2 f hm (ν p) (hν p) (kpLinearCompletionHaar e he 1 p.val) (by infer_instance) (s p) hs

end Langlands.KazhdanPatterson
