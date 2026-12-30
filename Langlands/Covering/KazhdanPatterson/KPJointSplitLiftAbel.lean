import Langlands.Covering.KazhdanPatterson.KPJointSplitPowerWeight
import Langlands.Covering.KazhdanPatterson.KPJointSplitOrbital
import Langlands.Covering.KazhdanPatterson.KPRankTwoJordanCoverOrbit

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 220000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj CompactlySupported NNReal Classical
namespace Langlands.KazhdanPatterson.RankTwoMoments
open Langlands.GroupScheme Langlands.Global Langlands.Global.AdelicGroupPoints
  Langlands.Global.RestrictionSplitCentre Langlands.TraceFormula GeneralLinearGroupPoints
  Langlands.QuotientIntegration JacquetLanglands KTheory
attribute [local instance] trivialCoefficientAction
open GeneralLinear (scalar)
open scoped commutatorElement
variable {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n]
    {hζ : (primitiveRoots n K).Nonempty} (C : KPTraceCoverData hζ 2 0)
local notation "D" => C.datum
local notation "E" => (D).cocycle.Extension
local notation "M" => E ⧸ kpSplitCentreLift D
local notation "hr" => Nat.succ_ne_zero 1
local notation "p" => kpSplitCentreQuotientProjection D hr
local notation "q" => QuotientGroup.mk' (kpSplitCentreLift D)
local notation "σ" => C.rationalLift
local notation "N" => AdelicGL.determinantNormOne K 2
private local instance (i : KTheory.NumberFieldPlace K) :
    TopologicalSpace (C.datum.localCocycle i).Extension := C.topology i
private local instance (i : KTheory.NumberFieldPlace K) :
    IsTopologicalGroup (C.datum.localCocycle i).Extension := C.group i
private local instance : TopologicalSpace C.datum.cocycle.Extension := C.datum.adelicTopology
private local instance : IsTopologicalGroup C.datum.cocycle.Extension :=
  C.datum.adelic_isTopologicalGroup C.levels
local notation "hop" => kpSplitCentreQuotientProjection_isOpenQuotientMap D C.levels C.proj hr
local notation "τ" => (q).comp σ
local notation "A" => Adeles K
local notation "W" => jordanLiftShear C
local notation "H" => jordanCompact K
local notation "L" => liftedConjugate p (hop).surjective
open Langlands.GroupScheme.GeneralLinear (diagonalMatrixUnits)
open Langlands.Global.AdelicBlockDeterminantCharacter
open _root_.MeasureTheory _root_.MeasureTheory.Measure BaseChange
attribute [local instance high] BaseChange.leftQuotientMeasurableSpace
attribute [local instance] BaseChange.leftQuotient_borelSpace
local notation "δ" => diagonalMatrixUnits (n := Fin 2) K
local notation "Z" => ordinaryDiagonal K
local notation "R" => rationalDiagonal K
local notation "S" => RegularSplitPair K
local notation "r" => fun s => Units.val (diagonalUnits K (splitShearScale K s))
local notation "U" => jordanAdeleShear K
local notation "P" => Adeles K × (↥H)
local notation "d" => Global.diagonal K (n : K)⁻¹
local notation "B" => jordanLiftPow p (hop).surjective n

private theorem mul_sub_lemma {G : Type*} [Group G] (a b c : G) (h : b⁻¹ * a * b = a * c) :
    a⁻¹ * b * a * c = b := by
  rw [mul_assoc _ a c, ← h]
  group

private theorem lift_shear_conjugate (s : S) (x : A) :
    (W ((r) s * x))⁻¹ * τ (δ s.val) * W ((r) s * x) = τ (δ s.val) * W x := by
  have h : (R s.val).val⁻¹ * U (d * ((r) s * x)) * (R s.val).val = U (d * ((r) s * x - x)) := by
    rw [mul_sub, mul_left_comm d, sub_eq_add_neg, jordanAdeleShear_add]
    have he : U (-(d * x)) = (U (d * x))⁻¹ := by
      apply eq_inv_of_mul_eq_one_left
      rw [← jordanAdeleShear_add, neg_add_cancel]
      exact (mul_left_cancel (a := U 0) (by rw [← jordanAdeleShear_add, zero_add, mul_one]))
    rw [he,eq_mul_inv_iff_mul_eq]
    exact mul_sub_lemma _ _ _ (splitShear_conjugate K s (d * x))
  have ht : (τ (δ s.val))⁻¹ * W ((r) s * x) * τ (δ s.val) = W ((r) s * x - x) := by
    rw [jordanLiftShear, jordanLiftPow_conj _ C.periodProjection_central
      (periodProjection_ker_pow C), coverRational_projection]
    exact congrArg (B) h
  have hu : (τ (δ s.val))⁻¹ * W ((r) s * x) * τ (δ s.val) * W x = W ((r) s * x) := by
    rw [ht,← jordanLiftShear_add, sub_add_cancel]
  rw [mul_assoc (τ (δ s.val))⁻¹, mul_assoc (τ (δ s.val))⁻¹, inv_mul_eq_iff_eq_mul] at hu
  rw [mul_assoc, inv_mul_eq_iff_eq_mul]
  exact hu.symm.trans (mul_assoc _ _ _)

/-- The covering triangular kernel with the diagonal variable indexing roots. -/
def splitCoverAbelKernel (u : C_c(M, ℂ)) (z : Z) (x : P) : ℂ :=
  u (L (B z.val * W x.1) x.2.val)

theorem continuous_splitCoverAbelKernel (u : C_c(M, ℂ)) :
    Continuous (Function.uncurry (splitCoverAbelKernel C u)) := by
  apply u.continuous.comp
  refine (continuous_liftedConjugate_prod (hop).surjective C.periodProjection_central hop).comp
    (f := fun x : (↥Z) × P => (B x.1.val * W x.2.1, x.2.2.val)) ?_
  exact (((continuous_jordanLiftPow (hop).surjective C.periodProjection_central
    (periodProjection_ker_pow C) hop).comp (continuous_subtype_val.comp continuous_fst)).mul
    ((continuous_jordanLiftShear C).comp (continuous_fst.comp continuous_snd))).prodMk
    (continuous_subtype_val.comp (continuous_snd.comp continuous_snd))

theorem splitCoverAbelKernel_rational (u : C_c(M, ℂ)) (s : Fin 2 → Kˣ) (x : P) :
    splitCoverAbelKernel C u (R s) x = u (L (τ (δ (s ^ n)) * W x.1) x.2.val) := by
  change u (L (B (kpTraceNormOneEmbedding K 2 (δ s)) * W x.1) x.2.val) = _
  rw [← coverRational_projection C, jordanLiftPow_mk _ C.periodProjection_central
    (periodProjection_ker_pow C), map_pow, map_pow]

theorem splitCoverAbelKernel_scalar (u : C_c(M, ℂ)) {s : Fin 2 → Kˣ} {a : Kˣ}
    (hs : s ^ n = fun _ => a) (x : P) :
    splitCoverAbelKernel C u (R s) x = u (jordanCoverOrbit C a x) := by
  rw [splitCoverAbelKernel_rational, hs]
  rfl

variable [LocallyCompactSpace (AdelicGL.determinantNormOne K 2)]
  [SecondCountableTopology (AdelicGL.determinantNormOne K 2)]

theorem splitPowerTest_abel (u : C_c(M, ℂ)) (s : S) (hs : Function.Injective (s.val ^ n)) (x : P) :
    splitOrbitTest K s.val (splitPowerTest C u s) (splitAbelOrbit K ⟨_,hs⟩ x) =
      splitCoverAbelKernel C u (R s.val) x := by
  let t : S := ⟨_,hs⟩
  let g := W ((r) t * x.1)
  obtain ⟨k,hk⟩ := (hop).surjective x.2.val
  have he : splitAbelOrbit K t x = leftQuotientMap (Z) (p (g * k)) := by
    rw [map_mul,hk,projection_jordanLiftShear]
    rfl
  rw [he, splitPowerTest_mk s hs, splitCoverAbelKernel_rational, ← hk,
    liftedConjugate_mk _ C.periodProjection_central, ← lift_shear_conjugate C t x.1]
  change u ((g * k)⁻¹ * τ (δ s.val ^ n) * (g * k)) = u (k⁻¹ * (g⁻¹ * τ (δ (s.val ^ n)) * g) * k)
  rw [map_pow (δ) s.val, mul_inv_rev]
  simp only [mul_assoc]

private local instance : T2Space (N) := (normOneAdelicHomeomorph K 2).symm.toHomeomorph.isEmbedding.t2Space
private local instance : CompactSpace (H) := isCompact_iff_compactSpace.mp (isCompact_jordanCompact K)
open scoped Pointwise

omit [LocallyCompactSpace (N)] [SecondCountableTopology (N)] in
theorem compact_splitCoverAbelKernel_pow (u : C_c(M, ℂ)) :
    ∃ V : Set (↥Z), IsCompact V ∧ ∃ T : Set P, IsCompact T ∧
      ∀ z x, splitCoverAbelKernel C u z x ≠ 0 → z ^ n ∈ V ∧ x ∈ T := by
  let V := ((H) : Set N) * ((p) '' tsupport u) * ((H) : Set N)⁻¹
  have hV : IsCompact V := ((isCompact_jordanCompact K).mul
    (u.hasCompactSupport.isCompact.image (hop).continuous)).mul (isCompact_jordanCompact K).inv
  let T := (splitBorelChart K) ⁻¹' (Subtype.val ⁻¹' V)
  have hT : IsCompact T := (splitBorelChart K).isCompact_preimage.mpr
    ((isClosed_jordanBorel K).isClosedEmbedding_subtypeVal.isCompact_preimage hV)
  refine ⟨Prod.fst '' T,hT.image continuous_fst,(Prod.snd '' T) ×ˢ Set.univ,
    (hT.image continuous_snd).prod isCompact_univ,fun z x hx => ?_⟩
  have ht : (z ^ n,x.1) ∈ T := by
    change z.val ^ n * U x.1 ∈ V
    let y := L (B z.val * W x.1) x.2.val
    have hy : y ∈ tsupport u := subset_tsupport u hx
    refine ⟨x.2.val * p y,⟨_,x.2.property,_,⟨y,hy,rfl⟩,rfl⟩,x.2.val⁻¹,?_,?_⟩
    · simp
    · unfold y
      rw [projection_liftedConjugate, map_mul, projection_jordanLiftPow, projection_jordanLiftShear]
      group
  exact ⟨⟨_,ht,rfl⟩,⟨_,ht,rfl⟩,Set.mem_univ _⟩

private local instance : SecondCountableTopology (Adeles K) := adeles_secondCountableTopology K
private local instance : SecondCountableTopology (H) := TopologicalSpace.Subtype.secondCountableTopology (H : Set N)
private local instance : MeasurableSpace (Adeles K) := borel _
private local instance : BorelSpace (Adeles K) := ⟨rfl⟩
variable [MeasurableSpace (AdelicGL.determinantNormOne K 2)] [BorelSpace (AdelicGL.determinantNormOne K 2)]
  {μN : Measure (AdelicGL.determinantNormOne K 2)} [IsHaarMeasure μN]
  (m : CommonCentralizerMeasures (adelicDeterminantNormOneRational K 2) (ordinaryDiagonal K) μN)
  (μA : Measure (Adeles K)) [IsAddHaarMeasure μA]
  (μH : Measure (↥(jordanCompact K))) [IsHaarMeasure μH]

/-- Simultaneous change of variables for weighted ordinary and covering orbits. -/
theorem splitOrbital_eq_both_abel : ∃ c : ℝ≥0, 0 < c ∧ ∀ (s : S)
    (w : LeftQuotient Z → ℂ), Continuous w →
    (∀ f : C_c(↥N, ℂ), (∫ z, w z * splitOrbitTest K s.val f z ∂m.orbital) =
      (c : ℂ) * ∫ x, w (splitAbelOrbit K s x) * splitAbelKernel K f (R s.val) x ∂μA.prod μH) ∧
    (∀ u : C_c(M, ℂ), ∀ hs : Function.Injective (s.val ^ n),
      (∫ z, w z * splitOrbitTest K s.val (splitPowerTest C u s) z ∂m.orbital) =
        (c : ℂ) * ∫ x, w (splitAbelOrbit K ⟨_,hs⟩ x) * splitCoverAbelKernel C u (R s.val) x ∂μA.prod μH) := by
  obtain ⟨c,hc,he⟩ := splitOrbital_eq_abel_map K m μA μH
  refine ⟨c,hc,fun s w hw => ?_⟩
  have ha (f : C_c(↥N, ℂ)) (t : S) : (∫ z, w z * splitOrbitTest K s.val f z ∂m.orbital) =
      (c : ℂ) * ∫ x, w (splitAbelOrbit K t x) * splitOrbitTest K s.val f (splitAbelOrbit K t x) ∂μA.prod μH := by
    have h : Continuous (fun z => w z * splitOrbitTest K s.val f z) :=
      hw.mul (continuous_splitOrbitTest K s.val f)
    rw [he t, integral_smul_nnreal_measure, integral_map (continuous_splitAbelOrbit K t).measurable.aemeasurable
      h.aestronglyMeasurable]
    simp only [NNReal.smul_def, Complex.real_smul]
  constructor
  · intro f
    simpa only [splitOrbitTest_abel] using ha f s
  · intro u hs
    simpa only [splitPowerTest_abel] using ha (splitPowerTest C u s) ⟨_,hs⟩

end Langlands.KazhdanPatterson.RankTwoMoments
