import Langlands.Covering.KazhdanPatterson.KPJointArchAbelWeight

/-! # An infinite-place weight for the Abel transform on the diagonal torus -/
noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory Set Filter
open scoped CategoryTheory.MonObj NNReal Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 350000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
namespace Langlands.KazhdanPatterson.RankTwoMoments
open Langlands.GroupScheme Langlands.Global Langlands.Global.AdelicGroupPoints
  Langlands.Global.GeneralLinearStandardFamily Langlands.Global.GeneralLinearGroupPoints
  Langlands.Global.ArthurParabolicSpaces Langlands.Global.ArthurTruncation
  Langlands.Global.AdelicSiegelFactors Langlands.GroupScheme.RealTorusSpace
open Langlands.GroupScheme.GeneralLinear (diagonalMatrixUnits)
open Langlands.TraceFormula Langlands.Global.RestrictionSplitCentre
open Langlands.QuotientIntegration
open scoped _root_.Topology
open _root_.MeasureTheory.Measure Metric
variable (F : Type) [Field F] [NumberField F] (w : InfinitePlace F)
local notation "A" => Adeles F
local notation "L" => InfiniteCompletion F w
private local instance : SecondCountableTopology (Adeles F) := adeles_secondCountableTopology F
private local instance : T2Space (Adeles F) := adeles_t2Space F
private local instance : MeasurableSpace (InfiniteCompletion F w) := borel _
private local instance : BorelSpace (InfiniteCompletion F w) := ⟨rfl⟩
private local instance : ProperSpace (InfiniteCompletion F w) := by
  let : NontriviallyNormedField (InfiniteCompletion F w) :=
    Langlands.AlgebraicGeometry.PointTopology.infiniteCompletionNontriviallyNormedField w
  exact ProperSpace.of_locallyCompactSpace (InfiniteCompletion F w)
private local instance : LocallyCompactSpace (Adeles F) := adeles_locallyCompactSpace F
private local instance : SecondCountableTopology (InfiniteCompletion F w) :=
  infiniteCompletion_secondCountableTopology F w
local notation "P" => infiniteProjection F w
local notation "B" => ball (0 : L) 1
private local instance : MeasurableSpace (Adeles F) := borel _
private local instance : BorelSpace (Adeles F) := ⟨rfl⟩
variable (ρ : Measure (Adeles F)) [IsAddHaarMeasure ρ]
    (σ : Measure (InfiniteCompletion F w)) [IsAddHaarMeasure σ]
local notation "𝕜" => CommRingCat.of F
local notation "G" => GroupScheme.GeneralLinear.groupScheme (Fin 2) 𝕜
local notation "H" => AdelicGroupPoints F G
local notation "𝓕" => family F 2
private local instance : IsAffine (G).X.left := GroupScheme.GeneralLinear.isAffine_groupScheme (Fin 2) _
private local instance : Smooth (G).X.hom := GroupScheme.GeneralLinear.smoothStatement (Fin 2) _
attribute [local irreducible] family
variable {K : Subgroup (AdelicGroupPoints F (GroupScheme.GeneralLinear.groupScheme (Fin 2) (CommRingCat.of F)))}
  (hK : IsIwasawaCompact (Standard.parabolicHom (family F 2).i (family F 2).ν ∅) K)
  (hρ : Function.Bijective (restrictToTorus F (family F 2).i (family F 2).ν ∅))
local notation "v" => (Sum.inl w : Place F)
local notation "M" => Langlands.GeneralLinear 2 L
local notation "Z" => abelPlaceHeight F hK hρ v
local notation "U" => abelRegularWeight F hK hρ v
local notation "W" => Langlands.GeneralLinear.permutation 2 (L) Fin.revPerm
local notation "ℓ" => jordanLocalLog F w

local notation "T" => ordinaryDiagonal F
local notation "N" => AdelicGL.determinantNormOne F 2
local notation "K₀" => jordanCompact F
local notation "Y" => A × (↥K₀)
local notation "R" => rationalDiagonal F
local notation "I" => diagonalIdeles F

/-- One minus the second diagonal entry divided by the first, as an adele. -/
def torusShearDifference (z : T) : A := 1 - (I z 1 * (I z 0)⁻¹).val

local notation "Δ" => torusShearDifference F

theorem continuous_torusShearDifference : Continuous (Δ) := by
  have h (i : Fin 2) := (continuous_apply i).comp (continuous_diagonalIdeles F)
  exact continuous_const.sub (Units.continuous_val.comp ((h 1).mul (h 0).inv))

theorem torusShearDifference_rational (t : Fin 2 → Fˣ) :
    Δ (R t) = Global.diagonal F (1 - (t 1 * (t 0)⁻¹).val) := by
  rw [torusShearDifference,diagonalIdeles_rational,← map_inv,← map_mul,map_sub,map_one]
  rfl

theorem torusShearDifference_scalar {t : Fin 2 → Fˣ} (ht : ¬ Function.Injective t) :
    Δ (R t) = 0 := by
  have he : t 1 = t 0 := by
    by_contra hn
    apply ht
    intro i j hij
    fin_cases i <;> fin_cases j
    · rfl
    · exact (hn hij.symm).elim
    · exact (hn hij).elim
    · rfl
  rw [torusShearDifference_rational,he,mul_inv_cancel,Units.val_one,sub_self,map_zero]

theorem torusShearDifference_regular (j : Place F) (s : RegularSplitPair F) :
    adeleProjection F j (Δ (R s.val)) = (abelPlaceDifference F j s).val := by
  rw [torusShearDifference_rational,abelPlaceDifference,← map_inv,← map_inv]
  change _ = adeleProjection F j (Global.diagonal F ((splitShearScale F s)⁻¹).val)
  congr 2
  simp only [splitShearScale, inv_div, Units.val_div_eq_div_val,Units.val_mk0,Units.val_mul,
    Units.val_inv_eq_inv_val]
  rw [sub_div,div_self (s.val 0).ne_zero,div_eq_mul_inv]

theorem torusShearDifference_mul {j : Place F} {a : T}
    (ha : adeleProjection F j (I a 0).val = adeleProjection F j (I a 1).val) (z : T) :
    adeleProjection F j (Δ (z * a)) = adeleProjection F j (Δ z) := by
  let π := Units.map (adeleProjection F j).toMonoidHom
  have he : π (I a 0) = π (I a 1) := Units.ext ha
  simp only [torusShearDifference,map_sub,map_one,map_mul (I),Pi.mul_apply]
  congr 1
  change (π _).val = (π _).val
  rw [map_mul,map_mul,map_inv,map_mul,he,map_mul,map_inv]
  simp [mul_inv_rev, mul_assoc]

variable (b : AdelicGroupPoints F (GroupScheme.GeneralLinear.groupScheme (Fin 2) (CommRingCat.of F)))

/-- The compact conjugator followed by the fixed translation at the selected place. -/
def archAbelBase (k : K₀) : M := abelPlaceMatrix F v (translatedBase F b k.val)

local notation "g₀" => archAbelBase F w b

theorem continuous_archAbelBase : Continuous (g₀) :=
  (abelPlaceMatrix F v).continuous.comp ((continuous_translatedBase F b).comp continuous_subtype_val)

/-- A single weight for the regular and scalar loci of the torus. -/
def archTorusWeight (z : T) (p : Y) : ℂ :=
  archAbelWeight F w hK hρ (P (Δ z)) (P p.1) (g₀ p.2)

local notation "J" => archTorusWeight F w hK hρ b

theorem archTorusWeight_translate {a : T} (ha : P (I a 0).val = P (I a 1).val)
    {x : A} (hx : P x = 0) (z : T) (p : Y) :
    J (z * a) (p.1 + x,p.2) = J z p := by
  have he : P (Δ (z * a)) = P (Δ z) := torusShearDifference_mul F (j := v) ha z
  simp only [archTorusWeight,he,map_add,hx,add_zero]

theorem archTorusWeight_regular (s : RegularSplitPair F) {p : Y} (hp : P p.1 ≠ 0) :
    J (R s.val) p = (placeAbelWeight F hK hρ b s v p : ℂ) := by
  have he : P (Δ (R s.val)) = (abelPlaceDifference F v s).val :=
    torusShearDifference_regular F v s
  rw [archTorusWeight,he,placeAbelWeight_eq_regular]
  exact congrArg Complex.ofReal (archAbelWeight_regular F w hK hρ (abelPlaceDifference F v s) hp (g₀ p.2))

private local instance : T2Space (N) := (normOneAdelicHomeomorph F 2).symm.toHomeomorph.isEmbedding.t2Space
private local instance : T2Space (↥K₀) := Topology.IsEmbedding.subtypeVal.t2Space
private local instance : CompactSpace (↥K₀) := isCompact_iff_compactSpace.mp (isCompact_jordanCompact F)
variable [MeasurableSpace (AdelicGL.determinantNormOne F 2)] [BorelSpace (AdelicGL.determinantNormOne F 2)]
    [SecondCountableTopology (AdelicGL.determinantNormOne F 2)] (κ : Measure (↥(jordanCompact F)))
    [IsFiniteMeasure κ]
private local instance : SecondCountableTopology (↥K₀) := Topology.IsEmbedding.subtypeVal.secondCountableTopology
private local instance : BorelSpace (↥K₀) := inferInstanceAs (BorelSpace {x : N // x ∈ K₀})
private local instance : SecondCountableTopology (↥T) := Topology.IsEmbedding.subtypeVal.secondCountableTopology
private local instance : FirstCountableTopology (↥T) :=
  TopologicalSpace.SecondCountableTopology.to_firstCountableTopology _
local notation "μ₀" => ρ.prod κ

include σ in
theorem integrable_archTorusWeight (z : T) {f : Y → ℂ} (hf : Continuous f) (hc : HasCompactSupport f) :
    Integrable (fun p => J z p * f p) (μ₀) :=
  integrable_archAbelWeight F w ρ σ hK hρ κ (continuous_archAbelBase F w b) (P (Δ z)) hf hc

include σ in
theorem continuous_archTorusWeight_integral {a : (↥T) → Y → ℂ} {z : (↥T) → (↥T)}
    (hz : Continuous z) (ha : Continuous (Function.uncurry a)) (hc : HasCompactSupport (Function.uncurry a)) :
    Continuous (fun t => ∫ p, J (z t) p * a t p ∂(μ₀)) :=
  continuous_archAbelWeight_integral F w ρ σ hK hρ κ (continuous_archAbelBase F w b)
    ((continuous_infiniteProjection F w).comp ((continuous_torusShearDifference F).comp hz)) ha hc

include σ in
omit [BorelSpace (N)] [SecondCountableTopology (N)] [IsFiniteMeasure κ] in
theorem integral_archTorusWeight_regular (s : RegularSplitPair F) (f : Y → ℂ) :
    (∫ p, J (R s.val) p * f p ∂(μ₀)) = placeAbelIntegral F hK hρ b (μ₀) s f v := by
  refine integral_congr_ae ?_
  filter_upwards [quasiMeasurePreserving_fst.ae (ae_infiniteProjection_ne_zero F w ρ σ)] with p hp
  exact congrArg (fun x => x * f p) (archTorusWeight_regular F w hK hρ b s hp)

section Cancellation
variable {X : Type} [TopologicalSpace X] [SecondCountableTopology X] [MeasurableSpace X]
    [BorelSpace X] (ν : Measure X) [IsFiniteMeasure ν]

omit [MeasurableSpace (N)] [BorelSpace (N)] [SecondCountableTopology (N)] in
/-- The integral of a test with cancellation against a weight depending only
on the compact parameter vanishes. -/
theorem integral_parameter_of_jordanArchCancellation {c : X → ℂ} (h₁ : Continuous c)
    {f : A × X → ℂ} (hf : Continuous f) (hc : HasCompactSupport f)
    (h : JordanArchCancellation F w σ f) :
    Integrable (fun p : A × X => c p.2 * f p) (ρ.prod ν) ∧ (∫ p, c p.2 * f p ∂ρ.prod ν) = 0 := by
  have hi : Integrable (fun p : A × X => c p.2 * f p) (ρ.prod ν) :=
    ((h₁.comp continuous_snd).mul hf).integrable_of_hasCompactSupport hc.mul_left
  refine ⟨hi,?_⟩
  rw [integral_prod_symm _ hi]
  have hh (k : X) : (∫ x, c k * f (x,k) ∂ρ) = 0 := by
    rw [integral_const_mul, integral_eq_zero_of_jordanArchCancellation F w ρ σ h k,mul_zero]
    apply (hf.comp (continuous_id.prodMk continuous_const)).integrable_of_hasCompactSupport
    exact HasCompactSupport.of_support_subset_isCompact (hc.isCompact.image continuous_fst)
      (fun x hx => ⟨(x,k),subset_tsupport f hx,rfl⟩)
  simp only [hh,integral_zero]

end Cancellation

/-- At a scalar rational diagonal, archimedean cancellation leaves precisely
the negative logarithmic weight. The unit ball volume converts this value
to the primitive used in the Jordan term. -/
theorem integral_archTorusWeight_scalar {t : Fin 2 → Fˣ} (ht : ¬ Function.Injective t)
    {f : Y → ℂ} (hf : Continuous f) (hc : HasCompactSupport f) (h : JordanArchCancellation F w σ f) :
    σ.real (B) • (∫ p, J (R t) p * f p ∂(μ₀)) = -jordanPrimitiveMass κ w σ ρ f := by
  let c : (↥K₀) → ℂ := fun k => ((2 * Z (g₀ k) : ℝ) : ℂ)
  have h₁ : Continuous c := Complex.continuous_ofReal.comp
    (continuous_const.mul ((continuous_abelPlaceHeight F hK hρ v).comp (continuous_archAbelBase F w b)))
  have hj := integrable_jordanLogMass F w ρ σ κ hf hc
  obtain ⟨hi,he⟩ := integral_parameter_of_jordanArchCancellation F w ρ σ κ h₁ hf hc h
  simp_rw [archTorusWeight,torusShearDifference_scalar F ht,map_zero,archAbelWeight_zero,
    Complex.ofReal_sub,sub_mul]
  rw [integral_sub hi hj,he,zero_sub,smul_neg,jordanPrimitiveMass_eq_log F w ρ σ κ hf hc h]
  rfl

end Langlands.KazhdanPatterson.RankTwoMoments
