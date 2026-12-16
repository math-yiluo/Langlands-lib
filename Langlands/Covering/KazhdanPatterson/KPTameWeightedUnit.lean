import Langlands.Covering.KazhdanPatterson.KPAlignedWeylFactor
import Langlands.Covering.KazhdanPatterson.KPTameWeightedDescent
import Langlands.Covering.KazhdanPatterson.KPIntegralLeviConjugator
import Langlands.Covering.KazhdanPatterson.KPIntegralStarOrbitSupport
import Langlands.Covering.KazhdanPatterson.KPTraceStarOrbits
import Langlands.BaseChange.RegularSemisimpleOrbit
import Langlands.Covering.KazhdanPatterson.KPStarPullbackTest
import Langlands.Analysis.Local.LeftQuotientProduct

/-! # The normalized tame weighted unit identity on the regular power locus -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace Langlands.KazhdanPatterson.KPLeviClass

open GeneralLinear (BlockShape)
open GeneralLinearGroup (integralSubgroup exists_conj_mem_integralSubgroup_of_pow)
open CharZeroLocalField (residueChar)
open NormalizedTwoCocycle.Extension (projection sectionMap)
open JacquetLanglands (IsRegularSemisimple)
open BaseChange BaseChange.TwistedVanDijk MeasureTheory QuotientIntegration TraceFormula
open scoped Classical
open private jordan_translate conj_pow' from Langlands.Covering.KazhdanPatterson.KPTameWeightedDescent
attribute [local instance] trivialCoefficientAction
attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] glMeasurableSpace glBorelSpace leftQuotient_borelSpace
  LocalFieldTopology.t2Space LocalFieldTopology.generalLinear_t2Space
  LocalFieldTopology.generalLinear_locallyCompactSpace LocalFieldTopology.generalLinear_secondCountableTopology

variable {r n : ℕ} {c : ℤ} (B : BlockShape (r+1))
  {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
local notation "I" => Fin B.length
local notation "G" => GeneralLinear (r+1) F
local notation "K" => integralSubgroup (Fin (r+1)) (FML.ringOfIntegers F)
local notation "ι" => B.leviEmbedding F

/-- Include left invariance for descent to the common centralizer quotient. -/
def IsLeviWeight (w : G → ℂ) : Prop :=
  IsOrbitalWeight B w ∧ ∀ (l : B.Levi F) (y : G), w (ι l * y) = w y

def weightedUnit (g : G) (w : G → ℂ) (y : G) : ℂ :=
  (kpWeylDiscriminantFactor g : ℂ) * (kpIntegralUnitFunction (y⁻¹ * g * y) * w y)

private theorem integral_representative [NeZero n] (x : B.Levi F)
    (y : G) (hy : y⁻¹ * (ι x) ^ n * y ∈ K) : ∃ l : B.Levi F, ι (l⁻¹ * x * l) ∈ K := by
  obtain ⟨z, hz⟩ := exists_conj_mem_integralSubgroup_of_pow (FML.ringOfIntegers F)
    (y⁻¹ * ι x * y) (NeZero.pos n) (by rw [conj_pow']; exact hy)
  let t := y * z
  have ht : t⁻¹ * ι x * t ∈ K := by simpa only [t, mul_inv_rev, mul_assoc] using hz
  obtain ⟨b, hb, k, hk, he⟩ := exists_parabolic_mul_integralGL B t
  let P : B.parabolic F := ⟨b, hb⟩
  let Q := P⁻¹ * B.leviInParabolic F x * P
  have hQ : Q.val ∈ TwistedVanDijk.integralGL F (r+1) := by
    have he' : Q.val = k * (t⁻¹ * ι x * t) * k⁻¹ := by
      change b⁻¹ * ι x * b = _
      rw [he]; group
    rw [he']
    exact mul_mem (mul_mem hk ht) (inv_mem hk)
  refine ⟨B.leviProjection F P, (leviEmbedding_mem_integralGL_iff B _).mpr ?_⟩
  simpa only [Q, map_mul, map_inv, BlockShape.leviProjection_section] using
    leviProjection_mem_integralGL B Q hQ

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
private theorem translated_pow (x : B.Levi F) (b : I → rootsOfUnity n F) :
    ι (translate B x b) ^ n = (ι x) ^ n := by rw [← map_pow, translate_pow, map_pow]

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
private theorem translated_conj (x l : B.Levi F) (b : I → rootsOfUnity n F) :
    ι (translate B (l⁻¹ * x * l) b) = (ι l)⁻¹ * ι (translate B x b) * ι l := by
  have hc := Subgroup.mem_center_iff.mp (B.blockScalarLevi_mem_center F (fun i => (b i).val)) l⁻¹
  rw [← map_inv, ← map_mul, ← map_mul, translate, translate, ← mul_assoc, ← mul_assoc,
    ← mul_assoc, hc]

variable (hnF : (n : F) ≠ 0) (κ : CentralTwoCocycle (GeneralLinear (r+1) F) (rootsOfUnity n F))
  (H : Fˣ →* Fˣ →* rootsOfUnity n F)
local notation "τ" => CentralTwoCocycle.pointwiseMul κ (determinantTwist (r := r+1) H c)
variable (D : LocalSplitData (projection (κ.pointwiseMul (determinantTwist (r := r+1) H c))))
  (ε : rootsOfUnity n F →* ℂˣ)

/-- By conjugation equivariance the star of the conjugate is the conjugate
of the star by the lift of the argument. -/
def weightedCoveredUnit (g : G) (w : G → ℂ) (y : G) : ℂ :=
  (kpWeylDiscriminantFactor (g ^ n) : ℂ) *
    (kpCoveredIntegralUnitFunction τ D ε (kpTwistedStarMap hnF κ H c (y⁻¹ * g * y)) * w y)

variable [NeZero n] [CharZero F]

private theorem normalized_integral_case (hD : D.base.toSubgroup = K)
    (ho : Odd n) (hn : n.Coprime (residueChar F)) (hζ : (primitiveRoots n F).Nonempty)
    (h1 : KPMezoAssumptionOne n (r+1) c) {x : B.Levi F} (hx : KPPrimaryLevi B x)
    (hreg : IsRegularSemisimple ((ι x) ^ n)) (hK : ι x ∈ K) (i : I) :
    ∃ a : relativeRoots B i n F, ∀ w : G → ℂ, IsOrbitalWeight B w →
      ∀ (b : relativeRoots B i n F) (y : G), weightedUnit (ι (translate B x b.val)) w y =
        if b = a then weightedCoveredUnit hnF κ H D ε (ι x) w y else 0 := by
  obtain ⟨s, u, a, h, ha⟩ := exists_tame_aligned B hζ h1 hx hK i
  have ht : HasAlignedTorsionPart n (ι (translate B x a.val)) :=
    ⟨_, _, jordan_translate B h hn a.val, ha⟩
  have he := ht.weyl_eq hn (by rw [translated_pow]; exact hreg)
  rw [translated_pow] at he
  refine ⟨a, ?_⟩
  intro w hw b y
  unfold weightedUnit weightedCoveredUnit
  split
  · subst b
    rw [he, kpTwistedStarMap_conj, covered_unit_of_aligned B hnF κ H D ε hD ho hK h hn ha]
  · rename_i hb
    unfold kpIntegralUnitFunction
    split
    · rename_i hy
      rw [hw.zero_of_unaligned B hK h hn ha hb y hy, mul_zero, mul_zero]
    · rw [zero_mul, mul_zero]

/-- The same relative translate works everywhere, including for elements
outside the integral subgroup. -/
theorem exists_normalized_translate (hD : D.base.toSubgroup = K)
    (ho : Odd n) (hn : n.Coprime (residueChar F)) (hζ : (primitiveRoots n F).Nonempty)
    (h1 : KPMezoAssumptionOne n (r+1) c) {x : B.Levi F} (hx : KPPrimaryLevi B x)
    (hreg : IsRegularSemisimple ((ι x) ^ n)) (i : I) :
    ∃ a : relativeRoots B i n F, ∀ w : G → ℂ, IsLeviWeight B w →
      ∀ (b : relativeRoots B i n F) (y : G), weightedUnit (ι (translate B x b.val)) w y =
        if b = a then weightedCoveredUnit hnF κ H D ε (ι x) w y else 0 := by
  by_cases hs : ∃ y : G, y⁻¹ * (ι x) ^ n * y ∈ K
  · obtain ⟨y, hy⟩ := hs
    obtain ⟨l, hl⟩ := integral_representative B x y hy
    have hp : KPPrimaryLevi B (l⁻¹ * x * l) := by
      intro j
      change KPPrimary ((l j)⁻¹ * x j * l j)
      simpa only [inv_inv] using (hx j).conj (l j)⁻¹
    have he : (ι (l⁻¹ * x * l)) ^ n = (ι l)⁻¹ * (ι x) ^ n * ι l := by
      rw [map_mul, map_mul, map_inv, conj_pow']
    have hr : IsRegularSemisimple ((ι (l⁻¹ * x * l)) ^ n) := by
      rw [he, isRegularSemisimple_conj_iff]; exact hreg
    obtain ⟨a, ha⟩ := normalized_integral_case B hnF κ H D ε hD ho hn hζ h1 hp hr hl i
    refine ⟨a, ?_⟩
    intro w hw b z
    have h := ha w hw.1 b ((ι l)⁻¹ * z)
    have hc (g : G) : ((ι l)⁻¹ * z)⁻¹ * ((ι l)⁻¹ * g * ι l) * ((ι l)⁻¹ * z) = z⁻¹ * g * z := by group
    have hw' : w ((ι l)⁻¹ * z) = w z := by rw [← map_inv]; exact hw.2 _ _
    unfold weightedUnit weightedCoveredUnit at h
    rw [translated_conj, kpWeylDiscriminantFactor_conj, hc, hw', he, kpWeylDiscriminantFactor_conj,
      map_mul, map_mul, map_inv, hc] at h
    exact h
  · push Not at hs
    refine ⟨⟨fun _ => 1, rfl⟩, ?_⟩
    intro w _ b y
    have hlin : y⁻¹ * ι (translate B x b.val) * y ∉ K := by
      intro h
      have hv := (K).pow_mem h n
      rw [conj_pow', translated_pow] at hv
      exact hs y hv
    have hcov : projection τ (kpTwistedStarMap hnF κ H c (y⁻¹ * ι x * y)) ∉ D.base := by
      rw [projection_kpTwistedStarMap, conj_pow']
      change _ ∉ D.base.toSubgroup
      rw [hD]; exact hs y
    simp only [weightedUnit, kpIntegralUnitFunction, ite_eq_right hlin, weightedCoveredUnit,
      kpCoveredIntegralUnitFunction, dite_eq_right hcov, zero_mul, mul_zero, ite_self]

omit [CharZero F] in
private theorem integrable_weighted_unit {g : B.Levi F} (hg : IsRegularSemisimple (ι g))
    {w : G → ℂ} (hw : IsLeviWeight B w) {T : Subgroup G} (hT : T = glCentralizer (ι g))
    (ν : Measure (LeftQuotient T)) [IsFiniteMeasureOnCompacts ν] :
    Integrable (fun a : LeftQuotient T => weightedUnit (ι g) w a.out) ν := by
  subst T
  have ho : IsOpen (K : Set G) := GeneralLinearGroup.isOpen_integralSubgroup _ _
    (Valuation.isOpen_integer (v := ValuativeRel.valuation F))
  have hK : IsCompact (K : Set G) := GeneralLinearGroup.isCompact_integralSubgroup _ _
    (IsNonarchimedeanLocalField.isCompact_closedBall F 1)
  have hc : Continuous (fun y : G => w y⁻¹) := by
    apply continuous_of_openSubgroup_leftInvariant ho
    intro k hk y
    rw [mul_inv_rev, hw.1.1 _ _ ((K).inv_mem hk)]
  have hwc : Continuous w := by simpa only [Function.comp_def, inv_inv] using hc.comp continuous_inv
  let Z := glCentralizer (ι g)
  let W : LeftQuotient Z → ℂ := fun a => w a.out
  have hW : Continuous W := by
    rw [(leftQuotient_isOpenQuotientMap Z).isQuotientMap.continuous_iff]
    apply hwc.congr
    intro y
    let v := (leftQuotientMap Z y).out
    have hy : y * v⁻¹ ∈ Z := leftQuotient_mk_out_eq Z y
    obtain ⟨l, hl⟩ := glCentralizer_le_leviSubgroup_of_isRegularSemisimple B g hg hy
    change w y = w v
    simpa only [hl, inv_mul_cancel_right] using hw.2 l v
  let f := twistedOrbitFunction (MonoidHom.id G) (ι g) kpIntegralUnitFunction
  have hf : Continuous f := continuous_kpIntegralOrbitFunction _ ho
  have hs : HasCompactSupport f := by
    apply hasCompactSupport_regularSemisimpleOrbitFunction _ hg
    apply HasCompactSupport.of_support_subset_isCompact hK
    intro y hy
    by_contra hn
    exact hy (ite_eq_right hn)
  have he : (fun a : LeftQuotient Z => weightedUnit (ι g) w a.out) =
      fun a => (kpWeylDiscriminantFactor (ι g) : ℂ) * (f a * W a) := by
    funext a
    have ha : kpIntegralUnitFunction (a.out⁻¹ * ι g * a.out) = f a := congrArg f (Quotient.out_eq a)
    rw [weightedUnit, ha]
  rw [he]
  exact ((hf.mul hW).integrable_of_hasCompactSupport (hs.mul_right)).const_mul _

/-- Absolute convergence and the normalized orbital identity with one common
measure on the quotient by the centralizer of the power. -/
theorem tame_weighted_unit (hD : D.base.toSubgroup = K) (hr : 1 < r+1)
    (hn : n.Coprime (residueChar F)) (hζ : (primitiveRoots n F).Nonempty)
    (h1 : KPMezoAssumptionOne n (r+1) c) {x : B.Levi F} (hx : KPPrimaryLevi B x)
    (hreg : IsRegularSemisimple ((ι x) ^ n)) (i : I) {w : G → ℂ} (hw : IsLeviWeight B w)
    (ν : Measure (LeftQuotient (glCentralizer ((ι x) ^ n)))) [IsFiniteMeasureOnCompacts ν] :
    (∀ b : relativeRoots B i n F, Integrable
      (fun q => weightedUnit (ι (translate B x b.val)) w q.out) ν) ∧
    Integrable (fun q => weightedCoveredUnit hnF κ H D ε (ι x) w q.out) ν ∧
    HasSum (fun b : relativeRoots B i n F => ∫ q, weightedUnit (ι (translate B x b.val)) w q.out ∂ν)
      (∫ q, weightedCoveredUnit hnF κ H D ε (ι x) w q.out ∂ν) := by
  have ho : Odd n := (h1 2 (by decide) hr).1.odd_of_right
  obtain ⟨a, ha⟩ := exists_normalized_translate B hnF κ H D ε hD ho hn hζ h1 hx hreg i
  have hi (b : relativeRoots B i n F) :
      Integrable (fun q => weightedUnit (ι (translate B x b.val)) w q.out) ν := by
    have hb : IsRegularSemisimple (ι (translate B x b.val) ^ n) := by rw [translated_pow]; exact hreg
    have hT := glCentralizer_pow_of_regular hb
    rw [translated_pow] at hT
    exact integrable_weighted_unit B (kpRegular_of_regular_pow hb) hw hT ν
  have he : weightedUnit (ι (translate B x a.val)) w = weightedCoveredUnit hnF κ H D ε (ι x) w :=
    funext fun y => (ha w hw a y).trans (ite_eq_left rfl)
  refine ⟨hi, he ▸ hi a, ?_⟩
  rw [← he]
  apply hasSum_single a
  intro b hb
  simp only [ha w hw b, ite_eq_right hb, integral_zero]

end Langlands.KazhdanPatterson.KPLeviClass
