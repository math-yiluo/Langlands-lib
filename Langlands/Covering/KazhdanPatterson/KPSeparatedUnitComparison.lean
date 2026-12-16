import Langlands.Covering.KazhdanPatterson.KPSeparatedWeightBound
import Langlands.Covering.KazhdanPatterson.KPTameReducedFactor

/-! # Normalized unit comparison on the quotient at a separated power -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace Langlands.KazhdanPatterson.KPLeviClass

open GeneralLinear (BlockShape)
open GeneralLinearGroup (integralSubgroup)
open CharZeroLocalField (residueChar)
open NormalizedTwoCocycle.Extension (projection)
open BaseChange MeasureTheory QuotientIntegration TraceFormula
open scoped Classical
open private conj_pow' from Langlands.Covering.KazhdanPatterson.KPTameWeightedDescent
open private translated_pow from Langlands.Covering.KazhdanPatterson.KPTameWeightedUnit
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

private theorem compact_unit : HasCompactSupport (kpIntegralUnitFunction : G → ℂ) := by
  have hK : IsCompact (K : Set G) := GeneralLinearGroup.isCompact_integralSubgroup _ _
    (IsNonarchimedeanLocalField.isCompact_closedBall F 1)
  apply HasCompactSupport.of_support_subset_isCompact hK
  intro y hy
  by_contra hn
  exact hy (ite_eq_right hn)

private theorem continuous_unit {T : Subgroup G} {g : G} (ht : T = glCentralizer g) :
    Continuous (fun q : LeftQuotient T => kpIntegralUnitFunction (q.out⁻¹ * g * q.out)) := by
  subst T
  have ho : IsOpen (K : Set G) := GeneralLinearGroup.isOpen_integralSubgroup _ _
    (Valuation.isOpen_integer (v := ValuativeRel.valuation F))
  refine (continuous_kpIntegralOrbitFunction g ho).congr (fun q => ?_)
  exact (congrArg (twistedOrbitFunction (MonoidHom.id G) g kpIntegralUnitFunction)
    (Quotient.out_eq q)).symm

variable [CharZero F]

/-- Absolute convergence of the unweighted unit integral on any semisimple orbit. -/
theorem integrable_semisimple_unit {g : G} (hg : Module.End.IsSemisimple g.val.toLin')
    (ν : Measure (LeftQuotient (glCentralizer g))) [IsFiniteMeasureOnCompacts ν] :
    Integrable (fun q => kpIntegralUnitFunction (q.out⁻¹ * g * q.out)) ν := by
  apply (continuous_unit rfl).integrable_of_hasCompactSupport
  have : T2Space (LeftQuotient (twistedCentralizer (MonoidHom.id G) g)) :=
    (kpClosedEmbedding_semisimpleOrbit g hg).isEmbedding.t2Space
  apply HasCompactSupport.of_support_subset_isCompact
    ((kpClosedEmbedding_semisimpleOrbit g hg).isCompact_preimage compact_unit)
  intro q hq
  have he : q.out⁻¹ * g * q.out = twistedOrbitFunction (MonoidHom.id G) g id q :=
    congrArg (twistedOrbitFunction (MonoidHom.id G) g id) (Quotient.out_eq q)
  exact Set.mem_preimage.mpr (he ▸ subset_tsupport kpIntegralUnitFunction hq)

/-- The linear weighted unit with the factor omitting equal eigenvalue pairs. -/
def reducedWeightedUnit (g : G) (w : G → ℂ) (y : G) : ℂ :=
  reducedNormalization g * (kpIntegralUnitFunction (y⁻¹ * g * y) * w y)

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [CharZero F] in
private theorem conjugate_out {T : Subgroup G} {g : G} (ht : T = glCentralizer g) (y : G) :
    let v := (leftQuotientMap T y).out
    v⁻¹ * g * v = y⁻¹ * g * y := by
  subst T
  exact congrArg (twistedOrbitFunction (MonoidHom.id G) g id)
    (Quotient.out_eq (leftQuotientMap (glCentralizer g) y))


/-- The unit on a root is supported over the unit on its power. -/
theorem Separated.integrable_reducedWeightedUnit {x : B.Levi F} (hs : Separated B x)
    {w : G → ℂ} (hw : IsLeviWeight B w) {g : G} (hp : g ^ n = ι x)
    {T : Subgroup G} (ht : T = glCentralizer (ι x)) (hg : T = glCentralizer g)
    (ν : Measure (LeftQuotient T))
    (hi : Integrable (fun q => kpIntegralUnitFunction (q.out⁻¹ * ι x * q.out)) ν) :
    Integrable (fun q => reducedWeightedUnit g w q.out) ν := by
  subst T
  have h := hs.integrable_weighted B hw compact_unit ν hi
  apply Integrable.const_mul
  refine h.mono ((continuous_unit hg).mul
    (hw.continuous_quotient B (hs.centralizer_le B))).aestronglyMeasurable ?_
  filter_upwards with q
  by_cases hu : q.out⁻¹ * g * q.out ∈ K
  · have ht' := (K).pow_mem hu n
    rw [conj_pow', hp] at ht'
    simp only [kpIntegralUnitFunction, ite_eq_left hu, ite_eq_left ht', le_refl]
  · simp [kpIntegralUnitFunction, hu]
variable (hnF : (n : F) ≠ 0) (κ : CentralTwoCocycle (GeneralLinear (r+1) F) (rootsOfUnity n F))
  (H : Fˣ →* Fˣ →* rootsOfUnity n F)
local notation "τ" => CentralTwoCocycle.pointwiseMul κ (determinantTwist (r := r+1) H c)
variable (D : LocalSplitData (projection (κ.pointwiseMul (determinantTwist (r := r+1) H c))))
  (ε : rootsOfUnity n F →* ℂˣ)

/-- The covering weighted unit at the star lift, with reduced normalization at its projection. -/
def reducedWeightedCoveredUnit (g : G) (w : G → ℂ) (y : G) : ℂ :=
  reducedNormalization (g ^ n) *
    (kpCoveredIntegralUnitFunction τ D ε (kpTwistedStarMap hnF κ H c (y⁻¹ * g * y)) * w y)

variable [NeZero n]

/-- The same quotient can be used to evaluate every integrand. -/
theorem Separated.units_out (hζ : (primitiveRoots n F).Nonempty)
    (h1 : KPMezoAssumptionOne n (r+1) c) {x : B.Levi F} (hs : Separated B (x ^ n))
    (hx : KPPrimaryLevi B x) {w : G → ℂ} (hw : IsLeviWeight B w) (y : G) :
    let v := (leftQuotientMap (glCentralizer ((ι x) ^ n)) y).out
    (∀ a : I → rootsOfUnity n F, reducedWeightedUnit (ι (translate B x a)) w v =
      reducedWeightedUnit (ι (translate B x a)) w y) ∧
    reducedWeightedCoveredUnit hnF κ H D ε (ι x) w v =
      reducedWeightedCoveredUnit hnF κ H D ε (ι x) w y := by
  have ht := hs.centralizer_le B
  have hc := hs.centralizer_pow B hζ h1 hx
  rw [map_pow] at ht hc
  dsimp only [reducedWeightedUnit, reducedWeightedCoveredUnit]
  rw [hw.out_eq B ht y, conjugate_out hc y]
  refine ⟨fun a => ?_, rfl⟩
  rw [conjugate_out (hs.centralizer_translate B hζ h1 hx a) y]

/-- With an integrable unweighted unit at the power, the normalized integrals
converge absolutely and the relative scalar sum on the linear side matches
the covering integral. -/
theorem Separated.unit_comparison (hD : D.base.toSubgroup = K) (ho : Odd n)
    (hn : n.Coprime (residueChar F)) (hζ : (primitiveRoots n F).Nonempty)
    (h1 : KPMezoAssumptionOne n (r+1) c) {x : B.Levi F} (hs : Separated B (x ^ n))
    (hx : KPPrimaryLevi B x) (i : I) {w : G → ℂ} (hw : IsLeviWeight B w)
    (ν : Measure (LeftQuotient (glCentralizer ((ι x) ^ n))))
    (hi : Integrable (fun q => kpIntegralUnitFunction (q.out⁻¹ * (ι x) ^ n * q.out)) ν) :
    let f := fun (b : relativeRoots B i n F) (q : LeftQuotient (glCentralizer ((ι x) ^ n))) =>
      reducedWeightedUnit (ι (translate B x b.val)) w q.out
    let g := fun q : LeftQuotient (glCentralizer ((ι x) ^ n)) =>
      reducedWeightedCoveredUnit hnF κ H D ε (ι x) w q.out
    (∀ b, Integrable (f b) ν) ∧ Integrable g ν ∧
      HasSum (fun b => ∫ q, f b q ∂ν) (∫ q, g q ∂ν) := by
  intro f g
  obtain ⟨he, heq⟩ := tame_integral_transfer B hnF κ H D ε hD ho hn hζ h1 hx i
    (isTameNormalization_reduced hn) hw ν (fun q => q.out)
  have hf (b) : Integrable (f b) ν := by
    exact hs.integrable_reducedWeightedUnit B hw
      ((translated_pow B x b.val).trans (map_pow (ι) x n).symm)
      (by rw [map_pow]) (hs.centralizer_translate B hζ h1 hx b.val) ν (by rw [map_pow]; exact hi)
  exact ⟨hf, he.mp hf, heq⟩

/-- Semisimplicity suffices for the comparison for any measure finite on compact sets. -/
theorem Separated.semisimple_unit_comparison (hD : D.base.toSubgroup = K) (ho : Odd n)
    (hn : n.Coprime (residueChar F)) (hζ : (primitiveRoots n F).Nonempty)
    (h1 : KPMezoAssumptionOne n (r+1) c) {x : B.Levi F} (hs : Separated B (x ^ n))
    (hx : KPPrimaryLevi B x) (i : I) {w : G → ℂ} (hw : IsLeviWeight B w)
    (hg : Module.End.IsSemisimple ((ι x) ^ n).val.toLin')
    (ν : Measure (LeftQuotient (glCentralizer ((ι x) ^ n)))) [IsFiniteMeasureOnCompacts ν] :
    let f := fun (b : relativeRoots B i n F) (q : LeftQuotient (glCentralizer ((ι x) ^ n))) =>
      reducedWeightedUnit (ι (translate B x b.val)) w q.out
    let g := fun q : LeftQuotient (glCentralizer ((ι x) ^ n)) =>
      reducedWeightedCoveredUnit hnF κ H D ε (ι x) w q.out
    (∀ b, Integrable (f b) ν) ∧ Integrable g ν ∧
      HasSum (fun b => ∫ q, f b q ∂ν) (∫ q, g q ∂ν) :=
  hs.unit_comparison B hnF κ H D ε hD ho hn hζ h1 hx i hw ν (integrable_semisimple_unit hg ν)

end Langlands.KazhdanPatterson.KPLeviClass
