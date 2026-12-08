import Langlands.Global.GeneralLinearResidualBlockSwapSectionFiber
import Langlands.Global.Factors.CuspidalPairEisensteinPadicSection
import Langlands.Representation.Shahidi.Characters

/-! # The finite-place fiber in local block-swap coordinates -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Global.CuspidalPairEisenstein.Oneplace

open GeneralLinearResidual MeasureTheory NumberField Shahidi OpenCellExhaustion
open scoped NNReal

universe u

variable {F : Type u} [Field F] [NumberField F] {r t : ℕ}

local notation "N" => (r + t + 2)
local notation "Nv" => (r + 1 + (t + 1))
local notation "Mat" => Matrix (Fin (t + 1)) (Fin (r + 1)) (Adeles F)
local notation "Rect" v:max => Matrix (Fin (t + 1)) (Fin (r + 1)) (FiniteCompletion F v)

/-- The component of `u'(Z) g` at `v`, reindexed to Shahidi's rank. -/
def padicBlockSwapPoint (v : FinitePlace F) (Z : Mat) (g : AdelicGL F N) :
    FiniteLocalGL F Nv v :=
  (GeneralLinear.reindex (R := FiniteCompletion F v) (blockEquiv r t)).symm
    (comp F N v (openCellUnipotent F r t Z * g))

/-- The base point of the block-swap cell, with its component at `v` removed. -/
def padicBlockSwapAway (v : FinitePlace F) (Z : Mat) (g : AdelicGL F N) : AdelicGL F N :=
  let b := openCellWeyl F r t * openCellUnipotent F r t Z * g
  b * adelicAt F N v (comp F N v b)⁻¹

theorem comp_padicBlockSwapAway (v : FinitePlace F) (Z : Mat) (g : AdelicGL F N) :
    comp F N v (padicBlockSwapAway v Z g) = 1 := by
  rw [padicBlockSwapAway, map_mul, comp_adelicAt, mul_inv_cancel]

set_option maxHeartbeats 600000 in
/-- The single-place coordinate varies through `w u'(x) g'_v` in the local group. -/
theorem blockSwapLocalFiber_eq_twisted_blockAt
    (v : FinitePlace F) (Z : Mat) (g : AdelicGL F N) (φ : AdelicGL F N → ℂ) (s : ℂ)
    (x : Rect v) :
    blockSwapLocalFiber v (blockSwapTwistedKernel φ s g) Z x =
      twisted φ s (blockAt F r t v
        (blockWeyl (r + 1) (t + 1) (FiniteCompletion F v) *
          intertwiningUnipotent (r + 1) (t + 1) (FiniteCompletion F v) x *
          padicBlockSwapPoint v Z g) * padicBlockSwapAway v Z g) := by
  apply congrArg (twisted φ s)
  rw [openCellUnipotent_add, openCellUnipotent_localMatrix]
  apply adelic_ext
  · simp only [map_mul, padicBlockSwapAway, blockAt, infinite_adelicAt, one_mul, mul_one]
  · intro w
    by_cases hw : w = v
    · subst w
      simp only [map_mul, comp_padicBlockSwapAway, mul_one, blockAt, comp_adelicAt,
        comp_openCellWeyl, padicBlockSwapPoint, MulEquiv.apply_symm_apply, mul_assoc]
    · simp only [map_mul, padicBlockSwapAway, blockAt, comp_adelicAt_of_ne N hw, mul_one, one_mul]

/-- The determinant correction is constant along the local block-swap cell. -/
theorem determinantTwist_blockSwap (v : FinitePlace F) (s : ℂ) (x : Rect v)
    (y : FiniteLocalGL F Nv v) :
    determinantTwist (r := r) (t := t) v s
      (blockWeyl (r + 1) (t + 1) (FiniteCompletion F v) *
        intertwiningUnipotent (r + 1) (t + 1) (FiniteCompletion F v) x * y) =
      determinantTwist (r := r) (t := t) v s y := by
  let K := CompletionPadic.padicField v
  let w := blockWeyl (r + 1) (t + 1) K.Carrier
  let u := intertwiningUnipotent (r + 1) (t + 1) K.Carrier x
  have hw := (UnramifiedSection.mem_integralGroup_iff K r t w).mp
    (blockWeyl_mem_integralGroup K r t)
  have hw' : K.canonicalTopologicalData.determinantNorm Nv w = 1 :=
    Unramified.SphericalExistence.determinantNorm_eq_one_of_integral
      K K.canonicalTopologicalData w hw.1 hw.2
  have hu := intertwiningUnipotent_mem_upperUnipotent (r + 1) (t + 1) K.Carrier x
  have hdet : GeneralLinear.determinant u = 1 := by
    apply Units.ext
    change u.val.det = 1
    rw [Matrix.det_of_isUpperTriangular hu.1]
    exact Finset.prod_eq_one fun i _ => hu.2 i
  have hu' : K.canonicalTopologicalData.determinantNorm Nv u = 1 := by
    change K.canonicalTopologicalData.normalizedAbsUnits (GeneralLinear.determinant u) = 1
    rw [hdet, map_one]
  change determinantTwist (r := r) (t := t) v s (w * u * y) = _
  rw [map_mul, map_mul, determinantTwist_eq_one_of_norm_eq_one v s hw',
    determinantTwist_eq_one_of_norm_eq_one v s hu', one_mul, one_mul]

section Measures

private local instance (v : FinitePlace F) : MeasurableSpace (FiniteCompletion F v) := borel _
private local instance (v : FinitePlace F) : BorelSpace (FiniteCompletion F v) := ⟨rfl⟩
private local instance (v : FinitePlace F) : SecondCountableTopology (FiniteCompletion F v) :=
  finiteCompletion_secondCountableTopology F v
local instance (v : FinitePlace F) : LocallyCompactSpace (FiniteCompletion F v) :=
  (isCompact_adicCompletionIntegers F v).locallyCompactSpace_of_mem_nhds_of_addGroup
    ((Valued.isOpen_valuationSubring _).mem_nhds (v.adicCompletionIntegers F).zero_mem)

/-- The completion Borel structure is also Borel for the canonical p-adic topology. -/
theorem padicBlockSwapCanonicalBorel (v : FinitePlace F) :
    letI := (CompletionPadic.padicField v).canonicalTopologicalData.topology
    BorelSpace (FiniteCompletion F v) := by
  change @BorelSpace _ (CompletionPadic.padicField v).canonicalTopologicalData.topology _
  rw [← CompletionPadic.completion_topology_eq v]
  infer_instance

/-- An additive Haar measure on the completion matrices is Haar for Shahidi's topology. -/
theorem padicBlockSwapCanonicalHaar (v : FinitePlace F) (μ : Measure (Rect v))
    [μ.IsAddHaarMeasure] :
    letI := (CompletionPadic.padicField v).canonicalTopologicalData.topology
    μ.IsAddHaarMeasure := by
  change @Measure.IsAddHaarMeasure _ _
    (@instTopologicalSpaceMatrix _ _ _ (CompletionPadic.padicField v).canonicalTopologicalData.topology)
    _ μ
  rw [← CompletionPadic.completion_topology_eq v]
  infer_instance

/-- The ratio of the volume-one adelic fiber measure to the Haar measure of the local operator. -/
def padicBlockSwapMeasureRatio (v : FinitePlace F) (μ : Measure (Rect v))
    [μ.IsAddHaarMeasure] : ℝ≥0 :=
  Measure.addHaarScalarFactor (localBlockSwapMeasure r t v) μ

theorem localBlockSwapMeasure_eq_smul (v : FinitePlace F) (μ : Measure (Rect v))
    [μ.IsAddHaarMeasure] :
    localBlockSwapMeasure r t v = padicBlockSwapMeasureRatio v μ • μ := by
  let : LocallyCompactSpace (Rect v) :=
    inferInstanceAs (LocallyCompactSpace (Fin (t + 1) → Fin (r + 1) → FiniteCompletion F v))
  exact Measure.isAddLeftInvariant_eq_smul (localBlockSwapMeasure r t v) μ

theorem padicBlockSwapMeasureRatio_pos (v : FinitePlace F) (μ : Measure (Rect v))
    [μ.IsAddHaarMeasure] :
    0 < padicBlockSwapMeasureRatio v μ :=
  Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure _ _

end Measures

end Langlands.Global.CuspidalPairEisenstein.Oneplace
