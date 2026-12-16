import Langlands.Covering.KazhdanPatterson.KPSeparatedCentralizer
import Langlands.Covering.KazhdanPatterson.KPTameWeightedUnit
import Langlands.TraceFormula.TwistedOrbitClosedEmbedding
import Langlands.BaseChange.CyclicInductionRegularDensity

/-! # Bounds on Levi weights for separated elements -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace Langlands.KazhdanPatterson

open BaseChange TraceFormula QuotientIntegration MeasureTheory
open GeneralLinear (BlockShape)
open _root_.Algebra _root_.Polynomial _root_.Topology
open GeneralLinearGroup (integralSubgroup)
open scoped Classical

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] glMeasurableSpace glBorelSpace leftQuotient_borelSpace
  LocalFieldTopology.t2Space LocalFieldTopology.generalLinear_t2Space
  LocalFieldTopology.generalLinear_locallyCompactSpace LocalFieldTopology.generalLinear_secondCountableTopology

variable {r : ℕ} {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
local notation "G" => GeneralLinear (r+1) F
local notation "M" => Matrix (Fin (r+1)) (Fin (r+1)) F

section Jordan
variable [CharZero F]

theorem kpClosedEmbedding_semisimpleOrbit (s : G) (hs : Module.End.IsSemisimple s.val.toLin') :
    IsClosedEmbedding (twistedOrbitFunction (MonoidHom.id G) s id) := by
  have hP : (minpoly F s.val).Separable := PerfectField.separable_iff_squarefree.mpr
    (by simpa only [Matrix.minpoly_toLin'] using hs.minpoly_squarefree)
  exact isClosedEmbedding_twistedOrbitFunction_id (MonoidHom.id G) continuous_id s
    (isClosed_range_unitConj_of_separable (isOpen_range_matrixUnits F F (r+1))
      s _ hP (minpoly.aeval F s.val))

/-- A compact set in the group controls the semisimple conjugacy coordinates
of the intersection of a fixed orbit with that set. -/
def kpSemisimpleWindow (g : G) (S : Set G) : Set (LeftQuotient (glCentralizer (kpSemisimplePart g))) :=
  leftQuotientMap (glCentralizer (kpSemisimplePart g)) '' {y : G | y⁻¹ * g * y ∈ S}

theorem kpSemisimpleWindow_isCompact_closure (g : G) {S : Set G} (hS : IsCompact S) :
    IsCompact (closure (kpSemisimpleWindow g S)) := by
  let s := kpSemisimplePart g
  have hs : Module.End.IsSemisimple s.val.toLin' := matrixSemisimplePart_isSemisimple g.val
  have hp := matrixSemisimplePart_mem_adjoin g.val
  rw [adjoin_singleton_eq_range_aeval] at hp
  obtain ⟨P, hP⟩ := hp
  change aeval g.val P = s.val at hP
  let U := (fun a : G => aeval a.val P) '' S ∩ {A : M | A.det = s.val.det}
  have hU : IsCompact U := by
    exact (hS.image (P.continuous_aeval.comp Units.continuous_val)).inter_right
      (isClosed_eq continuous_id.matrix_det continuous_const)
  have hsub : U ⊆ Set.range (Units.val : G → M) := by
    intro A hA
    have hd : A.det = s.val.det := hA.2
    have hu : IsUnit A := (Matrix.isUnit_iff_isUnit_det A).mpr
      (hd.symm ▸ (Matrix.isUnit_iff_isUnit_det s.val).mp s.isUnit)
    exact ⟨hu.unit, hu.unit_spec⟩
  have hV := ((isEmbedding_generalLinear_val (E := F) (r+1)).isInducing.isCompact_preimage_iff hsub).mpr hU
  have hC := (kpClosedEmbedding_semisimpleOrbit s hs).isCompact_preimage hV
  have : T2Space (LeftQuotient (glCentralizer s)) :=
    (kpClosedEmbedding_semisimpleOrbit s hs).isEmbedding.t2Space
  refine hC.of_isClosed_subset isClosed_closure (closure_minimal ?_ hC.isClosed)
  rintro _ ⟨y, hy, rfl⟩
  change (y⁻¹ * s * y).val ∈ U
  refine ⟨⟨y⁻¹ * g * y, hy, ?_⟩, ?_⟩
  · simp only [Units.val_mul, aeval_unit_conj P g.val y, hP]
  · change (y⁻¹ * s * y).val.det = s.val.det
    rw [Units.val_mul, Units.val_mul, Matrix.det_mul, Matrix.det_mul, mul_comm _ s.val.det,
      mul_assoc, ← Matrix.det_mul, Units.inv_mul, Matrix.det_one, mul_one]

end Jordan

namespace KPLeviClass
variable (B : BlockShape (r+1))
local notation "ι" => B.leviEmbedding F
local notation "K" => integralSubgroup (Fin (r+1)) (FML.ringOfIntegers F)

theorem IsLeviWeight.continuous {w : G → ℂ} (hw : IsLeviWeight B w) : Continuous w := by
  have ho : IsOpen (K : Set G) := GeneralLinearGroup.isOpen_integralSubgroup _ _
    (Valuation.isOpen_integer (v := ValuativeRel.valuation F))
  have hc : Continuous (fun y : G => w y⁻¹) := by
    apply continuous_of_openSubgroup_leftInvariant ho
    intro k hk y
    rw [mul_inv_rev, hw.1.1 _ _ ((K).inv_mem hk)]
  simpa only [Function.comp_def, inv_inv] using hc.comp continuous_inv

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
theorem IsLeviWeight.out_eq {w : G → ℂ} (hw : IsLeviWeight B w)
    {Z : Subgroup G} (hZ : Z ≤ B.leviSubgroup F) (y : G) : w (leftQuotientMap Z y).out = w y := by
  let v := (leftQuotientMap Z y).out
  have hy : y * v⁻¹ ∈ Z := leftQuotient_mk_out_eq Z y
  obtain ⟨l, hl⟩ := hZ hy
  simpa only [hl, inv_mul_cancel_right] using (hw.2 l v).symm

theorem IsLeviWeight.continuous_quotient {w : G → ℂ} (hw : IsLeviWeight B w)
    {Z : Subgroup G} (hZ : Z ≤ B.leviSubgroup F) :
    Continuous (fun q : LeftQuotient Z => w q.out) := by
  rw [(leftQuotient_isOpenQuotientMap Z).isQuotientMap.continuous_iff]
  exact (hw.continuous B).congr (fun y => (hw.out_eq B hZ y).symm)

variable [CharZero F]

/-- Separation ensures that the weight factors through the semisimple orbit. -/
theorem Separated.weight_bound {x : B.Levi F} (hs : Separated B x) {w : G → ℂ}
    (hw : IsLeviWeight B w) {S : Set G} (hS : IsCompact S) :
    ∃ C : ℝ, ∀ y : G, y⁻¹ * ι x * y ∈ S → ‖w y‖ ≤ C := by
  let Z := glCentralizer (kpSemisimplePart (ι x))
  have hZ : Z ≤ B.leviSubgroup F := by
    unfold Z
    rw [kpSemisimplePart_levi, glCentralizer_eq_centralizer]
    exact fun g hg => hs g (Subgroup.mem_centralizer_singleton_iff.mp hg)
  obtain ⟨C, hC⟩ := (kpSemisimpleWindow_isCompact_closure (ι x) hS).exists_bound_of_continuousOn
    (hw.continuous_quotient B hZ).continuousOn
  refine ⟨C, fun y hy => ?_⟩
  rw [← hw.out_eq B hZ y]
  exact hC _ (subset_closure ⟨y, hy, rfl⟩)

/-- On a separated orbit, absolute integrability for a compactly supported
function implies absolute integrability with the weight. -/
theorem Separated.integrable_weighted {x : B.Levi F} (hs : Separated B x)
    {w : G → ℂ} (hw : IsLeviWeight B w) {f : G → ℂ} (hf : HasCompactSupport f)
    (ν : Measure (LeftQuotient (glCentralizer (ι x))))
    (hi : Integrable (fun q => f (q.out⁻¹ * ι x * q.out)) ν) :
    Integrable (fun q => f (q.out⁻¹ * ι x * q.out) * w q.out) ν := by
  obtain ⟨C, hC⟩ := hs.weight_bound B hw hf
  refine (hi.norm.mul_const C).mono' (hi.aestronglyMeasurable.mul
    (hw.continuous_quotient B (hs.centralizer_le B)).aestronglyMeasurable) ?_
  filter_upwards with q
  rw [norm_mul]
  by_cases h : f (q.out⁻¹ * ι x * q.out) = 0
  · simp [h]
  exact mul_le_mul_of_nonneg_left (hC _ (subset_tsupport f h)) (norm_nonneg _)

end KPLeviClass
end Langlands.KazhdanPatterson
