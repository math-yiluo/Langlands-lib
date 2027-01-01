import Langlands.Stabilization.Ordinary.Spectral.HeightFibreTrace
import Langlands.TraceFormula.IsotypicHeckeFactorization

/-! Comparing lifts of a projected test by weights on the joint heights. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 260000
set_option maxRecDepth 6600

open AlgebraicGeometry CategoryTheory MeasureTheory Langlands.GroupScheme Langlands.Global
open Langlands.TraceFormula.Ordinary Langlands.Analysis.OperatorIdeals Langlands.FiniteVectors
open scoped CategoryTheory.MonObj Classical CompactlySupported

namespace Langlands.Stabilization.Ordinary.Spectral.LocalHeightProduct

open KernelRank CentralDatum.Level
open private countable from Langlands.Stabilization.Ordinary.Spectral.LocalHeightProduct
attribute [local instance] countable Measures.haar Measures.haarZ Measures.rightZ secondCountableDomain
  finite_fibre

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine G.X.left] {A : CentralDatum F G} (L : A.Level)

/-- A continuous weight depending only on joint height modulo the heights
of the level centre. -/
structure HeightWeight where
  value : C(L.Domain, ℂ)
  fibre : ∀ g h, joint L g = joint L h → value g = value h
  central : ∀ (z : L.centre) g, value (z.val * g) = value g

namespace HeightWeight

variable {L} (w : HeightWeight L)

def test (f : C_c(L.Domain, ℂ)) : C_c(L.Domain, ℂ) :=
  ⟨⟨fun g => w.value g * f g, w.value.continuous.mul f.continuous⟩, f.hasCompactSupport.mul_left⟩

variable [LocallyOfFiniteType G.X.hom] (m : L.Measures)

theorem project (f : C_c(L.Domain, ℂ)) (g : L.Domain) :
    CentralLift.project m.dz L.character (w.test f) g =
      w.value g * CentralLift.project m.dz L.character f g := by
  unfold CentralLift.project
  rw [← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun z => by
    change (w.value (z.val * g) * f (z.val * g)) * _ = _
    rw [w.central,mul_assoc])

variable {Q : ∀ v : L.V, Factors (PlaceGroupPoints F G v.val)}

omit [LocallyOfFiniteType G.X.hom] in
theorem finite (f : C_c(L.Domain, ℂ)) (hf : IsFiniteVector (left (Factors.subgroup Q)) (f : L.Domain → ℂ)) :
    IsFiniteVector (left (Factors.subgroup Q)) (w.test f : L.Domain → ℂ) := by
  let T : (left (Factors.subgroup Q)).IntertwiningMap (left (Factors.subgroup Q)) :=
    { toFun := fun b g => w.value g * b g
      map_add' := fun b c => funext fun g => mul_add _ _ _
      map_smul' := fun r b => funext fun g => mul_left_comm (w.value g) r (b g)
      isIntertwining' := by
        intro k
        have hk : joint L k.val = 1 := funext fun v =>
          compact_le L v (Q v).H (Q v).compact (k.property v)
        refine LinearMap.ext fun b => funext fun g => ?_
        change w.value g * b (k.val⁻¹ * g) = w.value (k.val⁻¹ * g) * b (k.val⁻¹ * g)
        rw [w.fibre (k.val⁻¹ * g) g (by rw [map_mul,map_inv,hk,inv_one,one_mul])] }
  exact hf.map T

variable (dy : ∀ v, Measure (localKernel L v)) [∀ v, (dy v).IsHaarMeasure]

theorem trace (π : L.Unitary.{0}) (f : C_c(L.Domain, ℂ)) (g : L.Domain) :
    fibreTrace L dy π (w.test f) g = w.value g * fibreTrace L dy π f g := by
  have he : π.val.model.integrated (fibreMeasure L dy g) (w.test f) =
      w.value g • π.val.model.integrated (fibreMeasure L dy g) f := by
    ext v : 1
    rw [smul_apply,UnitaryModel.integrated_apply,
      UnitaryModel.integrated_apply,← integral_smul]
    apply integral_congr_ae
    have hm := (closed_translate L g).measurableEmbedding
    filter_upwards [ae_map_mem_range hm.measurableSet_range
      («μ» := Measure.pi dy) hm.measurable.aemeasurable] with h hh
    obtain ⟨y,rfl⟩ := hh
    have hv : joint L (translate L g y) = joint L g := by
      rw [translate,map_mul,show joint L (coordinates L y).val = 1 from
        (coordinates L y).property,mul_one]
    change (w.value (translate L g y) * f (translate L g y)) • _ = _
    rw [w.fibre _ _ hv,mul_smul]
  exact (congrArg operatorTrace he).trans (Langlands.TraceFormula.operatorTrace_smul_any _ _)

variable {m} (R : Factors.Realization m Q) [MeasurableSpace (Base L)]
    {ν : Measure (Base L)} [SFinite ν] (s : Base L → L.Domain)
    (hp : MeasurePreserving (fibres L dy s).point (ν.prod (Measure.pi dy)) m.dg)

include R hp in
theorem disintegration (π : L.Unitary.{0}) (f : C_c(L.Domain, ℂ))
    (hf : IsFiniteVector (left (Factors.subgroup Q)) (f : L.Domain → ℂ)) :
    Integrable (fun x => w.value (s x) * fibreTrace L dy π f (s x)) ν ∧
    (∫ x, w.value (s x) * fibreTrace L dy π f (s x) ∂ν) =
      operatorTrace (π.val.integratedLinear m.dg (w.test f)) := by
  simpa only [w.trace] using disintegrate dy R s hp π (w.test f) (w.finite f hf)

include R hp in
/-- The height integrals agree for any two left compact-finite lifts of the
same centrally projected function. -/
theorem integral_congr (π : L.Unitary.{0}) (f g : C_c(L.Domain, ℂ))
    (hf : IsFiniteVector (left (Factors.subgroup Q)) (f : L.Domain → ℂ))
    (hg : IsFiniteVector (left (Factors.subgroup Q)) (g : L.Domain → ℂ))
    (he : CentralLift.project m.dz L.character f = CentralLift.project m.dz L.character g) :
    (∫ x, w.value (s x) * fibreTrace L dy π f (s x) ∂ν) =
      ∫ x, w.value (s x) * fibreTrace L dy π g (s x) ∂ν := by
  have := m.lc
  let := m.quot
  rw [(w.disintegration dy R s hp π f hf).2,(w.disintegration dy R s hp π g hg).2]
  apply congrArg operatorTrace
  apply π.val.integrated_eq_of_project_eq m.dg m.dz L.character L.centre_le π.property m.compat
  funext y
  rw [w.project,w.project,he]

end HeightWeight
end Langlands.Stabilization.Ordinary.Spectral.LocalHeightProduct

#check Langlands.Stabilization.Ordinary.Spectral.LocalHeightProduct.HeightWeight
