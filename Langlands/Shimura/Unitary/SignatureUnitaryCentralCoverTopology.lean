import Langlands.Shimura.Unitary.SignatureDetOneTopology
import Mathlib.MeasureTheory.Function.LpSeminorm.Prod
import Mathlib.MeasureTheory.Group.Circle
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.Topology.Maps.OpenQuotient
import Mathlib.Topology.Maps.Proper.Basic

/-!
# Topology and measure of the scalar central cover
-/

noncomputable section

namespace Langlands.Shimura

open MeasureTheory Topology
open scoped ENNReal

variable {n : ℕ} (r : ℕ)

local notation "U" => signatureUnitary n r
local notation "S" => signatureDetOne n r

theorem continuous_signatureCircleScalar : Continuous (signatureCircleScalar n r) := by
  have h (z : Circle) : signatureCircleScalar n r z = signatureCircleDiagonal r (fun _ => z) :=
    (signatureCircleDiagonal_const r z).symm
  change Continuous (fun z : Circle => signatureCircleScalar n r z)
  simp only [h]
  exact (continuous_signatureCircleDiagonal r).comp (continuous_pi fun _ => continuous_id)

theorem continuous_signatureUnitaryCentralCover : Continuous (signatureUnitaryCentralCover n r) :=
  ((continuous_signatureCircleScalar r).comp continuous_fst).mul
    (continuous_subtype_val.comp continuous_snd)

/-- Pairs of a circle element and a unitary matrix whose determinant equals
the `n`th power of the circle element. -/
def signatureDeterminantRootLocus : Set (Circle × U) :=
  {p | p.1 ^ n = signatureDeterminant n r p.2}

theorem isClosed_signatureDeterminantRootLocus :
    IsClosed (signatureDeterminantRootLocus (n := n) r) :=
  isClosed_eq (continuous_fst.pow n) ((continuous_signatureDeterminant r).comp continuous_snd)

private theorem mem_signatureDeterminantRootLocus (z : Circle) (g : S) :
    (z, signatureUnitaryCentralCover n r (z, g)) ∈ signatureDeterminantRootLocus r := by
  have hg : signatureDeterminant n r g.val = 1 := g.property
  change z ^ n = signatureDeterminant n r (signatureCircleScalar n r z * g.val)
  rw [map_mul, signatureDeterminant_circleScalar, hg, mul_one]

private theorem inv_scalar_mul_mem_signatureDetOne (p : signatureDeterminantRootLocus (n := n) r) :
    (signatureCircleScalar n r p.val.1)⁻¹ * p.val.2 ∈ S := by
  have hp : p.val.1 ^ n = signatureDeterminant n r p.val.2 := p.property
  rw [MonoidHom.mem_ker, map_mul, map_inv, signatureDeterminant_circleScalar, hp,
    inv_mul_cancel]

/-- The scalar cover factors through the determinant-root locus by retaining
the circle coordinate. This gives a homeomorphism onto the locus. -/
def signatureUnitaryCentralCoverGraph :
    Circle × S ≃ₜ signatureDeterminantRootLocus (n := n) r where
  toFun p := ⟨(p.1, signatureUnitaryCentralCover n r p),
    mem_signatureDeterminantRootLocus r p.1 p.2⟩
  invFun p := (p.val.1, ⟨(signatureCircleScalar n r p.val.1)⁻¹ * p.val.2,
    inv_scalar_mul_mem_signatureDetOne r p⟩)
  left_inv p := Prod.ext rfl (Subtype.ext (inv_mul_cancel_left _ p.2.val))
  right_inv p := Subtype.ext (Prod.ext rfl (mul_inv_cancel_left _ p.val.2))
  continuous_toFun :=
    (continuous_fst.prodMk (continuous_signatureUnitaryCentralCover r)).subtype_mk _
  continuous_invFun :=
    (continuous_fst.comp continuous_subtype_val).prodMk
      ((((continuous_signatureCircleScalar r).comp
        (continuous_fst.comp continuous_subtype_val)).inv.mul
        (continuous_snd.comp continuous_subtype_val)).subtype_mk _)

/-- The scalar cover is proper. Its domain is the closed locus of pairs
consisting of a matrix and a circle root of its determinant. -/
theorem isProperMap_signatureUnitaryCentralCover :
    IsProperMap (signatureUnitaryCentralCover n r) :=
  isProperMap_snd_of_compactSpace.comp
    ((Topology.IsClosedEmbedding.subtypeVal
      (isClosed_signatureDeterminantRootLocus (n := n) r)).isProperMap.comp
      (signatureUnitaryCentralCoverGraph r).isProperMap)

/-- In positive dimension the scalar cover is a topological quotient. -/
theorem isQuotientMap_signatureUnitaryCentralCover (hn : 0 < n) :
    IsQuotientMap (signatureUnitaryCentralCover n r) :=
  (isProperMap_signatureUnitaryCentralCover r).isClosedMap.isQuotientMap
    (continuous_signatureUnitaryCentralCover r) (signatureUnitaryCentralCover_surjective n r hn)

/-- The scalar cover sends open sets to open sets. -/
theorem isOpenQuotientMap_signatureUnitaryCentralCover (hn : 0 < n) :
    IsOpenQuotientMap (signatureUnitaryCentralCover n r) := by
  let F := signatureUnitaryCentralCover n r
  have hQ : IsQuotientMap F := isQuotientMap_signatureUnitaryCentralCover r hn
  refine ⟨hQ.surjective, hQ.continuous, fun V hV => hQ.isOpen_preimage.mp ?_⟩
  have hPreimage : F ⁻¹' (F '' V) = ⋃ c : F.ker, ((c.val * ·) '' V) := by
    ext p
    constructor
    · rintro ⟨x, hx, hxp⟩
      let c : F.ker := ⟨p * x⁻¹, by
        rw [MonoidHom.mem_ker, map_mul, map_inv, hxp, mul_inv_cancel]⟩
      exact Set.mem_iUnion.mpr ⟨c, x, hx, inv_mul_cancel_right _ _⟩
    · intro hp
      obtain ⟨c, x, hx, rfl⟩ := Set.mem_iUnion.mp hp
      exact ⟨x, hx, by rw [map_mul, MonoidHom.mem_ker.mp c.property, one_mul]⟩
  rw [hPreimage]
  exact isOpen_iUnion fun c => isOpenMap_mul_left c.val _ hV

section Measure

variable [mU : MeasurableSpace ↥(signatureUnitary n r)] [BorelSpace ↥(signatureUnitary n r)]
variable [mS : MeasurableSpace ↥(signatureDetOne n r)] [BorelSpace ↥(signatureDetOne n r)]

include mU mS

/-- Haar measure pushes forward to Haar measure under the scalar cover. -/
theorem isHaarMeasure_map_signatureUnitaryCentralCover (hn : 0 < n) (μ : Measure (Circle × S))
    [μ.IsHaarMeasure] : (Measure.map (signatureUnitaryCentralCover n r) μ).IsHaarMeasure := by
  have hp := isProperMap_signatureUnitaryCentralCover (n := n) r
  refine Measure.isHaarMeasure_map μ (signatureUnitaryCentralCover n r) hp.continuous
    (signatureUnitaryCentralCover_surjective n r hn) ?_
  refine Filter.hasBasis_cocompact.tendsto_right_iff.mpr fun K hK => ?_
  exact (hp.isCompact_preimage hK).compl_mem_cocompact

/-- When the norm of a continuous function is invariant under the scalar
circle, its `L^p` condition for the pushed-forward measure is the one on the
determinant-one group. The circle measure is normalized to mass one. -/
theorem signatureUnitaryCentralCover_memLp_iff {p : ℝ≥0∞}
    (ν : Measure Circle) [IsProbabilityMeasure ν] (μ : Measure S) [SFinite μ]
    {f : U → ℂ} (hf : Continuous f)
    (hnorm : ∀ (z : Circle) (g : S), ‖f (signatureCircleScalar n r z * g.val)‖ = ‖f g.val‖) :
    MemLp f p (Measure.map (signatureUnitaryCentralCover n r) (ν.prod μ)) ↔
      MemLp (fun g : S => f g.val) p μ := by
  have hF := continuous_signatureUnitaryCentralCover (n := n) r
  have hS : Continuous (fun g : S => f g.val) := hf.comp continuous_subtype_val
  calc
    _ ↔ MemLp (f ∘ signatureUnitaryCentralCover n r) p (ν.prod μ) :=
      memLp_map_measure_iff hf.aestronglyMeasurable hF.measurable.aemeasurable
    _ ↔ MemLp ((fun g : S => f g.val) ∘ Prod.snd) p (ν.prod μ) :=
      memLp_congr_norm (hf.comp hF).aestronglyMeasurable (hS.comp continuous_snd).aestronglyMeasurable
        (Filter.Eventually.of_forall fun x => hnorm x.1 x.2)
    _ ↔ _ := by
      have h := memLp_map_measure_iff (p := p) hS.aestronglyMeasurable
        (measurable_snd.aemeasurable (μ := ν.prod μ))
      rw [(measurePreserving_snd (μ := ν) (ν := μ)).map_eq] at h
      exact h.symm

end Measure

end Langlands.Shimura
