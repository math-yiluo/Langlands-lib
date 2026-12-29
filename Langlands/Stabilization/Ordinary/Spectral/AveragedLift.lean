import Langlands.Stabilization.Ordinary.Spectral.CompactReproduction
import Langlands.TraceFormula.Ordinary.DiscreteComponent

/-! Finite compact types for a smooth lift of a projected adelic test. -/

noncomputable section

open AlgebraicGeometry CategoryTheory MeasureTheory
open scoped CategoryTheory.MonObj CompactlySupported Classical
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.TraceFormula.Ordinary
open Langlands.Automorphic.GroupSchemeFunctions

namespace Langlands.Stabilization.Ordinary.Spectral.CompactReproduction

open NormOneDetectionProof CentralFibre

variable {F : Type} [Field F] [NumberField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]

local notation "H" => normOneSubgroup F G
local notation "B" => AdelicGroupPoints F G

/-- Restriction to the norm-one group before imposing compact types. -/
def raw {f : B → ℂ} (hf : IsAdelicTestFunction F G f) : C_c(H, ℂ) :=
  ⟨⟨fun x => f x.val, hf.1.1.comp continuous_subtype_val⟩,
    hf.2.1.comp_isClosedEmbedding (isClosed_normOneSubgroup F G).isClosedEmbedding_subtypeVal⟩

variable (A : CentralDatum F G)

attribute [local instance] CentralDatum.finite CentralDatum.invariant

/-- The archimedean compact group inside the norm-one group. -/
def rotation : A.D.K →* H where
  toFun k := ⟨ofInfinite F G k.val, compactSubgroup_le_normOneSubgroup F G
    (A.D.K.map (ofInfinite F G).toMonoidHom) (A.D.compact.image (ofInfinite F G).continuous)
    ⟨k.val, k.property, rfl⟩⟩
  map_one' := Subtype.ext (map_one (ofInfinite F G))
  map_mul' k l := Subtype.ext (map_mul (ofInfinite F G) k.val l.val)

omit [LocallyOfFiniteType G.X.hom] in
theorem continuous_rotation : Continuous (rotation A) :=
  ((ofInfinite F G).continuous.comp continuous_subtype_val).subtype_mk _

/-- A smooth adelic lift can be replaced by an ordinary test if its projection
has a common finite bound for the two families of compact coefficients. -/
theorem averaged_lift {d : ℕ} (hd : SmoothOfRelativeDimension d G.X.hom)
    {f : B → ℂ} (hf : IsAdelicTestFunction F G f)
    (W : Submodule ℂ (A.D.K → ℂ)) (hw : W.FG)
    (ht : ∀ x : H,
      (fun k => CentralLift.project A.dz A.onKernel (raw hf) ((rotation A k)⁻¹ * x)) ∈ W ∧
      (fun k => CentralLift.project A.dz A.onKernel (raw hf) (x * rotation A k)) ∈ W) :
    ∃ g : A.D.normOne, A.project g = CentralFibre.project A.Z A.dz A.ζ (raw hf) := by
  have : CompactSpace A.D.K := isCompact_iff_compactSpace.mp A.D.compact
  let : MeasurableSpace A.D.K := borel A.D.K
  have : BorelSpace A.D.K := ⟨rfl⟩
  have : SecondCountableTopology A.D.K :=
    TopologicalSpace.Subtype.secondCountableTopology (A.D.K : Set (InfiniteAdelicGroupPoints F G))
  let dk : Measure A.D.K := Measure.haar
  have hz : IsClosed (kernel A.Z : Set H) := A.closed.preimage continuous_subtype_val
  obtain ⟨w, hw', he⟩ := reproduce_projection dk (dense_finiteWeights_infinite F G A.D.K)
    hz A.dz A.onKernel A.continuous_onKernel W hw
  have hr := isAdelicTestFunction_rightCompactKernelAverage dk hd w hf
  have er (x : H) : CentralLift.project A.dz A.onKernel (raw hr) x =
      CentralLift.project A.dz A.onKernel (raw hf) x := by
    have e := he (raw hf) (fun k => x * rotation A k)
      (continuous_const.mul (continuous_rotation A)) (ht x).2
    rw [map_one, mul_one] at e
    refine Eq.trans ?_ e
    unfold CentralLift.project
    apply integral_congr_ae
    filter_upwards with z
    change (∫ k, w k * raw hf (z.val * x * rotation A k) ∂dk) * _ = _
    simp only [mul_assoc]
  let r : C(B, ℂ) := ⟨_, hr.1.1⟩
  have hrK : IsInfiniteSubgroupFiniteFunction F G A.D.K r :=
    isInfiniteSubgroupFiniteFunction_rightCompactKernelAverage dk w ⟨f, hf.1.1⟩
      (finiteDimensional_span_leftTranslates hw')
  have hL : leftCompactKernelAverage dk w r ∈ A.D.ordinary.space :=
    mem_ordinary_space A.D (isAdelicTestFunction_leftCompactKernelAverage dk hd w hr)
      (isInfiniteSubgroupFiniteFunction_leftCompactKernelAverage dk w r hrK)
      (isInfiniteSubgroupFiniteFunction_leftCompactKernelAverage_inv dk w r
        (finiteDimensional_span_leftTranslates hw'))
  refine ⟨A.D.toNormOne ⟨_, hL⟩, ?_⟩
  rw [A.project_apply, project_eq_iff]
  funext x
  have hleft : (fun k => CentralLift.project A.dz A.onKernel (raw hr)
      ((rotation A k)⁻¹ * x)) ∈ W := by
    simp_rw [er]
    exact (ht x).1
  have e := he (raw hr) (fun k => (rotation A k)⁻¹ * x)
    ((continuous_rotation A).inv.mul continuous_const) hleft
  rw [map_one, inv_one, one_mul, er] at e
  refine Eq.trans ?_ e
  unfold CentralLift.project
  apply integral_congr_ae
  filter_upwards with z
  change (∫ k, w k * raw hr ((rotation A k)⁻¹ * (z.val * x)) ∂dk) * (A.onKernel z : ℂ) = _
  congr 1
  apply integral_congr_ae
  filter_upwards with k
  rw [← mul_assoc, Subgroup.mem_center_iff.mp (A.central_kernel z.property), mul_assoc]

end Langlands.Stabilization.Ordinary.Spectral.CompactReproduction
