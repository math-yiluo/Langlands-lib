import Langlands.Stabilization.Global.HeckeLocalNonzero
import Langlands.Global.AdelicGroupPolish
import Langlands.Analysis.TraceClassIdealProof
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-! # From global Hecke nonvanishing to nonvanishing at one place -/

noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Classical
open Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.Archimedean Langlands.Analysis

namespace Langlands.Stabilization.Global

universe z

set_option maxHeartbeats 900000 in
theorem heckeLocalNonzero : HeckeLocalNonzeroStatement.{z} := by
  intro hglobal F _ _ G _ _ D σ S P v M R hz hs hnt
  by_contra! hzero
  let J := awayKernel F G {v}
  let : SecondCountableTopology J :=
    TopologicalSpace.secondCountableTopology_induced _ (AdelicGroupPoints F G) (fun b : J => b.val)
  let : LocallyCompactSpace J := (isClosed_awayKernel F G {v}).locallyCompactSpace
  let : SecondCountableTopology (PlaceGroupPoints F G v) :=
    (isClosedEmbedding_ofPlace F G v).isEmbedding.secondCountableTopology
  let : LocallyCompactSpace (PlaceGroupPoints F G v) :=
    (isClosedEmbedding_ofPlace F G v).locallyCompactSpace
  have hJ (g : AdelicGroupPoints F G) : g ∈ J ↔ atPlace F G v g = 1 := by
    simp only [J, mem_awayKernel, Finset.mem_singleton, forall_eq]
  have hc (a) (b : J) : Commute (ofPlace F G v a) b.val := by
    change _ * _ = _ * _
    apply ext_atPlace F G
    intro t
    simp only [map_mul]
    by_cases ht : t = v
    · subst t
      rw [(hJ _).mp b.property, mul_one, one_mul]
    · rw [atPlace_ofPlace_of_ne F G v t ht, one_mul, mul_one]
  let e := splitMulHomeomorph (atPlace F G v) (ofPlaceContinuous F G v) J
    (atPlace_ofPlace_same F G v) hJ hc
  let := M.measurable
  let := M.borel
  let := M.haar
  let := borel J
  let : BorelSpace J := ⟨rfl⟩
  let := borel (AdelicGroupPoints F G)
  let : BorelSpace (AdelicGroupPoints F G) := ⟨rfl⟩
  let ν := (Measure.haar : Measure J)
  let N : HaarData (AdelicGroupPoints F G) := { vol := (M.vol.prod ν).map e }
  have he : MeasurePreserving e (M.vol.prod ν) N.vol := ⟨e.continuous.measurable, rfl⟩
  let π := R.π.comp (atPlace F G v).toMonoidHom
  have hπ : IsContinuousRepresentation π :=
    R.continuous.comp (((atPlace F G v).continuous.comp continuous_fst).prodMk continuous_snd)
  have hi (f : D.symmetric σ) (u : R.V) :
      Integrable (fun g => f.val g • π g u) N.vol := by
    have ho : Continuous fun g => π g u := hπ.comp (continuous_id.prodMk continuous_const)
    apply (f.property.1.1.1.smul ho).integrable_of_hasCompactSupport
    apply HasCompactSupport.smul_right
    obtain ⟨C,hC,h⟩ := f.property.1.2.1
    apply HasCompactSupport.of_support_subset_isCompact hC
    intro x hx
    obtain ⟨y,hy,z,rfl⟩ := h x hx
    have h1 : z.val = 1 := Subgroup.mem_bot.mp (hz.le z.property)
    rwa [h1, mul_one]
  have h0 (f : D.symmetric σ) (u : R.V) :
      (∫ g, f.val g • π g u ∂N.vol) = 0 := by
    rw [← he.integral_comp e.toHomeomorph.isClosedEmbedding.measurableEmbedding
      (fun g => f.val g • π g u), integral_prod_symm (fun t => f.val (e t) • π (e t) u)
        (he.integrable_comp_of_integrable (hi f u))]
    have hy (y : J) : (∫ a, f.val (e (a,y)) • π (e (a,y)) u ∂M.vol) = 0 := by
      let p : D.localTests σ v := ⟨fun a => f.val (ofPlace F G v a * y.val),
        Submodule.subset_span ⟨f,y,rfl⟩⟩
      have hproj (a) : π (e (a,y)) = R.π a := by
        change R.π (atPlace F G v (ofPlace F G v a * y.val)) = _
        rw [map_mul, atPlace_ofPlace_same, (hJ _).mp y.property, mul_one]
      simp_rw [hproj]
      change (∫ a, p.val a • R.π a u ∂M.vol) = 0
      rw [← R.integrated p u, hzero p]
      rfl
    simp only [hy, integral_zero]
  let T : TestAction N (D.symmetric σ) :=
    { V := R.V
      π := π
      continuous := hπ
      act := fun _ => 0
      integrable := hi
      integrated := fun f u => (h0 f u).symm
      traceClass := fun _ => OperatorIdeals.isTraceClass_zero }
  obtain ⟨f,hf⟩ := hglobal P T hz hs hnt
  exact hf rfl

end Langlands.Stabilization.Global
