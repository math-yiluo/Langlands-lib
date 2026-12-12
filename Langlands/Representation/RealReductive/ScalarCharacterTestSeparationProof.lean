import Langlands.Representation.RealReductive.ScalarCharacterTestSeparationStatement
import Langlands.Representation.RealReductive.ScalarCharacterIntegralSeparationProof
import Langlands.Representation.RealReductive.StarMatrixCoefficientSeparationProof
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! # Proof of separation of test functions by scalar infinitesimal characters -/

noncomputable section

namespace Langlands.RealReductive

open MeasureTheory
open scoped InnerProductSpace

set_option autoImplicit false

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

set_option maxHeartbeats 1800000 in
/-- A matrix-coefficient test is a coordinate of an integrated Euclidean-space action. -/
theorem scalarCharacterTestSeparation (R : RealReductiveGroup 𝔸 G)
    [T2Space G] [MeasurableSpace G] [BorelSpace G] [MeasurableSpace (⊤ : Subgroup G)]
    [BorelSpace (⊤ : Subgroup G)] : ScalarCharacterTestSeparationStatement.{u, v, w} R := by
  intro hCenter adj hFaithful μ hμ f hf hComp hScalar
  let : μ.IsHaarMeasure := hμ
  let e : (⊤ : Subgroup G) ≃* G := Subgroup.topEquiv
  have he : Continuous e := continuous_subtype_val
  have hei : Continuous e.symm := continuous_id.subtype_mk _
  let eh : (⊤ : Subgroup G) ≃ₜ G := ⟨e.toEquiv, he, hei⟩
  let em := eh.toMeasurableEquiv
  let μG := μ.map em
  let : μG.IsHaarMeasure := e.isHaarMeasure_map μ he hei
  refine starMatrixCoefficientSeparation.{v, w} G adj hFaithful μG inferInstance
    inferInstance f hf hComp ?_
  intro ι _ _ ρ hρ hStar i j
  let L := Matrix.toEuclideanCLM (𝕜 := ℂ) (n := ι)
  let V : HilbertRepresentation.{v, w} G :=
    { Space := EuclideanSpace ℂ ι
      action := L.toMonoidHom.comp ρ
      continuous_action := by
        apply continuous_induced_rng.mpr
        apply continuous_pi
        intro k
        change Continuous (fun z : G × EuclideanSpace ℂ ι => ∑ l, ρ z.1 k l * z.2 l)
        exact continuous_finsetSum _ fun l _ =>
          ((hρ.matrix_elem k l).comp continuous_fst).mul
            ((PiLp.continuous_apply 2 (fun _ : ι => ℂ) l).comp continuous_snd) }
  have hAdj (g : G) (x y : V.Space) : ⟪V.action (adj g) x, y⟫_ℂ = ⟪x, V.action g y⟫_ℂ := by
    change ⟪L (ρ (adj g)) x, y⟫_ℂ = ⟪x, L (ρ g) y⟫_ℂ
    have hL : L (ρ (adj g)) = (L (ρ g)).adjoint :=
      (congrArg L (hStar g)).trans (map_star L (ρ g))
    exact (congrArg (fun T => ⟪T x, y⟫_ℂ) hL).trans
      (ContinuousLinearMap.adjoint_inner_left (L (ρ g)) y x)
  let x : V.Space := WithLp.toLp 2 (Pi.single j 1)
  let coord : V.Space →L[ℂ] ℂ := PiLp.proj 2 (fun _ : ι => ℂ) i
  have hEval (g : G) : coord (V.action g x) = ρ g i j :=
    congrFun (Matrix.mulVec_single_one (ρ g) j) i
  have hJoint : Continuous (fun z : G × V.Space => V.action z.1 z.2) :=
    V.continuous_action
  have hProd : Continuous (fun g : G => (g, x)) := Continuous.prodMk_left (X := G) x
  have hV : Continuous (fun g : G => V.action g x) :=
    Continuous.comp' (f := fun g : G => (g, x))
      (g := fun z : G × V.Space => V.action z.1 z.2) hJoint hProd
  have hSupport : HasCompactSupport (fun g : G => f g • V.action g x) :=
    hComp.smul_right
  have hInt : Integrable (fun g : G => f g • V.action g x) μG :=
    (hf.smul hV).integrable_of_hasCompactSupport hSupport
  have hZero : (∫ g : G, f g • V.action g x ∂μG) = 0 := by
    exact (integral_map_equiv (μ := μ) em (fun g => f g • V.action g x)).trans
      (scalarCharacterIntegralSeparation R hCenter adj μ inferInstance f hf hComp hScalar
        V (show FiniteDimensional ℂ (EuclideanSpace ℂ ι) by infer_instance) hAdj x)
  calc
    (∫ g, f g * ρ g i j ∂μG) = ∫ g, coord (f g • V.action g x) ∂μG := by
      exact integral_congr_ae (ae_of_all _ fun g => calc
        f g * ρ g i j = f g • coord (V.action g x) :=
          congrArg (fun z : ℂ => f g * z) (hEval g).symm
        _ = coord (f g • V.action g x) := (map_smul coord _ _).symm)
    _ = coord (∫ g : G, f g • V.action g x ∂μG) := coord.integral_comp_comm hInt
    _ = 0 := (congrArg coord hZero).trans (map_zero coord)

end Langlands.RealReductive
