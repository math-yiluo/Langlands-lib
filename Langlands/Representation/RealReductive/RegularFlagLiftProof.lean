import Langlands.Representation.RealReductive.RegularFlagLiftStatement
import Langlands.Representation.RealReductive.RegularCartanLiftProof
import Langlands.Representation.RealReductive.AdjointFlagSectionsProof
import Langlands.Representation.RealReductive.AdjointEndExp

/-! # Local representatives of moving regular flags -/

noncomputable section
open Langlands.LinearLieGroup Module NormedSpace Topology Filter
open Langlands.RealReductive.AdjointEnd Langlands.RealReductive.AdjointCentralizer
open Langlands.LinearAlgebra.WeightedBasis
open scoped Manifold ContDiff TensorProduct

set_option autoImplicit false
namespace Langlands.RealReductive

universe u v w
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (R : RealReductiveGroup A G)

attribute [local instance] normedRing normedAlgebra normedAlgebraReal completeSpace
  finiteDimensionalReal
attribute [local instance high] normedSpaceReal
attribute [local instance 100] LieRing.ofAssociativeRing
private local instance : NormedRing A := moduleNormedRing A
private local instance : NormedAlgebra ℝ A := moduleNormedAlgebra A
private local instance : CompleteSpace A := moduleNormedRing_completeSpace A
private local instance : ChartedSpace R.lieAlgebra G := R.expChartedSpace
private local instance : LieGroup 𝓘(ℝ, R.lieAlgebra) ∞ G := R.lieGroup ∞
local notation "I" => 𝓘(ℝ, R.lieAlgebra)
local notation "L" => R.complexLieAlgebra
local notation "E" => Module.End ℂ L
local notation "H" => centralizerGroup L (LieAlgebra.center ℂ L : Set L) ∅

set_option maxHeartbeats 800000 in
private theorem smoothAdjointExp (x : G) :
    ContDiff ℝ 1 (fun X : R.lieAlgebra => (R.complexAdjointUnits (x * R.exp X) : E)) := by
  let j : R.lieAlgebra →ₗ[ℝ] L := TensorProduct.mk ℝ ℂ R.lieAlgebra 1
  let D : R.lieAlgebra →ₗ[ℝ] E := ((LieAlgebra.ad ℂ L).toLinearMap.restrictScalars ℝ).comp j
  have he : ContDiff ℝ 1 (NormedSpace.exp : E → E) :=
    contDiff_iff_contDiffAt.mpr fun _ => (NormedSpace.exp_analytic (𝕂 := ℝ) _).contDiffAt
  simp only [map_mul, Units.val_mul, R.complexAdjointUnits_exp, expAd_eq]
  exact contDiff_const.mul (he.comp D.toContinuousLinearMap.contDiff)

private theorem transport_conj {J : Type*} [Group J] {k p u d z : J}
    (hu : k * p = u) (hz : z = u * d * u⁻¹) : k⁻¹ * z * k = p * d * p⁻¹ := by
  rw [hz, ← hu]
  group

set_option maxHeartbeats 1800000 in
/-- Apply finite flag sections to the adjoint of the moving conjugator. -/
theorem regularFlagLift : RegularFlagLiftStatement.{u,v,w} R := by
  intro hI hfull ι _ b w hb hw
  obtain ⟨hH, hsections⟩ := adjointFlagSections.{u,v,w} R
  obtain ⟨s,S,hS,hs⟩ := hsections ι b w hb hw
  refine ⟨s,S,hS,?_⟩
  intro h hh g hg hfix x a
  obtain ⟨X,Y,hX,hY,hXs,_,_,hD,hconj⟩ := regularCartanLift R hI h hh g hg hfix
  let c (z : G) := x⁻¹ * z * x
  have hc : c a = g := by dsimp [a, c]; group
  have hcs : ContMDiffAt I I ∞ c a := (contMDiffAt_const.mul contMDiffAt_id).mul contMDiffAt_const
  have ht : Tendsto c (𝓝 a) (𝓝 g) := hc ▸ hcs.continuousAt
  let d (z : G) : R.cartanSubgroup h :=
    ⟨⟨g * R.exp (Y (c z)), by rw [hfull]; trivial⟩, hD (c z)⟩
  let y (z : G) := x * R.exp (X (c z))
  let f (z : G) : H := ⟨R.complexAdjointUnits (y z), hH (hI (y z))⟩
  have hxs : ContMDiffAt I I 1 (X ∘ c) a := by
    have hx : ContMDiffAt I I ∞ X (c a) := hc.symm ▸ hXs
    exact (hx.comp a hcs).of_le (by simp)
  have hfs : ContMDiffAt I 𝓘(ℝ, E) 1 (fun z => ((f z).val : E)) a :=
    (smoothAdjointExp R x).contMDiff.contMDiffAt.comp a hxs
  have hfc : ContinuousAt f a := by
    apply IsInducing.subtypeVal.continuousAt_iff.mpr
    apply Units.isOpenEmbedding_val.isEmbedding.continuousAt_iff.mpr
    exact hfs.continuousAt
  obtain ⟨k,hk,α,hα,hαS,hαf⟩ := hs (f a) (hI (y a))
  refine ⟨k,hk,fun z => α (f z).val,d,hα.contMDiffAt.comp a hfs,hαS,?_,?_⟩
  · change g * R.exp (Y (c a)) = g
    rw [hc, hY, R.exp_zero, mul_one]
  filter_upwards [hfc.eventually hαf, ht.eventually hconj] with z hz hcz
  obtain ⟨hneg,p,hp,he⟩ := hz
  refine ⟨hneg,p,hp,transport_conj he ?_⟩
  change R.complexAdjointUnits z = R.complexAdjointUnits (y z) *
    R.complexAdjointUnits (g * R.exp (Y (c z))) * (R.complexAdjointUnits (y z))⁻¹
  rw [← map_inv, ← map_mul, ← map_mul]
  congr 1
  calc
    z = x * c z * x⁻¹ := by dsimp [c]; group
    _ = _ := by dsimp only [y]; nth_rw 1 [← hcz]; group

end Langlands.RealReductive
