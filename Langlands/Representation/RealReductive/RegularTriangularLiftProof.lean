import Langlands.Representation.RealReductive.RegularTriangularLiftStatement
import Langlands.Representation.RealReductive.ProductExponentialTangentProof
import Langlands.Representation.RealReductive.CartanTriangularityProof
import Langlands.Representation.RealReductive.PositiveAdjointExpProof

open Langlands.LinearLieGroup Module NormedSpace Topology Filter
open Langlands.RealReductive.AdjointEnd Langlands.RealReductive.AdjointCentralizer
open Langlands.LinearAlgebra.WeightedBasis
open scoped Manifold ContDiff Pointwise
set_option autoImplicit false
noncomputable section
namespace Langlands.RealReductive

universe u v
attribute [local instance] normedRing normedAlgebra normedAlgebraReal completeSpace
  finiteDimensionalReal
attribute [local instance high] normedSpaceReal
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
    [TopologicalSpace A] [IsModuleTopology ℝ A]
    {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (R : RealReductiveGroup A G)
private local instance : NormedRing A := moduleNormedRing A
private local instance : NormedAlgebra ℝ A := moduleNormedAlgebra A
private local instance : CompleteSpace A := moduleNormedRing_completeSpace A
private local instance : ChartedSpace R.lieAlgebra G := R.expChartedSpace

set_option maxHeartbeats 1800000 in
theorem regularTriangularLift : RegularTriangularLiftStatement R := by
  classical
  intro hI hfull h hh B f hf L E H w
  obtain ⟨s, S, hS, hl⟩ := regularFlagLift.{u,v,0} R hI hfull _ B.b w (B.graded f) (B.dagger f)
  let r := s.image (fun k => k.val)
  let V := expUnit E '' S
  have hV : IsCompact V := hS.image (continuous_expUnit E)
  refine ⟨r, V ∪ ((r : Set Eˣ) * V), hV.union (r.finite_toSet.isCompact.mul hV), ?_⟩
  intro m a g y hg x γ
  let z := x * y * x⁻¹
  obtain ⟨k,hk,U,d,hU,hUS,hd,hloc⟩ := hl h hh.1 y hg g.property x
  have hkr : k.val ∈ r := Finset.mem_image_of_mem _ hk
  have hγ : γ 0 = z := by simp [γ,z]
  obtain ⟨hγs,_,hA,_⟩ := productExponentialTangent R m a z
  have ht : Tendsto γ (𝓝 0) (𝓝 z) := hγ ▸ hγs.continuous.continuousAt
  have hUs : ContDiffAt ℝ 1 (U ∘ γ) 0 := by
    apply contMDiffAt_iff_contDiffAt.mp
    exact (show ContMDiffAt 𝓘(ℝ, R.lieAlgebra) 𝓘(ℝ, E) 1 U (γ 0) by rw [hγ]; exact hU).comp 0
      (hγs 0)
  let N := fun t => expUnit E (U (γ t))
  let K := fun t => k.val * N t
  let T := fun t => (K t)⁻¹ * R.complexAdjointUnits (γ t) * K t
  have hn : N 0 ∈ V := ⟨_, by rw [hγ]; exact hUS, rfl⟩
  have hNs : ContDiffAt ℝ 1 (fun t => (N t).val) 0 :=
    (Langlands.LinearLieGroup.contDiff_exp E).contDiffAt.comp 0 hUs
  have hNi : ContDiffAt ℝ 1 (fun t => ((N t)⁻¹).val) 0 :=
    (Langlands.LinearLieGroup.contDiff_exp E).contDiffAt.comp 0 hUs.neg
  have hTs : ContDiffAt ℝ 1 (fun t => (T t).val) 0 := by
    simp only [T, K, mul_inv_rev, Units.val_mul]
    exact ((hNi.mul contDiffAt_const).mul hA.contDiffAt).mul (contDiffAt_const.mul hNs)
  have htri : ∀ᶠ t in 𝓝 0, IsUpper B.b w (T t).val ∧ B.FixesModuloPositive f (T t).val ∧
      gr B.b w (T t).val = (R.complexAdjoint ((d (γ t) : R.zeroGroup) : G) : E) := by
    filter_upwards [ht.eventually hloc] with t htp
    obtain ⟨p,hp,he⟩ := htp.2
    obtain ⟨hfix,hup,hgr⟩ := (cartanTriangularity R h hh B f).2 hf p.val hp (d (γ t))
    rw [show T t = _ from he, Units.val_mul, Units.val_mul]
    exact ⟨hup,hfix,hgr⟩
  refine ⟨k.val,hkr,N,T,Or.inl hn,Or.inr (Set.mul_mem_mul hkr hn),hNs,hTs,?_,?_⟩
  · rw [htri.self_of_nhds.2.2, hγ, hd]
  filter_upwards [ht.eventually hloc, htri] with t ht' ht''
  obtain ⟨X,hX,he⟩ := ht'.1
  have hN : N t ∈ H := by
    dsimp only [N]
    rw [← he]
    apply expUnit_ad_mem_centralizerGroup
    · intro c hc
      exact (LieModule.mem_maxTrivSubmodule ℂ L L c).mp hc _
    · simp
  have hne : (N t).val = expAd L X := by
    dsimp only [N]
    rw [← he]
    rfl
  have hneg : IsGradedBracket B.b (-w) := B.graded (-f)
  obtain ⟨_,_,_,hdiff,hup,_⟩ := positiveAdjointExp L _ B.b (-w) hneg X hX
  refine ⟨H.mul_mem k.property hN,hN,?_,hne.symm ▸ hup,ht''.1,ht''.2.1,?_⟩
  · intro i
    rw [hne]
    exact hdiff _ _ (basis_mem_supp _ (le_refl _))
  · change K t * ((K t)⁻¹ * _ * K t) = _
    rw [← mul_assoc, mul_inv_cancel_left]

end Langlands.RealReductive
