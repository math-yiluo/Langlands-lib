import Langlands.Representation.RealReductive.SmoothInvolutionStatement
import Langlands.Representation.RealReductive.OrbitDirectionalSmooth

/-! # Construction of the smooth involution and its Lie algebra action -/

noncomputable section

namespace Langlands.RealReductive

open Filter Function Langlands.LinearLieGroup Langlands.Shimura
open scoped ContDiff Manifold _root_.Topology

attribute [local instance 100] LieRing.ofAssociativeRing

set_option autoImplicit false

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup 𝔸 G)

private theorem contMDiff_of_map_exp (θ : G →* G) (D : R.lieAlgebra →ₗ[ℝ] R.lieAlgebra)
    (hExp : ∀ X, θ (R.exp X) = R.exp (D X)) :
    letI := moduleNormedRing 𝔸
    letI := moduleNormedAlgebra 𝔸
    letI := R.expChartedSpace
    ContMDiff 𝓘(ℝ, R.lieAlgebra) 𝓘(ℝ, R.lieAlgebra) ∞ θ := by
  let := moduleNormedRing 𝔸
  let := moduleNormedAlgebra 𝔸
  let := R.expChartedSpace
  have := R.isManifold ∞
  intro g
  let c := chartAt R.lieAlgebra g
  let c' := chartAt R.lieAlgebra (θ g)
  have hg : g ∈ c.source := mem_chart_source _ _
  have hg' : θ g ∈ c'.source := mem_chart_source _ _
  have hDc : D (c g) = c' (θ g) := by
    change D (R.expChart g g) = R.expChart (θ g) (θ g)
    rw [R.expChart_self, R.expChart_self, map_zero]
  have h₁ : ContMDiffAt 𝓘(ℝ, R.lieAlgebra) 𝓘(ℝ, R.lieAlgebra) ∞ c g :=
    contMDiffOn_chart.contMDiffAt (c.open_source.mem_nhds hg)
  have h₂ : ContMDiffAt 𝓘(ℝ, R.lieAlgebra) 𝓘(ℝ, R.lieAlgebra) ∞ c'.symm (D (c g)) := by
    rw [hDc]
    exact contMDiffOn_chart_symm.contMDiffAt (c'.open_target.mem_nhds (c'.map_source hg'))
  have hD : ContMDiff 𝓘(ℝ, R.lieAlgebra) 𝓘(ℝ, R.lieAlgebra) ∞ D :=
    D.toContinuousLinearMap.contDiff.contMDiff
  refine (h₂.comp g (hD.contMDiffAt.comp g h₁)).congr_of_eventuallyEq ?_
  filter_upwards [c.open_source.mem_nhds hg] with y hy
  change θ y = (R.expChart (θ g)).symm (D (c y))
  rw [R.expChart_symm_apply, ← hExp, ← map_mul, ← R.expChart_symm_apply]
  change θ y = θ (c.symm (c y))
  rw [c.left_inv hy]

/-- Restriction to the units and to the Lie algebra gives the two actions of the involution. -/
theorem smoothInvolution : SmoothInvolutionStatement R := by
  intro s hs θ hθ
  let := moduleNormedRing 𝔸
  let := moduleNormedAlgebra 𝔸
  have := moduleNormedRing_completeSpace 𝔸
  have hθ₂ : Involutive θ := by
    intro g
    apply R.isEmbedding.injective
    simp only [hθ, AlgebraInvolution.units_inv, inv_inv, AlgebraInvolution.units_units]
  have hmem {X : 𝔸} (hX : X ∈ R.lieAlgebra) : -s X ∈ R.lieAlgebra := by
    rw [R.mem_lieAlgebra] at hX ⊢
    intro t
    obtain ⟨g, hg⟩ := hX (-t)
    refine ⟨θ g⁻¹, ?_⟩
    rw [hθ, map_inv, s.units_inv, inv_inv, s.units_val, hg, involution_apply_exp,
      s.apply_smul, neg_smul, smul_neg]
  let d : R.lieAlgebra →ₗ[ℝ] R.lieAlgebra :=
    ((-s.linear).comp R.lieAlgebra.toSubmodule.subtype).codRestrict
      R.lieAlgebra.toSubmodule (fun X => hmem X.2)
  have hd (X : R.lieAlgebra) : (d X : 𝔸) = -s (X : 𝔸) := rfl
  have hd₂ : Involutive d := by
    intro X
    apply Subtype.ext
    rw [hd, hd]
    rw [s.linear.map_neg, neg_neg, s.involutive]
  let D : R.lieAlgebra ≃ₗ⁅ℝ⁆ R.lieAlgebra :=
    { __ := LinearEquiv.ofInvolutive d hd₂
      map_lie' := by
        intro X Y
        apply Subtype.ext
        change (d ⁅X, Y⁆ : 𝔸) = (⁅d X, d Y⁆ : R.lieAlgebra).val
        simp only [hd, LieSubalgebra.coe_bracket]
        change -s.linear ((X : 𝔸) * (Y : 𝔸) - (Y : 𝔸) * (X : 𝔸)) =
          (-s (X : 𝔸)) * (-s (Y : 𝔸)) - (-s (Y : 𝔸)) * (-s (X : 𝔸))
        rw [s.linear.map_sub]
        simp only [show ∀ a b, s.linear (a * b) = s b * s a from s.apply_mul]
        noncomm_ring }
  have hExp (X : R.lieAlgebra) : θ (R.exp X) = R.exp (d X) := by
    apply R.isEmbedding.injective
    apply Units.ext
    rw [hθ, ← s.units_inv, s.units_val, R.toUnits_exp, coe_expUnit_inv, R.coe_toUnits_exp,
      involution_apply_exp, hd, ← s.linear.map_neg]
  have hcd := contMDiff_of_map_exp R θ d hExp
  have hCart (u : 𝔸ˣ) : R.dagger.units (s.units u) = s.units (R.dagger.units u) :=
    Units.ext (hs (u : 𝔸)).symm
  have hK (g : G) (hg : g ∈ R.maximalCompact) : θ g ∈ R.maximalCompact := by
    rw [R.mem_maximalCompact_iff_cartanUnits, R.cartanUnits_apply] at hg ⊢
    calc
      (R.dagger.units (R.toUnits (θ g)))⁻¹ = (s.units ((R.dagger.units (R.toUnits g))⁻¹))⁻¹ := by
        rw [hθ, R.dagger.units_inv, hCart, s.units_inv]
      _ = R.toUnits (θ g) := by rw [hg, hθ]
  let σ : R.SmoothKAutomorphism :=
    { toMulEquiv :=
        { __ := θ
          invFun := θ
          left_inv := hθ₂
          right_inv := hθ₂ }
      contMDiff_toFun := hcd
      contMDiff_invFun := hcd
      map_maximalCompact := by
        ext g
        constructor
        · rintro ⟨x, hx, rfl⟩
          exact hK x hx
        · exact fun hg => ⟨θ g, hK g hg, hθ₂ g⟩ }
  have hD (X : R.lieAlgebra) : (D X : 𝔸) = -s (X : 𝔸) := hd X
  refine ⟨σ, D, fun _ => rfl, hθ₂, hD, hd₂, hExp, ?_, ?_, ?_⟩
  · intro X hX
    rw [R.mem_realKAlgebra] at hX ⊢
    rw [hD, map_neg R.dagger.linear, ← hs, hX, map_neg s.linear, neg_neg]
  · intro X hX
    rw [R.mem_pSpace] at hX ⊢
    rw [hD, map_neg R.dagger.linear, ← hs, hX]
  · intro g X
    apply Subtype.ext
    rw [hD, R.coe_adjoint_apply, R.coe_adjoint_apply, hD]
    change -s ((R.toUnits g : 𝔸) * (X : 𝔸) * (↑((R.toUnits g)⁻¹ : 𝔸ˣ) : 𝔸)) =
      (R.toUnits (θ g) : 𝔸) * -s (X : 𝔸) * (↑((R.toUnits (θ g))⁻¹ : 𝔸ˣ) : 𝔸)
    rw [hθ, inv_inv, ← s.units_inv, s.units_val, s.units_val, s.apply_mul, s.apply_mul]
    noncomm_ring

end Langlands.RealReductive
