import Batteries.Tactic.OpenPrivate
import Langlands.Covering.GenuineArchimedeanSeries
import Langlands.Geometry.Manifold.SmoothLocalParametricIntegral

/-! # Archimedean smoothness of compact parameter integrals -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u v w

namespace Langlands.Covering.GenuineAutomorphic

open Filter Set Langlands.Global Langlands.Geometry.Manifold _root_.Topology
open ArchimedeanGL (EnvelopingAlgebra SmoothFunctions envelopingAction envelopingGenerator
  complexify realLieAlgebraToMatrix)
open scoped Classical Manifold ContDiff Topology Matrix.Norms.Operator

variable {K : Type u} [Field K] [NumberField K] {r : ℕ}
  {E : Type v} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  {p : E →* AdelicGL K r}

local notation "G∞" => ArchimedeanGL K r
local notation "𝓘∞" => 𝓘(ℝ, ArchimedeanMatrix K r)
local notation "coords" => archimedeanGLCoordinates K r

private local instance : LocallyCompactSpace G∞ := by
  have : ProperSpace (ArchimedeanMatrix K r) := FiniteDimensional.proper ℝ _
  have : LocallyCompactSpace (ArchimedeanMatrix K r) := inferInstance
  have : LocallyCompactSpace (ArchimedeanMatrix K r)ᵐᵒᵖ :=
    MulOpposite.opHomeomorph.symm.isClosedEmbedding.locallyCompactSpace
  exact Units.isClosedEmbedding_embedProduct.locallyCompactSpace

open private realGenerator envelopingDerivative_one archimedeanLift_contMDiffOn
  archimedeanLift_groupDirectionalValue exists_smooth_extension_near_one from
  Langlands.Covering.GenuineArchimedeanSeries

section CompactIntegral

open _root_.MeasureTheory

variable {Ω : Type w} [TopologicalSpace Ω] [CompactSpace Ω]
  [MeasurableSpace Ω] [BorelSpace Ω] [SecondCountableTopologyEither Ω ℂ]
  (μ : Measure Ω) [IsFiniteMeasure μ]

/-- A compact integral of archimedean smooth functions is archimedean smooth when
all the enveloping derivatives are jointly continuous in the two arguments. -/
theorem archimedeanSmooth_integral (hp : IsLocalHomeomorph p) (φ : Ω → E → ℂ)
    (hφ : ∀ q, IsArchimedeanSmooth p (φ q))
    (hjoint : ∀ D, Continuous (fun z : Ω × E => envelopingDerivative p D (φ z.1) z.2)) :
    IsArchimedeanSmooth p (fun e => ∫ q, φ q e ∂μ) := by
  intro e
  obtain ⟨o, ho, hp'⟩ := hp (1 : E)
  let v (x : G∞) := AdelicGL.ofInfinite K r ((coords).symm x)
  let U := v ⁻¹' o.target
  let lift (x : G∞) := o.symm (v x)
  have hv : Continuous v := (AdelicGL.ofInfinite K r).continuous.comp (coords).symm.continuous
  have hv1 : v 1 = 1 := by
    change AdelicGL.ofInfinite K r ((coords).symm 1) = 1
    rw [map_one, map_one]
  have hU : IsOpen U := o.open_target.preimage hv
  have h1 : (1 : G∞) ∈ U := by
    change v 1 ∈ o.target
    rw [hv1, ← map_one p, congrFun hp' 1]
    exact o.map_source ho
  have hLift : ContinuousOn lift U := o.continuousOn_symm.comp hv.continuousOn (fun _ hx => hx)
  have hpLift (x : G∞) (hx : x ∈ U) : p (lift x) = v x :=
    (congrFun hp' _).trans (o.right_inv hx)
  let F (D : EnvelopingAlgebra K r) (q : Ω) (x : G∞) :=
    envelopingDerivative p D (φ q) (e * lift x)
  have hcont (D : EnvelopingAlgebra K r) :
      ContinuousOn (fun z : Ω × G∞ => F D z.1 z.2) (univ ×ˢ U) :=
    (hjoint D).comp_continuousOn (continuous_fst.continuousOn.prodMk
      (continuousOn_const.mul (hLift.comp continuous_snd.continuousOn (fun _ hz => hz.2))))
  have hsm (D : EnvelopingAlgebra K r) (q : Ω) :
      ContMDiffOn 𝓘∞ 𝓘(ℝ, ℂ) ∞ (F D q) U :=
    archimedeanLift_contMDiffOn hU hLift hpLift
      ((hφ q).envelopingDerivative hp.isOpenMap D) e
  have hder (D : EnvelopingAlgebra K r) (q : Ω) (X : GroupLieAlgebra 𝓘∞ G∞)
      (x : G∞) (hx : x ∈ U) :
      groupDirectionalValue 𝓘∞ X (F D q) x = F (realGenerator X * D) q x := by
    simp only [F, envelopingDerivative_mul hp.isOpenMap (hφ q)]
    exact archimedeanLift_groupDirectionalValue hU hLift hpLift hp.isOpenMap
      ((hφ q).envelopingDerivative hp.isOpenMap D) e X hx
  have hmeas (D : EnvelopingAlgebra K r) (x : G∞) :
      AEStronglyMeasurable (fun q => F D q x) μ :=
    ((hjoint D).comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable
  have hdom (D : EnvelopingAlgebra K r) (x : G∞) (hx : x ∈ U) :
      ∃ V ∈ 𝓝 x, ∃ b : Ω → ℝ, Integrable b μ ∧
        ∀ q y, y ∈ V → ‖F D q y‖ ≤ b q := by
    obtain ⟨C, hC, hxC, hCU⟩ := exists_compact_subset hU hx
    have hsub : (univ : Set Ω) ×ˢ C ⊆ univ ×ˢ U :=
      fun z hz => ⟨hz.1, hCU hz.2⟩
    obtain ⟨B, hB⟩ := (isCompact_univ.prod hC).bddAbove_image ((hcont D).norm.mono hsub)
    exact ⟨C, mem_interior_iff_mem_nhds.mp hxC, fun _ => B, integrable_const _,
      fun q y hy => hB ⟨(q, y), ⟨mem_univ _, hy⟩, rfl⟩⟩
  have hlocal := contMDiffOn_integral_of_dominated_invariantDerivatives hU F
    (fun X D => realGenerator X * D) hsm hder (fun D x _ => hmeas D x) hdom 1
  have hOne (q : Ω) := envelopingDerivative_one hp.isOpenMap (hφ q)
  have hAvg : ContMDiffOn 𝓘∞ 𝓘(ℝ, ℂ) ∞
      (fun x => ∫ q, φ q (e * lift x) ∂μ) U := by
    simpa only [F, hOne] using hlocal
  obtain ⟨h, hh⟩ := exists_smooth_extension_near_one hU h1 hAvg
  refine ⟨h, ?_⟩
  let a (y : E) := coords (AdelicGL.infinite K r (p y))
  have ha : Continuous a :=
    (coords).continuous.comp ((AdelicGL.infinite K r).continuous.comp hp.continuous)
  have ha₁ : a 1 = 1 := by simp [a, map_one]
  have ht : Tendsto a (𝓝 (1 : E)) (𝓝 (1 : G∞)) := ha₁ ▸ ha.tendsto 1
  filter_upwards [o.open_source.mem_nhds ho, hh.comp_tendsto ht] with y hy hhy x hx
  have hax : a y = coords x := by
    change coords (AdelicGL.infinite K r (p y)) = coords x
    rw [hx, AdelicGL.infinite_ofInfinite]
  have hly : lift (a y) = y := by
    change o.symm (AdelicGL.ofInfinite K r ((coords).symm (a y))) = y
    rw [hax, ContinuousMulEquiv.symm_apply_apply, ← hx, congrFun hp' y]
    exact o.left_inv hy
  change h.val ((coords).symm (a y)) = ∫ q, φ q (e * lift (a y)) ∂μ at hhy
  rw [hly, hax, ContinuousMulEquiv.symm_apply_apply] at hhy
  exact hhy.symm

end CompactIntegral

end Langlands.Covering.GenuineAutomorphic
