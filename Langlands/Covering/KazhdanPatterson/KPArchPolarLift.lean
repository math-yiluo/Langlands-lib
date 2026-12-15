import Langlands.Covering.KazhdanPatterson.KPArchPolarChart
import Langlands.Global.SplitCoverLeftCosetProjection

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped Classical Matrix.Norms.Operator Topology
open Real Set Filter MeasureTheory
namespace Langlands.KazhdanPatterson.KPArchRadial
local notation "G" => (Matrix (Fin 2) (Fin 2) ℝ)ˣ
local notation "U" => Matrix.unitaryGroup (Fin 2) ℝ

variable {E : Type*} [Group E] [TopologicalSpace E] {p : E →* G}

/-- Section through the identity, with conditions only on the principal polar domain. -/
structure PolarSection (p : E →* G) where
  lift : G → E
  one : lift 1 = 1
  cont : ContinuousOn lift polarDomain
  proj : ∀ g ∈ polarDomain, p (lift g) = g

namespace PolarSection

theorem nonempty (hp : IsCoveringMap p) : Nonempty (PolarSection p) := by
  obtain ⟨σ, h1, hc, hs⟩ := exists_polarSection hp
  exact ⟨σ, h1, hc, hs⟩

variable (σ : PolarSection p) (χ : p.ker →* ℂ)

/-- Kernel element relating a point over the domain to the chosen section. -/
def factor (e : E) : p.ker :=
  if h : p e ∈ polarDomain then ⟨e * (σ.lift (p e))⁻¹, by
    rw [MonoidHom.mem_ker, map_mul, map_inv, σ.proj _ h, mul_inv_cancel]⟩ else 1

theorem factor_val {e : E} (he : p e ∈ polarDomain) :
    (σ.factor e).val = e * (σ.lift (p e))⁻¹ := by rw [factor, dite_eq_left he]

/-- Equivariant extension of a scalar half-angle transfer by zero. -/
def transfer (f : G → ℂ) (e : E) : ℂ :=
  if p e ∈ polarDomain then χ (σ.factor e) * halfTransfer f (p e) else 0

theorem transfer_lift (f : G → ℂ) {g : G} (hg : g ∈ polarDomain) :
    σ.transfer χ f (σ.lift g) = halfTransfer f g := by
  have h : σ.factor (σ.lift g) = 1 := by
    apply Subtype.ext
    rw [factor_val σ (by rw [σ.proj g hg]; exact hg), σ.proj g hg, mul_inv_cancel]
    rfl
  simp [transfer, h, σ.proj g hg, hg]

theorem transfer_mul (f : G → ℂ) (k : p.ker) (e : E) :
    σ.transfer χ f (k.val * e) = χ k * σ.transfer χ f e := by
  have hk : p (k.val * e) = p e := by rw [map_mul, k.property, one_mul]
  by_cases he : p e ∈ polarDomain
  · have h : σ.factor (k.val * e) = k * σ.factor e := by
      apply Subtype.ext
      rw [Subgroup.coe_mul, factor_val σ (hk.symm ▸ he), hk, factor_val σ he, mul_assoc]
    simp [transfer, hk, he, h, mul_assoc]
  · simp [transfer, hk, he]

variable [IsTopologicalGroup E]

theorem continuousAt_factor (hp : IsCoveringMap p) {e : E} (he : p e ∈ polarDomain) :
    ContinuousAt σ.factor e := by
  have hs := (σ.cont.continuousAt (isOpen_polarDomain.mem_nhds he)).comp hp.continuous.continuousAt
  rw [ContinuousAt, tendsto_subtype_rng, factor_val σ he]
  apply (continuousAt_id.mul hs.inv).tendsto.congr'
  filter_upwards [hp.continuous.continuousAt (isOpen_polarDomain.mem_nhds he)] with u hu
  exact (σ.factor_val hu).symm

theorem continuous_transfer (hp : IsCoveringMap p) (hχ : ∀ k, ‖χ k‖ = 1)
    {f : G → ℂ} (hf : Continuous f) : Continuous (σ.transfer χ f) := by
  have hd : DiscreteTopology p.ker := (hp 1).1
  have hc := (continuous_halfTransfer hf).comp hp.continuous
  apply continuous_iff_continuousAt.mpr
  intro e
  by_cases he : p e ∈ polarDomain
  · have hk : Continuous χ := continuous_of_discreteTopology
    apply ((hk.continuousAt.comp (σ.continuousAt_factor hp he)).mul hc.continuousAt).congr
    filter_upwards [hp.continuous.continuousAt (isOpen_polarDomain.mem_nhds he)] with u hu
    simp [transfer, show p u ∈ polarDomain from hu]
  by_cases h : 0 < (p e).val.det
  · have ht : lengthParam (p e) + realTrace (p e) ≤ 0 := le_of_not_gt (fun ht => he ⟨h, ht⟩)
    have hz : halfTransfer f (p e) = 0 := by simp [halfTransfer, Real.sqrt_eq_zero_of_nonpos ht]
    rw [ContinuousAt, show σ.transfer χ f e = 0 by simp [transfer, he]]
    refine squeeze_zero_norm (a := fun u => ‖halfTransfer f (p u)‖) ?_ ?_
    · intro u
      by_cases hu : p u ∈ polarDomain <;> simp [transfer, hu, hχ]
    · simpa [Function.comp_def, hz] using (hc.norm.continuousAt (x := e)).tendsto
  · have hn := lt_of_le_of_ne (le_of_not_gt h) (Matrix.GeneralLinearGroup.det_ne_zero (p e))
    have hc' : Continuous (fun u => (p u).val.det) :=
      contDiff_det.continuous.comp (Units.continuous_val.comp hp.continuous)
    apply (continuousAt_const (y := (0 : ℂ))).congr
    filter_upwards [hc'.continuousAt.eventually (gt_mem_nhds hn)] with u hu
    have hu' : p u ∉ polarDomain := fun h => (not_lt_of_ge (le_of_lt hu)) h.1
    simp [transfer, hu']

theorem hasCompactSupport_transfer [T2Space E] (hp : IsCoveringMap p) (hs : Function.Surjective p)
    (hk : (p.ker : Set E).Finite) {f : G → ℂ} (hf : HasCompactSupport f) :
    HasCompactSupport (σ.transfer χ f) := by
  have h := Global.isProperMap_groupHom_of_finiteKernel hp.continuous hp.isOpenMap hs hk
  apply HasCompactSupport.of_support_subset_isCompact
    (h.isCompact_preimage (hasCompactSupport_halfTransfer hf).isCompact)
  intro e he
  apply subset_tsupport
  intro hz
  exact he (by simp [transfer, hz])

omit [IsTopologicalGroup E] in
theorem integral_triangle (ν : Measure ℝ) [ν.IsAddHaarMeasure]
    {f : G → ℂ} (hf : ∀ (k l : U) g, f (Unitary.toUnits k * g * Unitary.toUnits l) = f g)
    (a b : ℝˣ) :
    (∫ z, σ.transfer χ f (σ.lift (triangle (a ^ 2) (b ^ 2) z)) ∂ν) =
      ∫ z, f (triangle a b z) ∂ν := by
  simp only [fun z => σ.transfer_lift χ f (triangle_sq_mem_polarDomain a b z)]
  exact integral_triangle_halfTransfer ν (by rfl) hf a b

omit [IsTopologicalGroup E] in
theorem integral_elliptic {f : G → ℂ}
    (hf : ∀ (k l : U) g, f (Unitary.toUnits k * g * Unitary.toUnits l) = f g)
    {s c : ℝ} (hs : s ^ 2 ≤ 4) {x y : ℝ → G} (hx : OnEllipse s c x)
    (hy : OnEllipse (s ^ 2 - 2) (2 * c) y) :
    (∫ w in Ioi (√(4 - (s ^ 2 - 2) ^ 2)), σ.transfer χ f (σ.lift (y w))) =
      ∫ u in Ioi (√(4 - s ^ 2)), f (x u) := by
  refine Eq.trans ?_ (integral_elliptic_halfTransfer (by rfl) hf hs hx hy)
  exact setIntegral_congr_fun measurableSet_Ioi fun w hw => σ.transfer_lift χ f (hy.mem_polarDomain hw)

end PolarSection
end Langlands.KazhdanPatterson.KPArchRadial
