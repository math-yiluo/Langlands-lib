import Langlands.Representation.Archimedean.GKHilbertIrreducibility
import Langlands.Representation.Archimedean.UnitaryCommutant
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Group.Measure

/-! # Square-integrability of Hilbert-space matrix coefficients -/

noncomputable section

open Filter MeasureTheory
open scoped ComplexConjugate ENNReal InnerProductSpace Topology

set_option autoImplicit false

namespace Langlands.Archimedean

variable {G E : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  (π : G →* (E →L[ℂ] E)) (μ : Measure G) [μ.IsMulRightInvariant]

local notation "L₂" => Lp ℂ 2 μ
local notation "H" => WithLp 2 (E × Lp ℂ 2 μ)
local notation "coeff" => fun x y g => inner ℂ x (π g y)
local notation "mp" => measurePreserving_mul_right μ

private def rightIsometry (g : G) : L₂ →ₗᵢ[ℂ] L₂ :=
  Lp.compMeasurePreservingₗᵢ ℂ (· * g) (mp g)

private def coefficientPairAction : G →* (H →L[ℂ] H) where
  toFun g := (WithLp.prodContinuousLinearEquiv 2 ℂ E L₂).symm.toContinuousLinearMap.comp
    (((π g).comp (WithLp.fstL 2 ℂ E L₂)).prod
      ((rightIsometry μ g).toContinuousLinearMap.comp (WithLp.sndL 2 ℂ E L₂)))
  map_one' := by
    ext z
    apply (WithLp.equiv 2 (E × L₂)).injective
    refine Prod.ext (by change π 1 z.fst = z.fst; rw [map_one]; rfl) ?_
    exact Lp.ext ((Lp.coeFn_compMeasurePreserving z.snd (mp 1)).trans
      (Eventually.of_forall fun g => by simp [Function.comp_apply]))
  map_mul' g h := by
    ext z
    apply (WithLp.equiv 2 (E × L₂)).injective
    refine Prod.ext (by change π (g * h) z.fst = π g (π h z.fst); rw [map_mul]; rfl) ?_
    change rightIsometry μ (g * h) z.snd = rightIsometry μ g (rightIsometry μ h z.snd)
    apply Lp.ext
    exact (Lp.coeFn_compMeasurePreserving z.snd (mp (g * h))).trans
      (((Lp.coeFn_compMeasurePreserving (rightIsometry μ h z.snd) (mp g)).trans
        (((mp g).quasiMeasurePreserving.ae_eq_comp
          (Lp.coeFn_compMeasurePreserving z.snd (mp h))).trans
          (Eventually.of_forall fun k => by simp [Function.comp_apply, mul_assoc]))).symm)

/-- The graph in `E ⊕ L²(μ)` of the partial coefficient map with the left vector fixed. -/
def coefficientL2Graph (x : E) : Submodule ℂ H where
  carrier := {z | (z.snd : G → ℂ) =ᵐ[μ] coeff x z.fst}
  zero_mem' := (Lp.coeFn_zero _ _ _).trans (Eventually.of_forall fun g => by simp)
  add_mem' {z w} hz hw := by
    refine (Lp.coeFn_add z.snd w.snd).trans ?_
    filter_upwards [hz, hw] with g hg hg'
    change z.snd g + w.snd g = inner ℂ x (π g (z.fst + w.fst))
    rw [hg, hg', map_add, inner_add_right]
  smul_mem' c z hz := by
    refine (Lp.coeFn_smul c z.snd).trans ?_
    filter_upwards [hz] with g hg
    change c • z.snd g = inner ℂ x (π g (c • z.fst))
    rw [hg, map_smul, inner_smul_right, smul_eq_mul]

omit [TopologicalSpace G] [IsTopologicalGroup G] [BorelSpace G] [CompleteSpace E]
  [μ.IsMulRightInvariant] in
private theorem isClosed_coefficientGraph (x : E) :
    IsClosed (coefficientL2Graph π μ x : Set H) := by
  apply IsSeqClosed.isClosed
  intro z w hz hw
  have hfst : Tendsto (fun n => (z n).fst) atTop (𝓝 w.fst) :=
    ((WithLp.fstL 2 ℂ E L₂).continuous.tendsto w).comp hw
  have hsnd : Tendsto (fun n => (z n).snd) atTop (𝓝 w.snd) :=
    ((WithLp.sndL 2 ℂ E L₂).continuous.tendsto w).comp hw
  obtain ⟨s, hs, hlim⟩ := (tendstoInMeasure_of_tendsto_Lp hsnd).exists_seq_tendsto_ae
  change ∀ᵐ g ∂μ, w.snd g = coeff x w.fst g
  have heq : ∀ᵐ g ∂μ, ∀ n : ℕ, (z n).snd g = coeff x (z n).fst g :=
    ae_all_iff.mpr hz
  filter_upwards [hlim, heq] with g hg he
  refine tendsto_nhds_unique hg ?_
  simp_rw [he]
  exact (((continuous_const.inner (π g).continuous).tendsto w.fst).comp hfst).comp
    hs.tendsto_atTop

omit [CompleteSpace E] in
private theorem coefficientGraph_stable (x : E) (g : G) (z : H)
    (hz : z ∈ coefficientL2Graph π μ x) :
    coefficientPairAction π μ g z ∈ coefficientL2Graph π μ x := by
  change ((rightIsometry μ g z.snd : L₂) : G → ℂ) =ᵐ[μ] coeff x (π g z.fst)
  refine (Lp.coeFn_compMeasurePreserving z.snd (mp g)).trans
    (((mp g).quasiMeasurePreserving.ae_eq_comp hz).trans (Eventually.of_forall fun k => ?_))
  change inner ℂ x (π (k * g) z.fst) = inner ℂ x (π k (π g z.fst))
  rw [map_mul]
  rfl

/-- In an irreducible unitary representation, a fixed left vector with a square-integrable
coefficient against one nonzero right vector has square-integrable coefficients against every
right vector. The measure is invariant under right translations. -/
theorem memLp_two_coefficient_right_of_one
    (hunit : ∀ g x y, inner ℂ (π g x) (π g y) = inner ℂ x y)
    (hirr : IsTopologicallyIrreducible π)
    {x y : E} (hy : y ≠ 0) (hy₂ : MemLp (coeff x y) 2 μ) (v : E) :
    MemLp (coeff x v) 2 μ := by
  let W := coefficientL2Graph π μ x
  have hW : IsClosed (W : Set H) := isClosed_coefficientGraph π μ x
  let : CompleteSpace W := hW.completeSpace_coe
  let P := W.starProjection
  let j : E →L[ℂ] H := (WithLp.prodContinuousLinearEquiv 2 ℂ E L₂).symm.toContinuousLinearMap.comp
    ((ContinuousLinearMap.id ℂ E).prod (0 : E →L[ℂ] L₂))
  let B := (WithLp.fstL 2 ℂ E L₂).comp (P.comp j)
  have hpairInner (g : G) (z w : H) :
      inner ℂ (coefficientPairAction π μ g z) (coefficientPairAction π μ g w) = inner ℂ z w := by
    change inner ℂ (π g z.fst) (π g w.fst) +
      inner ℂ (rightIsometry μ g z.snd) (rightIsometry μ g w.snd) = _
    rw [hunit, (rightIsometry μ g).inner_map_map]
    rfl
  have hcomm (g : G) : Commute B (π g) := by
    apply ContinuousLinearMap.ext
    intro a
    change (P (j (π g a))).fst = π g (P (j a)).fst
    have hj : j (π g a) = coefficientPairAction π μ g (j a) := by
      apply (WithLp.equiv 2 (E × L₂)).injective
      exact Prod.ext rfl (by change 0 = rightIsometry μ g 0; rw [map_zero])
    rw [hj, starProjection_commutes_of_invariant (coefficientPairAction π μ)
      W hW (coefficientGraph_stable π μ x) hpairInner]
    rfl
  obtain ⟨c, hc⟩ := exists_eq_scalar_of_unitary_commute π hunit hirr B hcomm
  have hfst (a : E) : (P (j a)).fst = c • a :=
    congrArg (fun T : E →L[ℂ] E => T a) hc
  have hc0 : c ≠ 0 := by
    intro e
    have hp : P (j y) ∈ W := W.starProjection_apply_mem _
    have hpy := hfst y
    rw [e, zero_smul] at hpy
    have hq : (P (j y)).snd = 0 := by
      apply Lp.ext
      change ((P (j y)).snd : G → ℂ) =ᵐ[μ] coeff x (P (j y)).fst at hp
      rw [hpy] at hp
      refine hp.trans ?_
      filter_upwards [(Lp.coeFn_zero ℂ 2 μ).symm] with g hg
      simpa only [Pi.zero_apply, map_zero, inner_zero_right] using hg
    have hp0 : P (j y) = 0 :=
      (WithLp.equiv 2 (E × L₂)).injective (Prod.ext hpy hq)
    let z : H := WithLp.toLp 2 (y, hy₂.toLp _)
    have hz : z ∈ W := hy₂.coeFn_toLp
    have h := W.starProjection_inner_eq_zero (j y) z hz
    change inner ℂ (j y - P (j y)) z = 0 at h
    rw [hp0, sub_zero] at h
    change inner ℂ y y + inner ℂ (0 : L₂) (hy₂.toLp _) = 0 at h
    exact hy (by simpa only [inner_zero_left, add_zero, inner_self_eq_zero] using h)
  let z := P (j (c⁻¹ • v))
  have hz : z ∈ W := W.starProjection_apply_mem _
  change (z.snd : G → ℂ) =ᵐ[μ] coeff x z.fst at hz
  have hv : z.fst = v := by
    dsimp [z]
    rw [hfst, smul_smul, mul_inv_cancel₀ hc0, one_smul]
  exact (memLp_congr_ae (by simpa only [hv] using hz)).mp (Lp.memLp z.snd)

/-- One square-integrable coefficient of two nonzero vectors implies square-integrability of
all Hilbert-space matrix coefficients for an irreducible unitary action. -/
theorem memLp_two_coefficients_of_one [μ.IsInvInvariant]
    (hcont : IsContinuousRepresentation π)
    (hunit : ∀ g x y, inner ℂ (π g x) (π g y) = inner ℂ x y)
    (hirr : IsTopologicallyIrreducible π)
    {x y : E} (hx : x ≠ 0) (hy : y ≠ 0) (hxy : MemLp (coeff x y) 2 μ) (v w : E) :
    MemLp (coeff v w) 2 μ := by
  have hswap {a b : E} (h : MemLp (coeff a b) 2 μ) : MemLp (coeff b a) 2 μ := by
    have hcont' : Continuous (coeff b a) :=
      continuous_const.inner (hcont.comp (continuous_id.prodMk continuous_const))
    refine (h.comp_measurePreserving (Measure.measurePreserving_inv μ)).congr_norm
      hcont'.aestronglyMeasurable (Eventually.of_forall fun g => ?_)
    change ‖inner ℂ a (π g⁻¹ b)‖ = ‖inner ℂ b (π g a)‖
    have h := hunit g a (π g⁻¹ b)
    change inner ℂ (π g a) ((π g * π g⁻¹) b) = _ at h
    rw [← map_mul, mul_inv_cancel, map_one] at h
    change inner ℂ (π g a) b = _ at h
    rw [← h, ← inner_conj_symm (𝕜 := ℂ) (π g a) b, RCLike.norm_conj]
  have h : MemLp (coeff x v) 2 μ :=
    memLp_two_coefficient_right_of_one π μ hunit hirr hy hxy v
  exact memLp_two_coefficient_right_of_one π μ hunit hirr hx (hswap h) w

end Langlands.Archimedean
