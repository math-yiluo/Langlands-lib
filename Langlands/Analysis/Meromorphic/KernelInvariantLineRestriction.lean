import Langlands.Analysis.Meromorphic.IdentityTheorem
import Langlands.Analysis.Meromorphic.RootFactorization
import Langlands.Analysis.Meromorphic.RootHyperplaneLineRestriction
import Mathlib.Analysis.Meromorphic.NormalForm

/-! # Restriction and local pole bounds for kernel-invariant meromorphic functions -/

noncomputable section

set_option autoImplicit false

open Filter Set Topology
open scoped Manifold

namespace Langlands.Analysis.Meromorphic

variable {m : ℕ} {f : (Fin m → ℂ) → ℂ} {D : Set (Fin m → ℂ)} {v : Fin m → ℂ}

/-- The meromorphic normal form of the restriction of the regularization to a complex line. -/
def normalFormLineRestriction (f : (Fin m → ℂ) → ℂ) (D : Set (Fin m → ℂ))
    (v : Fin m → ℂ) : ℂ → ℂ :=
  toMeromorphicNFOn (regularizedLineRestriction f D v) univ

theorem normalFormLineRestriction_meromorphicNFOn :
    MeromorphicNFOn (normalFormLineRestriction f D v) univ :=
  meromorphicNFOn_toMeromorphicNFOn _ _

/-- For each translation in `ker ℓ`, equality on a nonempty open patch propagates
to the common domain of holomorphy. The resulting invariance gives a meromorphic
restriction to every line in a direction transverse to `ker ℓ`. -/
theorem meromorphic_regularizedLineRestriction_of_kernel_invariant_on_open
    (hf : IsMeromorphicOn 𝓘(ℂ, Fin m → ℂ) f D)
    (ℓ : (Fin m → ℂ) →ₗ[ℂ] ℂ) (hv : ℓ v ≠ 0)
    (hpatch : ∀ u, ℓ u = 0 → ∃ O : Set (Fin m → ℂ), IsOpen O ∧ O.Nonempty ∧
      ∀ x ∈ O, x ∈ D → x + u ∈ D → f (x + u) = f x) :
    Meromorphic (regularizedLineRestriction f D v) := by
  have hcoord : IsMeromorphicInCoordinatesOn f D :=
    isMeromorphicInCoordinatesOn_of_coordinates (LinearEquiv.refl ℂ (Fin m → ℂ)) hf
  have hinv (x : Fin m → ℂ) (hx : x ∈ D) (u : Fin m → ℂ) (hu : ℓ u = 0)
      (hxu : x + u ∈ D) : f (x + u) = f x := by
    obtain ⟨O, hO, hOne, hp⟩ := hpatch u hu
    exact (hf.comp_add_const u).eq_of_eqOn_isOpen hf hO hOne
      (fun y hy hyu hyD => hp y hy hyD hyu) x hxu hx
  let L : Unit → (Fin m → ℂ) →ₗ[ℂ] ℂ := fun _ => ℓ
  have hp : HasRootHyperplanePoles L (univ : Set Unit) f D :=
    hasRootHyperplanePoles_of_kernel_invariant hcoord (β := ()) (mem_univ ()) hinv
  exact meromorphic_regularizedLineRestriction hf.2.1 hp v (fun _ _ => hv)

/-- A local holomorphic representative on the dense domain gives the value and
analyticity of the normal-form restriction at the line point. -/
theorem analyticAt_normalFormLineRestriction_of_local_eqOn
    (hD : Dense D) (hmer : Meromorphic (regularizedLineRestriction f D v))
    {z₀ : ℂ} {W : Set (Fin m → ℂ)} {h : (Fin m → ℂ) → ℂ}
    (hW : IsOpen W) (hz₀ : z₀ • v ∈ W) (hh : DifferentiableOn ℂ h W)
    (heq : EqOn f h (W ∩ D)) :
    AnalyticAt ℂ (normalFormLineRestriction f D v) z₀ ∧
      normalFormLineRestriction f D v z₀ = h (z₀ • v) := by
  have hc : IsClearingData f D W (fun _ => 1) h :=
    ⟨hW, differentiableOn_const 1, hh, fun x hx => by simpa only [one_mul] using heq hx⟩
  have hline : Differentiable ℂ (fun z : ℂ => z • v) := differentiable_id.smul_const v
  have hnear := (hW.preimage hline.continuous).mem_nhds hz₀
  have hcompare : regularizedLineRestriction f D v =ᶠ[𝓝 z₀] fun z => h (z • v) := by
    filter_upwards [hnear] with z hz
    simpa only [regularizedLineRestriction, div_one] using regularization_eq_div hD hc hz one_ne_zero
  have hhol : AnalyticAt ℂ (fun z : ℂ => h (z • v)) z₀ :=
    (hh.comp hline.differentiableOn (mapsTo_preimage _ _)).analyticAt hnear
  have hm : MeromorphicOn (regularizedLineRestriction f D v) univ := fun z _ => hmer z
  have hpunctured : normalFormLineRestriction f D v =ᶠ[𝓝[≠] z₀] fun z => h (z • v) :=
    (hm.toMeromorphicNFOn_eq_self_on_nhdsNE (mem_univ z₀)).trans
      (hcompare.filter_mono nhdsWithin_le_nhds)
  have hnf := normalFormLineRestriction_meromorphicNFOn
    (f := f) (D := D) (v := v) (mem_univ z₀)
  have hfull := (hnf.eventuallyEq_nhdsNE_iff_eventuallyEq_nhds hhol.meromorphicNFAt).mp hpunctured
  exact ⟨hhol.congr hfull.symm, hfull.eq_of_nhds⟩

/-- A local bound for a continuous multiple on the dense domain passes to the
punctured line. That multiple has nonnegative order on the line. -/
theorem meromorphicOrderAt_mul_normalFormLineRestriction_nonneg_of_bounded
    (hDo : IsOpen D) (hD : Dense D) (hf : DifferentiableOn ℂ f D)
    (hmer : Meromorphic (regularizedLineRestriction f D v))
    {z₀ : ℂ} {q : (Fin m → ℂ) → ℂ} (hq : Continuous q)
    (hbound : ∃ C : ℝ, ∀ᶠ x in 𝓝[D] (z₀ • v), ‖q x * f x‖ ≤ C) :
    0 ≤ meromorphicOrderAt (fun z => q (z • v) * normalFormLineRestriction f D v z) z₀ := by
  obtain ⟨C, hC⟩ := hbound
  obtain ⟨N, hN, hNC⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hC
  obtain ⟨W, hWN, hW, hz₀⟩ := mem_nhds_iff.mp hN
  have hWC : W ∩ D ⊆ {x | ‖q x * f x‖ ≤ C} :=
    fun _ hx => hNC ⟨hWN hx.1, hx.2⟩
  let R := regularDomain f D
  have hO : IsOpen (W ∩ R) := hW.inter (isOpen_regularDomain hDo)
  have hcont : ContinuousOn (fun x => ‖q x * regularization f D x‖) R :=
    (hq.continuousOn.mul (differentiableOn_regularization hDo hD hf).continuousOn).norm
  have hB (x : Fin m → ℂ) (hx : x ∈ W) : ‖q x * regularization f D x‖ ≤ max C 0 := by
    by_cases hR : x ∈ R
    · have hcl := hD.open_subset_closure_inter hO ⟨hx, hR⟩
      refine ContinuousWithinAt.closure_le hcl ((hcont x hR).mono fun _ hy => hy.1.2)
        continuousWithinAt_const (fun y hy => ?_)
      rw [regularization_of_mem hy.2]
      exact (show ‖q y * f y‖ ≤ C from hWC ⟨hy.1.1, hy.2⟩).trans (le_max_left _ _)
    · have hxD : x ∉ D := fun h => hR (Or.inl h)
      have hdata : ¬ ∃ d : Set (Fin m → ℂ) × ((Fin m → ℂ) → ℂ) × ((Fin m → ℂ) → ℂ),
          IsClearingData f D d.1 d.2.1 d.2.2 ∧ x ∈ d.1 ∧ d.2.1 x ≠ 0 :=
        fun h => hR (Or.inr h)
      simp [regularization, hxD, hdata]
  have hline : Continuous (fun z : ℂ => z • v) := continuous_id.smul continuous_const
  have hm : MeromorphicOn (regularizedLineRestriction f D v) univ := fun z _ => hmer z
  have hnorm := hm.toMeromorphicNFOn_eq_self_on_nhdsNE (mem_univ z₀)
  let G := fun z : ℂ => q (z • v) * normalFormLineRestriction f D v z
  have hG : ∀ᶠ z in 𝓝[≠] z₀, ‖G z‖ ≤ max C 0 := by
    filter_upwards [nhdsWithin_le_nhds ((hW.preimage hline).mem_nhds hz₀), hnorm] with z hz hn
    change ‖q (z • v) * normalFormLineRestriction f D v z‖ ≤ max C 0
    rw [show normalFormLineRestriction f D v z = regularizedLineRestriction f D v z from hn]
    exact hB _ hz
  change 0 ≤ meromorphicOrderAt G z₀
  by_contra! hneg
  have htop : Tendsto (fun z => ‖G z‖) (𝓝[≠] z₀) atTop :=
    tendsto_norm_atTop_iff_cobounded.mpr (tendsto_cobounded_of_meromorphicOrderAt_neg hneg)
  obtain ⟨_, hlarge, hsmall⟩ := ((htop.eventually_ge_atTop (max C 0 + 1)).and hG).exists
  linarith

/-- Boundedness after multiplication by a transverse linear form vanishing at
the line point bounds the pole order there by one. -/
theorem meromorphicOrderAt_normalFormLineRestriction_ge_neg_one_of_bounded
    (hDo : IsOpen D) (hD : Dense D) (hf : DifferentiableOn ℂ f D)
    (hmer : Meromorphic (regularizedLineRestriction f D v))
    {z₀ : ℂ} (ℓ : (Fin m → ℂ) →ₗ[ℂ] ℂ) (hv : ℓ v ≠ 0)
    (hbound : ∃ C : ℝ, ∀ᶠ x in 𝓝[D] (z₀ • v), ‖ℓ (x - z₀ • v) * f x‖ ≤ C) :
    (-1 : WithTop ℤ) ≤ meromorphicOrderAt (normalFormLineRestriction f D v) z₀ := by
  have hc : Continuous (fun x => ℓ (x - z₀ • v)) :=
    ℓ.toContinuousLinearMap.continuous.comp (continuous_id.sub continuous_const)
  have hb := meromorphicOrderAt_mul_normalFormLineRestriction_nonneg_of_bounded hDo hD hf hmer hc hbound
  have heq (z : ℂ) : ℓ (z • v - z₀ • v) = ℓ v * (z - z₀) := by
    rw [← sub_smul, map_smul, smul_eq_mul, mul_comm]
  simp only [heq] at hb
  let F := normalFormLineRestriction f D v
  have hF : MeromorphicAt F z₀ :=
    (normalFormLineRestriction_meromorphicNFOn (f := f) (D := D) (v := v) (mem_univ z₀)).meromorphicAt
  have hl : AnalyticAt ℂ (fun z : ℂ => z - z₀) z₀ := analyticAt_id.sub analyticAt_const
  have horder : meromorphicOrderAt (fun z => ℓ v * (z - z₀)) z₀ = 1 := by
    change meromorphicOrderAt ((fun _ : ℂ => ℓ v) * (fun z => z - z₀)) z₀ = 1
    simpa only [meromorphicOrderAt_id_sub_const] using
      (meromorphicOrderAt_mul_of_ne_zero (f := fun z => z - z₀)
        (analyticAt_const : AnalyticAt ℂ (fun _ : ℂ => ℓ v) z₀) hv)
  change 0 ≤ meromorphicOrderAt ((fun z => ℓ v * (z - z₀)) * F) z₀ at hb
  have hq : MeromorphicAt (fun z => ℓ v * (z - z₀)) z₀ :=
    (analyticAt_const.mul hl).meromorphicAt
  rw [meromorphicOrderAt_mul hq hF, horder] at hb
  by_cases ht : meromorphicOrderAt F z₀ = ⊤
  · exact ht ▸ le_top
  · change (-1 : WithTop ℤ) ≤ meromorphicOrderAt F z₀
    change 0 ≤ 1 + meromorphicOrderAt F z₀ at hb
    lift meromorphicOrderAt F z₀ to ℤ using ht with k hk
    change (↑(0 : ℤ) : WithTop ℤ) ≤ ↑(1 + k : ℤ) at hb
    change (↑(-1 : ℤ) : WithTop ℤ) ≤ ↑k
    have hk' := WithTop.coe_le_coe.mp hb
    exact WithTop.coe_le_coe.mpr (by omega)

end Langlands.Analysis.Meromorphic
