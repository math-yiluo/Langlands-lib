import Langlands.Covering.KazhdanPatterson.KPDiscreteWordDetectionStatement
import Langlands.Covering.KazhdanPatterson.KPSignedPacketMomentProof
import Langlands.Covering.KazhdanPatterson.KPDiscreteSquareSeparation
import Langlands.Covering.KazhdanPatterson.KPDiscreteManifoldMomentReductionProof

noncomputable section
set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open _root_.MeasureTheory Langlands.Analysis Langlands.Analysis.OperatorIdeals Langlands.Archimedean
open Langlands.Global Langlands.Automorphic Langlands.Unramified RankTwoMoments
open scoped _root_.InnerProductSpace ContDiff Manifold Classical

private theorem split_signed_zero {A B : Type} {a : A → ℂ} {b : B → ℂ}
    (h : HasSum (Sum.elim a (fun j => -b j)) 0) : HasSum a (∑' j, b j) := by
  have ha : Summable a := h.summable.comp_injective Sum.inl_injective
  have hb : Summable (fun j => -b j) := h.summable.comp_injective Sum.inr_injective
  have he := (HasSum.sum (f := Sum.elim a (fun j => -b j)) ha.hasSum hb.hasSum).unique h
  rw [tsum_neg, ← sub_eq_add_neg, sub_eq_zero] at he
  exact he ▸ ha.hasSum

private theorem positive_term {I : Type} {f : I → ℝ} {r : ℝ} (hs : HasSum f r)
    (hn : ∀ i, 0 ≤ f i) (i : I) (hi : 0 < f i) : 0 < r :=
  hi.trans_le ((hs.summable.le_tsum i (fun j _ => hn j)).trans_eq hs.tsum_eq)

private theorem trace_real_columns {V κ : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [CompleteSpace V] (b : HilbertBasis κ ℂ V) (A : V →L[ℂ] V)
    (ht : IsTraceClass (A.adjoint.comp A)) :
    HasSum (fun j => ‖A (b j)‖ ^ 2) (operatorTrace (A.adjoint.comp A)).re := by
  have hd (j : κ) : ⟪b j, (A.adjoint.comp A) (b j)⟫_ℂ = (‖A (b j)‖ ^ 2 : ℝ) := by
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right,
      inner_self_eq_norm_sq_to_K, Complex.ofReal_pow]
    rfl
  obtain ⟨hs, h⟩ := operatorTraceBasis V _ κ b ht
  simp only [hd, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)] at hs
  rw [h, traceIn, tsum_congr hd, ← Complex.ofReal_tsum, Complex.ofReal_re]
  exact hs.hasSum

section Lie
variable {E M G V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] (J : ModelWithCorners ℝ E M)
  [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
  [ChartedSpace M G] [LieGroup J ∞ G] [MeasurableSpace G] [BorelSpace G]
  (μ : Measure G) [μ.IsHaarMeasure]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  (σ : G →* (V →L[ℂ] V)) (hc : IsContinuousRepresentation σ)

private theorem detect_column (v : V) (hv : v ≠ 0) :
    ∃ t, integratedManifoldTestAction J σ hc μ t v ≠ 0 := by
  let : IsTopologicalGroup G := topologicalGroup_of_lieGroup J ∞
  have := J.locallyCompactSpace
  have := ChartedSpace.locallyCompactSpace M G
  have h : Continuous (fun g => σ g v) := hc.comp (continuous_id.prodMk continuous_const)
  by_contra! hz
  have ha : (fun g => σ g v) =ᵐ[μ] fun _ => 0 := by
    apply ae_eq_zero_of_integral_contMDiff_smul_eq_zero J h.locallyIntegrable
    intro f hf hs
    let t : ManifoldTestFunction J G := ⟨fun g => (f g : ℂ),
      Complex.ofRealCLM.contDiff.contMDiff.comp hf, hs.comp_left Complex.ofReal_zero⟩
    have he := hz t
    rw [integratedManifoldTestAction_apply] at he
    simpa only [t, Complex.coe_smul] using he
  apply hv
  simpa using congrFun (Measure.eq_of_ae_eq ha h continuous_const) 1

/-- Real parts of integrated square traces are nonnegative, and positive for some test. -/
theorem KPManifoldTraceFactor.positive {q : ManifoldTestFunction J G → ℂ}
    (h : KPManifoldTraceFactor J μ q) : (∀ t, 0 ≤ (q t).re) ∧ ∃ t, 0 < (q t).re := by
  obtain ⟨H, add, ip, complete, ρ, hρ, _, hirr, ht⟩ := h
  let : Nontrivial H := hirr.1
  obtain ⟨κ, b, _⟩ := exists_hilbertBasis ℂ H
  have hs (t : ManifoldTestFunction J G) :
      HasSum (fun j => ‖integratedManifoldTestAction J ρ hρ μ t (b j)‖ ^ 2) (q t).re := by
    rw [(ht t).2]
    exact trace_real_columns b _ (ht t).1
  constructor
  · intro t
    rw [← (hs t).tsum_eq]
    exact tsum_nonneg (fun j => sq_nonneg _)
  obtain ⟨v, hv⟩ := exists_ne (0 : H)
  have hex : ∃ j, b.repr v j ≠ 0 := by
    by_contra! hz
    apply hv
    apply b.repr.injective
    rw [map_zero]
    exact lp.ext (funext hz)
  obtain ⟨j, -⟩ := hex
  have hb : b j ≠ 0 := norm_pos_iff.mp (by rw [b.orthonormal.norm_eq_one]; exact zero_lt_one)
  obtain ⟨t, hne⟩ := detect_column J μ ρ hρ (b j) hb
  exact ⟨t, positive_term (hs t) (fun _ => sq_nonneg _) j (pow_pos (norm_pos_iff.mpr hne) 2)⟩

end Lie

/-- Isolate both signed sums and then detect one positive cover term. -/
theorem kpDiscreteWordDetection : KPDiscreteWordDetectionStatement := by
  intro W I O A w₀ z x y hy s i c hc hc' E _ _ _ M _ J G _ _ _ _ _ _ _ _ μ _ Test P b hP h
  have hj (t : Test) : KPDiscreteWordFibre x (b t) y (@Subtype.val O s) := by
    refine ⟨Subtype.val_injective, fun j _ => ⟨?_, fun hj => ⟨⟨j, hj⟩, rfl⟩⟩⟩
    rintro ⟨j, rfl⟩
    exact j.property
  have hs (t : Test) : HasSum (fun k => (c k : ℂ) * P k t) (∑' j : s, b t j.val) := by
    obtain ⟨a, T, U, ha, hb, hline, hi, hp⟩ := h t
    apply split_signed_zero
    exact (kpSignedPacketMoment W I O A (↥s) w₀ y hy z x a (b t) T U ha hb hline i
      Subtype.val hi (hj t) _ (fun k => (hp k).symm) (fun _ => rfl)).hasSum
  refine ⟨hs, ?_⟩
  obtain ⟨k, hk⟩ := hc'
  obtain ⟨t, ht⟩ := ((hP k).positive J μ).2
  refine ⟨t, positive_term (Complex.hasSum_re (hs t)) ?_ k ?_⟩
  · intro j
    simpa only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      using mul_nonneg (hc j) (((hP j).positive J μ).1 t)
  · simpa only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      using mul_pos hk ht

end Langlands.KazhdanPatterson
