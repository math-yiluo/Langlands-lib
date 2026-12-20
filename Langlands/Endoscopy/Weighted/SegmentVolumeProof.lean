import Langlands.Endoscopy.Weighted.SegmentVolume
import Langlands.LinearAlgebra.GMFamilyGramCoordinates
import Langlands.LinearAlgebra.GMFamilyGramVolume
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

/-! # Projected volume by slicing parallel to the added segment -/

noncomputable section
open Classical Module MeasureTheory Set
open scoped Pointwise RealInnerProductSpace ENNReal

namespace Langlands.Endoscopy.Weighted.ChamberWeight
open GMFamily

universe u v

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {I : Type v} [Finite I] {Ω : Type}

private theorem interval_gain {s : Set ℝ} (hc : IsCompact s) (hv : Convex ℝ s)
    (hne : s.Nonempty) {d : ℝ} (hd : 0 ≤ d) :
    volume (s + Icc 0 d) = volume s + ENNReal.ofReal d := by
  have he := eq_Icc_of_connected_compact ⟨hne, hv.isPreconnected⟩ hc
  have hle : sInf s ≤ sSup s := csInf_le_csSup hne hc.bddBelow hc.bddAbove
  have hsum : s + Icc 0 d = Icc (sInf s) (sSup s + d) := by
    conv_lhs => rw [he]
    ext r
    constructor
    · rintro ⟨a, ⟨ha, ha'⟩, b, ⟨hb, hb'⟩, rfl⟩
      exact ⟨by linarith, by linarith⟩
    · rintro ⟨hr, h⟩
      by_cases h' : r ≤ sSup s
      · exact ⟨r, ⟨hr, h'⟩, 0, left_mem_Icc.mpr hd, add_zero r⟩
      · exact ⟨sSup s, right_mem_Icc.mpr hle, r - sSup s, ⟨by linarith, by linarith⟩,
          by ring⟩
  rw [hsum, Real.volume_Icc, show sSup s + d - sInf s = sSup s - sInf s + d by ring,
    ENNReal.ofReal_add (sub_nonneg.mpr hle) hd, ← Real.volume_Icc, ← he]

omit [FiniteDimensional ℝ E] in
private theorem fiber_gain {K : Set (E × ℝ)} (hc : IsCompact K) (hv : Convex ℝ K)
    {d : ℝ} (hd : 0 ≤ d) (z : E) :
    volume (Prod.mk z ⁻¹' (K + (fun r : ℝ => ((0 : E), r)) '' Icc 0 d)) =
      volume (Prod.mk z ⁻¹' K) + (Prod.fst '' K).indicator (fun _ => ENNReal.ofReal d) z := by
  have he : Prod.mk z ⁻¹' (K + (fun r : ℝ => ((0 : E), r)) '' Icc 0 d) =
      (Prod.mk z ⁻¹' K) + Icc 0 d := by
    ext r
    constructor
    · rintro ⟨⟨y, a⟩, ha, _, ⟨b, hb, rfl⟩, h⟩
      change (y + 0, a + b) = (z, r) at h
      simp only [add_zero, Prod.mk.injEq] at h
      exact ⟨a, by rw [← h.1]; exact ha, b, hb, h.2⟩
    · rintro ⟨a, ha, b, hb, rfl⟩
      exact ⟨(z, a), ha, (0, b), ⟨b, hb, rfl⟩, Prod.ext (add_zero z) rfl⟩
  rw [he]
  by_cases hz : z ∈ Prod.fst '' K
  · rw [indicator_of_mem hz]
    apply interval_gain _ _ _ hd
    · exact (hc.image continuous_snd).of_isClosed_subset
        (hc.isClosed.preimage (Continuous.prodMk_right z)) fun r hr => ⟨(z, r), hr, rfl⟩
    · intro a ha b hb c e hc' he' hce
      have h := hv (show (z, a) ∈ K from ha) (show (z, b) ∈ K from hb) hc' he' hce
      change (c • z + e • z, c • a + e • b) ∈ K at h
      rwa [← add_smul, hce, one_smul] at h
    · obtain ⟨⟨y, r⟩, hr, rfl⟩ := hz
      exact ⟨r, hr⟩
  · have h : Prod.mk z ⁻¹' K = ∅ := eq_empty_iff_forall_notMem.mpr fun r hr =>
      hz ⟨(z, r), hr, rfl⟩
    simp [indicator_of_notMem hz, h]

private theorem vertical_gain [MeasurableSpace E] [BorelSpace E] {K : Set (E × ℝ)}
    (hc : IsCompact K) (hv : Convex ℝ K) {d : ℝ} (hd : 0 ≤ d) :
    volume.real (K + segment ℝ 0 (0, d)) = volume.real K + d * volume.real (Prod.fst '' K) := by
  have hseg : segment ℝ (0 : E × ℝ) (0, d) = (fun r : ℝ => ((0 : E), r)) '' Icc 0 d := by
    rw [← segment_eq_Icc hd, ← convexHull_pair, ← convexHull_pair]
    change _ = (LinearMap.inr ℝ E ℝ) '' _
    rw [LinearMap.image_convexHull, image_insert_eq, image_singleton, map_zero,
      LinearMap.inr_apply]
  have hp := hc.image continuous_fst
  have hs := hc.add (isCompact_Icc.image (Continuous.prodMk_right (0 : E)) :
    IsCompact ((fun r : ℝ => ((0 : E), r)) '' Icc 0 d))
  have hvol : volume (K + (fun r : ℝ => ((0 : E), r)) '' Icc 0 d) =
      volume K + ENNReal.ofReal d * volume (Prod.fst '' K) := by
    rw [Measure.volume_eq_prod, Measure.prod_apply hs.measurableSet,
      Measure.prod_apply hc.measurableSet]
    simp_rw [fiber_gain hc hv hd]
    rw [lintegral_add_left (measurable_measure_prodMk_left hc.measurableSet),
      lintegral_indicator hp.measurableSet, setLIntegral_const]
  rw [hseg, Measure.real, hvol,
    ENNReal.toReal_add hc.measure_lt_top.ne
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hp.measure_lt_top.ne),
    ENNReal.toReal_mul, ENNReal.toReal_ofReal hd]
  rfl

open Submodule

/-- Removing the component parallel to the projected direction. -/
private theorem residual (V : Submodule ℝ E) (x y : E) :
    V.starProjection y - (ℝ ∙ V.starProjection x).starProjection (V.starProjection y) =
      (V ⊓ (ℝ ∙ x)ᗮ : Submodule ℝ E).starProjection y := by
  let L := ℝ ∙ V.starProjection x
  have hL : L ≤ V := (span_singleton_le_iff_mem _ _).mpr (V.starProjection_apply_mem x)
  have hz := L.starProjection_apply_mem (V.starProjection y)
  have hV := V.sub_mem (V.starProjection_apply_mem y) (hL hz)
  have ho : V.starProjection y - L.starProjection (V.starProjection y) ∈ (ℝ ∙ x)ᗮ := by
    rw [mem_orthogonal_singleton_iff_inner_right, ← starProjection_eq_self_iff.mpr hV,
      ← V.inner_starProjection_left_eq_right]
    exact mem_orthogonal_singleton_iff_inner_right.mp
      (L.sub_starProjection_mem_orthogonal (V.starProjection y))
  symm
  refine eq_starProjection_of_mem_orthogonal ?_ ?_
  · exact ⟨hV, ho⟩
  rw [sub_sub_eq_add_sub, add_sub_right_comm]
  refine Submodule.add_mem _ (orthogonal_le inf_le_left (V.sub_starProjection_mem_orthogonal y)) ?_
  obtain ⟨c, hc⟩ := mem_span_singleton.mp hz
  rw [← hc]
  intro z hz'
  rw [real_inner_smul_right, ← V.inner_starProjection_left_eq_right,
    starProjection_eq_self_iff.mpr hz'.1, mem_orthogonal_singleton_iff_inner_left.mp hz'.2,
    mul_zero]

/-- Isometric splitting along the normalized projected vector, with ordinary
product measure on the two coordinates. -/
private theorem split_coords [MeasurableSpace E] [BorelSpace E]
    (V : Submodule ℝ E) (x : E) (hx : V.starProjection x ≠ 0) :
    let W := V ⊓ (ℝ ∙ x)ᗮ
    ∃ e : V ≃ₗ[ℝ] W × ℝ, MeasurePreserving e ∧
      (∀ y : E, (e (V.orthogonalProjectionOnto y)).1 = W.orthogonalProjectionOnto y) ∧
      e (V.orthogonalProjectionOnto x) = (0, ‖V.starProjection x‖) := by
  let W := V ⊓ (ℝ ∙ x)ᗮ
  let i : W →ₗ[ℝ] V := inclusion inf_le_left
  let n := ‖V.starProjection x‖
  have hn : n ≠ 0 := norm_ne_zero_iff.mpr hx
  let u := n⁻¹ • V.orthogonalProjectionOnto x
  have hu : n • u = V.orthogonalProjectionOnto x := smul_inv_smul₀ hn _
  have hun : ‖u‖ = 1 := by
    unfold u
    rw [norm_smul, Real.norm_eq_abs, abs_inv,
      abs_of_nonneg (show 0 ≤ n from norm_nonneg _)]
    exact inv_mul_cancel₀ hn
  have hor (z : W) : ⟪i z, u⟫ = 0 := by
    change ⟪(z : E), n⁻¹ • V.starProjection x⟫ = 0
    rw [real_inner_smul_right, ← V.inner_starProjection_left_eq_right,
      starProjection_eq_self_iff.mpr z.prop.1, mem_orthogonal_singleton_iff_inner_left.mp z.prop.2,
      mul_zero]
  let f : WithLp 2 (W × ℝ) →ₗᵢ[ℝ] V :=
    { toLinearMap := (i.coprod (LinearMap.toSpanSingleton ℝ V u)).comp
        (WithLp.linearEquiv 2 ℝ (W × ℝ)).toLinearMap
      norm_map' := by
        intro a
        change ‖i a.fst + a.snd • u‖ = ‖a‖
        apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
        rw [WithLp.prod_norm_sq_eq_of_L2, norm_add_sq_real, real_inner_smul_right, hor,
          norm_smul, hun, mul_one, mul_zero, mul_zero, add_zero]
        rfl }
  have hf : Function.Surjective f := by
    intro y
    obtain ⟨c, hc⟩ := mem_span_singleton.mp ((ℝ ∙ V.starProjection x).starProjection_apply_mem
      (V.starProjection (y : E)))
    refine ⟨WithLp.toLp 2 (W.orthogonalProjectionOnto y, c * n), ?_⟩
    change i (W.orthogonalProjectionOnto y) + (c * n) • u = y
    rw [mul_smul, hu]
    apply Subtype.ext
    change W.starProjection y + c • V.starProjection x = (y : E)
    rw [hc, ← residual V x, sub_add_cancel, starProjection_eq_self_iff.mpr y.prop]
  let F := LinearIsometryEquiv.ofSurjective f hf
  let e := F.symm.toLinearEquiv.trans (WithLp.linearEquiv 2 ℝ (W × ℝ))
  have he (z : W × ℝ) : e.symm z = i z.1 + z.2 • u := rfl
  refine ⟨e, (WithLp.volume_preserving_ofLp W ℝ).comp F.symm.measurePreserving, ?_, ?_⟩
  · intro y
    have hwu : W.orthogonalProjectionOnto (u : E) = 0 := by
      apply orthogonalProjectionOnto_eq_zero_iff.mpr
      intro z hz
      exact hor ⟨z, hz⟩
    let z := e (V.orthogonalProjectionOnto y)
    have hz : i z.1 + z.2 • u = V.orthogonalProjectionOnto y :=
      (he z).symm.trans (e.symm_apply_apply _)
    rw [← orthogonalProjectionOnto_starProjection_of_le (show W ≤ V from inf_le_left) y]
    change z.1 = W.orthogonalProjectionOnto (V.orthogonalProjectionOnto y : E)
    rw [← hz, Submodule.coe_add, Submodule.coe_smul_of_tower, map_add, map_smul, hwu,
      smul_zero, add_zero]
    exact (W.orthogonalProjectionOnto_mem_subspace_eq_self z.1).symm
  · apply e.symm.injective
    rw [e.symm_apply_apply, he]
    change V.orthogonalProjectionOnto x = i 0 + n • u
    rw [map_zero, zero_add, hu]

omit [FiniteDimensional ℝ E] [Finite I] in
private theorem ends_hull {F : Type*} [AddCommGroup F] [Module ℝ F]
    (p : E →ₗ[ℝ] F) (Y : I → E) (x : E) (t : ℝ) :
    convexHull ℝ (range fun i => p (ends Y x t i)) =
      convexHull ℝ (range fun i => p (Y i)) + segment ℝ 0 (t • p x) := by
  have he : (range fun i => p (ends Y x t i)) =
      (range fun i => p (Y i)) + {0, t • p x} := by
    ext w
    constructor
    · rintro ⟨⟨i, _ | _⟩, rfl⟩
      · exact ⟨p (Y i), ⟨i, rfl⟩, 0, by simp, add_zero _⟩
      · exact ⟨p (Y i), ⟨i, rfl⟩, t • p x, by simp, by simp [ends]⟩
    · rintro ⟨_, ⟨i, rfl⟩, y, hy, rfl⟩
      rcases (show y = 0 ∨ y = t • p x by simpa using hy) with rfl | rfl
      · exact ⟨(i, false), by simp [ends]⟩
      · exact ⟨(i, true), by simp [ends]⟩
  rw [he, convexHull_add, convexHull_pair]

private theorem measure_hull_coords [MeasurableSpace E] [BorelSpace E]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasureSpace F] [BorelSpace F]
    (e : E ≃ₗ[ℝ] F) (he : MeasurePreserving e) (Y : I → E) :
    volume.real (convexHull ℝ (range Y)) =
      volume.real (convexHull ℝ (range fun i => e (Y i))) := by
  have hc := (finite_range Y).isCompact_convexHull ℝ
  have h := he.measure_preimage
    (hc.image e.toLinearMap.continuous_of_finiteDimensional).measurableSet.nullMeasurableSet
  change volume (e ⁻¹' (e '' convexHull ℝ (range Y))) = volume (e '' convexHull ℝ (range Y)) at h
  rw [preimage_image_eq _ e.injective] at h
  rw [range_comp' e Y]
  change _ = volume.real (convexHull ℝ (e.toLinearMap '' range Y))
  rw [← e.toLinearMap.image_convexHull]
  exact congrArg ENNReal.toReal h

omit [FiniteDimensional ℝ E] in
private theorem hull_gain_coords {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
    (q : E →ₗ[ℝ] F × ℝ) (r : E →ₗ[ℝ] F) (Y : I → E) (x : E) (t n : ℝ)
    (ht : 0 ≤ t) (hn : 0 ≤ n) (hfst : ∀ y, (q y).1 = r y) (hq : q x = (0, n)) :
    volume.real (convexHull ℝ (range fun i => q (ends Y x t i))) =
      volume.real (convexHull ℝ (range fun i => q (Y i))) + t * n *
        volume.real (convexHull ℝ (range fun i => r (Y i))) := by
  let K := convexHull ℝ (range fun i => q (Y i))
  have hK : Prod.fst '' K = convexHull ℝ (range fun i => r (Y i)) := by
    change (LinearMap.fst ℝ F ℝ) '' convexHull ℝ (range fun i => q (Y i)) = _
    rw [LinearMap.image_convexHull, ← range_comp']
    exact congrArg (fun g : I → F => convexHull ℝ (range g)) (funext fun i => hfst (Y i))
  rw [ends_hull, hq, Prod.smul_mk, smul_zero, smul_eq_mul, ← hK]
  have hc : IsCompact K := (finite_range _).isCompact_convexHull ℝ
  exact vertical_gain hc (convex_convexHull ℝ _) (mul_nonneg ht hn)

private theorem hull_gain [MeasurableSpace E] [BorelSpace E] (V : Submodule ℝ E)
    (Y : I → E) (x : E) (t : ℝ) (ht : 0 ≤ t) :
    let W := V ⊓ (ℝ ∙ x)ᗮ
    let p := V.orthogonalProjectionOnto.toLinearMap
    volume.real (convexHull ℝ (range fun i => p (ends Y x t i))) =
      volume.real (convexHull ℝ (range fun i => p (Y i))) + t * ‖V.starProjection x‖ *
        volume.real (convexHull ℝ (range fun i => W.orthogonalProjectionOnto (Y i))) := by
  intro W p
  by_cases hx : V.starProjection x = 0
  · have h : p x = 0 := Subtype.ext hx
    rw [ends_hull, h, hx]
    simp
  obtain ⟨e, he, hfst, hx'⟩ := split_coords V x hx
  refine (measure_hull_coords e he (fun i => p (ends Y x t i))).trans ?_
  refine (hull_gain_coords (e.toLinearMap.comp p) W.orthogonalProjectionOnto.toLinearMap
    Y x t ‖V.starProjection x‖ ht (norm_nonneg _) hfst hx').trans ?_
  exact congrArg (fun m : ℝ => m + t * ‖V.starProjection x‖ *
    volume.real (convexHull ℝ (range fun i => W.orthogonalProjectionOnto (Y i))))
      (measure_hull_coords e he (fun i => p (Y i))).symm

/-- Volume increment of the projected hull in a single direction. -/
theorem oneSegment : OneSegmentStatement.{u, v} := by
  intro E _ _ _ V I _ Y x t ht
  let : MeasurableSpace E := borel E
  let : BorelSpace E := ⟨rfl⟩
  exact hull_gain V Y x t ht

/-- Factor out the first projected length, including the zero column case. -/
private theorem gram_insert (V : Submodule ℝ E) (x : Ω → E) (s : Finset Ω) (a : Ω)
    (ha : a ∉ s) :
    gramVolume (fun j : (insert a s : Finset Ω) => V.starProjection (x j)) =
      ‖V.starProjection (x a)‖ *
        gramVolume (fun j : s => (V ⊓ (ℝ ∙ x a)ᗮ : Submodule ℝ E).starProjection (x j)) := by
  let u : PUnit.{1} → E := fun _ => V.starProjection (x a)
  let w : s → E := fun i => V.starProjection (x i)
  let e : PUnit.{1} ⊕ ↥s ≃ ↥(insert a s : Finset Ω) :=
    (Equiv.sumComm _ _).trans ((Equiv.optionEquivSumPUnit ↥s).symm.trans
      (Finset.subtypeInsertEquivOption ha).symm)
  have he : (fun j : (insert a s : Finset Ω) => V.starProjection (x j)) ∘ e =
      Sum.elim u w := by
    funext j
    rcases j with ⟨⟩ | i <;> rfl
  rw [← gramVolume_reindex e, he]
  by_cases hx : V.starProjection (x a) = 0
  · have h : gramVolume (Sum.elim u w) = 0 := by
      by_contra h'
      exact ((gramVolume_ne_zero_iff _).mp h').ne_zero (Sum.inl PUnit.unit) hx
    rw [h, hx, norm_zero, zero_mul]
  have hu : gramVolume u = ‖V.starProjection (x a)‖ := by
    rw [gramVolume_eq_sqrt_det, Matrix.det_unique, Matrix.gram_apply, real_inner_self_eq_norm_sq,
      Real.sqrt_sq (norm_nonneg _)]
  rw [gramVolume_sumElim_sub_starProjection (ℝ ∙ V.starProjection (x a)) u
    (fun _ => mem_span_singleton_self _) (linearIndependent_unique_iff.mpr hx)
    (by rw [Fintype.card_unique, finrank_span_singleton hx]) w, hu]
  exact congrArg (fun v : s → E => ‖V.starProjection (x a)‖ * gramVolume v)
    (funext fun j => residual V (x a) (x j))

private theorem piece_insert (V : Submodule ℝ E) (Y : I → E) (x : Ω → E)
    (t : Ω → ℝ) (s : Finset Ω) (a : Ω) (ha : a ∉ s) :
    piece V Y x t (insert a s) =
      t a * ‖V.starProjection (x a)‖ * piece (V ⊓ (ℝ ∙ x a)ᗮ) Y x t s := by
  unfold piece
  rw [gram_insert V x s a ha, Finset.prod_insert ha, Finset.coe_insert, image_insert_eq,
    Submodule.span_insert, ← Submodule.inf_orthogonal, ← inf_assoc]
  ring

omit [FiniteDimensional ℝ E] [Finite I] in
private theorem corners_insert (Y : I → E) (x : Ω → E) (t : Ω → ℝ)
    (A : Finset Ω) (a : Ω) (ha : a ∉ A) :
    range (corners Y x t (insert a A)) = range (ends (corners Y x t A) (x a) (t a)) := by
  have hn (s : Finset Ω) : a ∉ A ∩ s := fun h => ha (Finset.mem_inter.mp h).1
  ext z
  constructor
  · rintro ⟨⟨i, s⟩, rfl⟩
    by_cases h : a ∈ s
    · refine ⟨((i, s), true), ?_⟩
      simp only [ends, ↓reduceIte, corners, Finset.insert_inter_of_mem h, Finset.sum_insert (hn s)]
      abel
    · exact ⟨((i, s), false), by simp [ends, corners, Finset.insert_inter_of_notMem h]⟩
  · rintro ⟨⟨⟨i, s⟩, _ | _⟩, rfl⟩
    · refine ⟨(i, s.erase a), ?_⟩
      simp only [ends, Bool.false_eq_true, ↓reduceIte, corners,
        Finset.insert_inter_of_notMem (Finset.notMem_erase a s), Finset.inter_erase,
        Finset.erase_eq_of_notMem (hn s)]
    · refine ⟨(i, insert a s), ?_⟩
      simp only [ends, ↓reduceIte, corners, ← Finset.insert_inter_distrib,
        Finset.sum_insert (hn s)]
      abel

private theorem weight_range_eq {J : Type*} [Finite J] (V : Submodule ℝ E)
    (Y : I → E) (Z : J → E) (h : range Y = range Z) :
    projectedWeight V Y = projectedWeight V Z := by
  simp only [projectedWeight, arthurWeight, range_comp' V.orthogonalProjectionOnto, h]

/-- The finite sum is obtained by splitting subsets according to the last index. -/
theorem segments : SegmentsStatement.{u, v} := by
  intro E _ _ _ V I _ Y Ω _ x t A ht
  induction A using Finset.induction_on generalizing V with
  | empty =>
    have h : range (corners Y x t ∅) = range Y := by
      ext y
      constructor
      · rintro ⟨⟨i, s⟩, rfl⟩
        exact ⟨i, by simp [corners]⟩
      · rintro ⟨i, rfl⟩
        exact ⟨(i,∅), by simp [corners]⟩
    rw [weight_range_eq _ _ _ h]
    simp [piece, gramVolume]
  | @insert a A ha ih =>
    have ht' : ∀ i ∈ A, 0 ≤ t i := fun i hi => ht i (Finset.mem_insert_of_mem hi)
    rw [weight_range_eq _ _ _ (corners_insert Y x t A a ha),
      oneSegment E V _ (corners Y x t A) (x a) (t a) (ht a (Finset.mem_insert_self _ _)),
      ih V ht', ih _ ht', Finset.sum_powerset_insert ha, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun s hs => ?_
    exact (piece_insert V Y x t s a (fun h => ha (Finset.mem_powerset.mp hs h))).symm

/-- Projected volume formulas for one segment and for a finite family. -/
theorem segmentVolume : SegmentVolumeStatement.{u, v} := ⟨oneSegment, segments⟩

end Langlands.Endoscopy.Weighted.ChamberWeight
