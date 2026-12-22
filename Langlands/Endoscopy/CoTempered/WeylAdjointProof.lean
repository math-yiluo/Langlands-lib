import Langlands.Endoscopy.CoTempered.WeylAdjoint
import Langlands.Endoscopy.CoTempered.MaximalReflectionProof
import Langlands.Representation.Plancherel.NormalizedIwasawaPush
import Langlands.Representation.Smooth.Transfer.PullbackProof

/-! # Change of variables for the inverse Weyl representative -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered.ReflectionAdjoint
open MeasureTheory Aubert.General GenericIntertwining MaximalReflection
open Plancherel.LeviInvariantIwasawaExchange
open scoped ComplexConjugate ENNReal

universe u v

variable {G : Type u} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
  [NonarchimedeanGroup G] {D : Parabolic G} {V : Type v} [AddCommGroup V] [Module ℂ V]

section Exchange
variable [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  {K : Subgroup G} (ν : Measure G) [ν.IsHaarMeasure]
  {w : Lift D D} [MeasurableSpace D.M] [BorelSpace D.M]
  [MeasurableSpace D.N] [BorelSpace D.N]
  [MeasurableSpace w.domain] [MeasurableSpace (reverseDomain w)]
  {dm : Measure D.M} [dm.IsHaarMeasure] [SFinite dm] {dn : Measure D.N} [dn.IsHaarMeasure]
  {μ : Measure w.domain} {μ' : Measure (reverseDomain w)}
  (H : Geometry K w dm dn μ μ')

include H in
private theorem lintegral_translate (F : G → ℝ≥0∞) (hF : Measurable F)
    (hM : ∀ (m : D.M) x, F ((m : G) * x) = F x) :
    (∫⁻ k in (K : Set G), ∫⁻ n : D.N, F (w.rep⁻¹ * ((n : G) * k)) ∂dn ∂ν) =
      ∫⁻ k in (K : Set G), ∫⁻ n : D.N, F ((n : G) * k) ∂dn ∂ν := by
  let : LocallyCompactSpace D.N := D.closed.locallyCompactSpace
  let : SecondCountableTopology D.N := TopologicalSpace.Subtype.secondCountableTopology (D.N : Set G)
  let : dm.IsMulRightInvariant := H.leviRight
  let L : OpenSubgroup G := ⟨K, H.isOpen⟩
  have fac : ∀ x : G, ∃ m : D.M, ∃ n : D.N, ∃ k ∈ L, x = (m : G) * n * k := by
    intro x
    obtain ⟨p, k, rfl⟩ := H.iwasawa x
    refine ⟨D.split.projection p, ⟨_, D.split.projection_inv_mul_mem p⟩, k, k.2, ?_⟩
    change (p : G) * k = (D.split.projection p : G) * ((D.split.projection p : G)⁻¹ * p) * k
    rw [mul_inv_cancel_left]
  let c := normalizedIwasawaCutoff D.split L dm
  have hc : Measurable c := measurable_normalizedIwasawaCutoff D.split L dm
  have hc1 (x : G) : (∫⁻ m : D.M, c (w.rep * ((m : G) * x)) ∂dm) = 1 := by
    have hh := H.preserves.lintegral_comp (f := fun m : D.M => c ((m : G) * (w.rep * x)))
      (hc.comp (continuous_subtype_val.measurable.mul_const _))
    rw [lintegral_normalizedIwasawaCutoff_mul_left D.split L dm H.closed H.compact
      H.projection fac] at hh
    refine Eq.trans (lintegral_congr fun m => ?_) hh
    change c _ = c (w.rep * (m : G) * w.rep⁻¹ * (w.rep * x))
    simp [mul_assoc]
  have hleft (m : D.M) (x : G) : F (w.rep⁻¹ * ((m : G) * x)) = F (w.rep⁻¹ * x) := by
    rw [← hM (w.levi.symm m) (w.rep⁻¹ * x)]
    change _ = F (w.rep⁻¹ * (m : G) * w.rep * (w.rep⁻¹ * x))
    simp [mul_assoc]
  have hval : Measurable (fun n : D.N => (n : G)) := continuous_subtype_val.measurable
  have hm : Measurable (fun m : D.M => (m : G)) := continuous_subtype_val.measurable
  let A := iwasawaCompactMass L dm dn
  calc
    _ = A * ∫⁻ x, c x * F (w.rep⁻¹ * x) ∂ν :=
      lintegral_iwasawa_eq_normalizedCutoff D.split L dm dn H.closed H.compact H.projection
        fac (fun x => F (w.rep⁻¹ * x)) (hF.comp (measurable_const.mul measurable_id)) hleft
    _ = A * ∫⁻ x, c (w.rep * x) * F x ∂ν := by
      rw [← lintegral_mul_left_eq_self _ w.rep]
      simp_rw [inv_mul_cancel_left]
    _ = ∫⁻ k in (L : Set G), ∫⁻ m : D.M, ∫⁻ n : D.N,
          c (w.rep * ((m : G) * n * k)) * F ((m : G) * n * k) ∂dn ∂dm ∂ν :=
      (lintegral_iwasawa_eq_mass D.split L dm dn fac (fun g => c (w.rep * g) * F g)
        ((hc.comp (measurable_const.mul measurable_id)).mul hF)).symm
    _ = _ := by
      refine lintegral_congr fun k => ?_
      have hmn : Measurable (fun p : D.M × D.N => (p.1 : G) * p.2 * k) :=
        ((hm.comp measurable_fst).mul (hval.comp measurable_snd)).mul_const k
      rw [lintegral_lintegral_swap
        (((hc.comp (measurable_const.mul hmn)).mul (hF.comp hmn)).aemeasurable)]
      refine lintegral_congr fun n => ?_
      simp_rw [mul_assoc (G := G) _ (n : G) k, hM]
      rw [lintegral_mul_const _ (f := fun m : D.M => c (w.rep * ((m : G) * ((n : G) * k))))
        (hc.comp (measurable_const.mul (hm.mul_const _))), hc1, one_mul]

include H in
private theorem integral_translate (F : G → ℂ) (hF : Continuous F)
    (hM : ∀ (m : D.M) x, F ((m : G) * x) = F x) :
    (∫ p : G × D.N, F (w.rep⁻¹ * ((p.2 : G) * p.1)) ∂(ν.restrict K).prod dn) =
      ∫ p : G × D.N, F ((p.2 : G) * p.1) ∂(ν.restrict K).prod dn := by
  let : LocallyCompactSpace D.N := D.closed.locallyCompactSpace
  let : SecondCountableTopology D.N := TopologicalSpace.Subtype.secondCountableTopology (D.N : Set G)
  let P := (ν.restrict K).prod dn
  let x (p : G × D.N) := (p.2 : G) * p.1
  have hx : Continuous x := (continuous_subtype_val.comp continuous_snd).mul continuous_fst
  have h₁ : Measurable (fun p => F (w.rep⁻¹ * x p)) := (hF.comp (continuous_const.mul hx)).measurable
  have h₂ : Measurable (fun p => F (x p)) := (hF.comp hx).measurable
  have e : P.map (fun p => F (w.rep⁻¹ * x p)) = P.map (fun p => F (x p)) := by
    refine Measure.ext_of_lintegral _ fun φ hφ => ?_
    rw [lintegral_map hφ h₁, lintegral_map hφ h₂]
    unfold P
    rw [lintegral_prod (fun p => φ (F (w.rep⁻¹ * x p))) (hφ.comp h₁).aemeasurable,
        lintegral_prod (fun p => φ (F (x p))) (hφ.comp h₂).aemeasurable]
    exact lintegral_translate ν H (fun g => φ (F g)) (hφ.comp hF.measurable)
      (fun m g => congrArg φ (hM m g))
  have a := integral_map (μ := P) h₁.aemeasurable (f := id) measurable_id.aestronglyMeasurable
  have b := integral_map (μ := P) h₂.aemeasurable (f := id) measurable_id.aestronglyMeasurable
  exact a.symm.trans ((congrArg (fun ρ : Measure ℂ => ∫ z, id z ∂ρ) e).trans b)

end Exchange

section Sections
variable {σ τ : Representation ℂ D.M V} {b : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ}

omit [LocallyCompactSpace G] [NonarchimedeanGroup G] in
private theorem smooth_test (hs : IsSmooth σ)
    (h : ∀ m v v', b (σ m v) (τ m v') = b v v') (v : V) :
    b v ∈ smoothVectors τ.dual := by
  obtain ⟨L, hL⟩ := hs v
  refine ⟨L, fun k => ?_⟩
  apply LinearMap.ext
  intro y
  change b v (τ (k : D.M)⁻¹ y) = b v y
  have hv : σ (k : D.M) v = v := hL k
  rw [← h (k : D.M) v (τ (k : D.M)⁻¹ y), Representation.self_inv_apply, hv]

private theorem eval_n (hu : IsUnimodularModulus D.N D.closed)
    (f : D.sections σ) (n : D.N) (x : G) : D.eval σ f ((n : G) * x) = D.eval σ f x := by
  have hh := eval_cov σ f ⟨n, D.split.unipotent_le n.property⟩ x
  change D.eval σ f ((n : G) * x) =
    (HaarModulus.closedHalfCharacter D.N D.closed D.P D.split.le_normalizer
      ⟨n, D.split.unipotent_le n.property⟩ : ℂ) •
        σ (D.split.projection ⟨n, D.split.unipotent_le n.property⟩) (D.eval σ f x) at hh
  rw [closedHalfCharacter_unipotent D.split D.closed hu n,
    D.split.projection_unipotent, map_one, Units.val_one, one_smul] at hh
  exact hh

private theorem eval_m (f : D.sections σ) (m : D.M) (x : G) :
    D.eval σ f ((m : G) * x) = (D.half.toMonoidHom (Subgroup.inclusion D.split.levi_le m) : ℂ) •
      σ m (D.eval σ f x) := by
  have hh := eval_cov σ f (Subgroup.inclusion D.split.levi_le m) x
  change D.eval σ f ((m : G) * x) =
    (D.half.toMonoidHom (Subgroup.inclusion D.split.levi_le m) : ℂ) •
    σ (D.split.projection (Subgroup.inclusion D.split.levi_le m)) (D.eval σ f x) at hh
  have hp : D.split.projection (Subgroup.inclusion D.split.levi_le m) = m :=
    D.split.projection_levi m
  rwa [hp] at hh

omit [LocallyCompactSpace G] [NonarchimedeanGroup G] in
private theorem scalar_test [MeasurableSpace D.N] {dn : Measure D.N} {x : G}
    [MeasurableSpace (WeylQuotient D.N D.N x)] {μ : Measure (WeylQuotient D.N D.N x)}
    (hq : MeasurePreserving (fun n : D.N => (Quotient.mk _ n : WeylQuotient D.N D.N x)) dn μ)
    {f : G → V} {k : G} {v : V} (h : HasWeylIntegral σ D.N D.N x μ f k v)
    (ℓ : SmoothDual σ) :
    Integrable (fun n : D.N => ℓ.val (f (x⁻¹ * n * k))) dn ∧
      (∫ n : D.N, ℓ.val (f (x⁻¹ * n * k)) ∂dn) = ℓ.val v := by
  obtain ⟨F, hF, hi⟩ := h
  simp_rw [← hF]
  refine ⟨hq.integrable_comp_of_integrable (hi ℓ).1, ?_⟩
  have hm := (hi ℓ).1.aestronglyMeasurable
  rw [← hq.map_eq] at hm
  rw [← integral_map hq.measurable.aemeasurable hm, hq.map_eq]
  exact (hi ℓ).2

end Sections

set_option maxHeartbeats 900000 in
/-- The two weak integrals give adjoint operators on the compact model. -/
theorem weylAdjoint : WeylAdjointStatement.{u,v} := by
  intro G _ _ _ _ _ _ _ V _ _ D K ν _ w _ _ _ _ _ _ dm _ _ dn _ μ μ' σ τ b J J' H
    hs ht hb hi hj hj' f g
  let : LocallyCompactSpace D.N := D.closed.locallyCompactSpace
  let : SecondCountableTopology D.N := TopologicalSpace.Subtype.secondCountableTopology (D.N : Set G)
  let Θ (x : G) := b (D.eval σ f x) (D.eval (w.act τ) g (w.rep * x))
  have hM (m : D.M) (x : G) : Θ ((m : G) * x) = Θ x := by
    have he : w.rep * ((m : G) * x) = (w.levi m : G) * (w.rep * x) := by
      change _ = w.rep * (m : G) * w.rep⁻¹ * (w.rep * x)
      simp [mul_assoc]
    have ha : w.act τ (w.levi m) = τ m := congrArg τ (w.levi.symm_apply_apply m)
    unfold Θ
    rw [eval_m, he, eval_m g, ha, map_smulₛₗ b, LinearMap.smul_apply, map_smul, smul_smul,
      H.reciprocal, one_smul, hi]
  obtain ⟨A, hA⟩ := exists_open_fixed σ f
  obtain ⟨B, hB⟩ := exists_open_fixed (w.act τ) g
  have hopen : IsOpen ((A.toSubgroup ⊓ B.toSubgroup : Subgroup G) : Set G) :=
    A.isOpen.inter B.isOpen
  have hr (x y : G) (hy : y ∈ A.toSubgroup ⊓ B.toSubgroup) : Θ (x * y) = Θ x := by
    unfold Θ
    rw [← mul_assoc, hA x ⟨y, hy.1⟩, hB (w.rep * x) ⟨y, hy.2⟩]
  have hc := continuous_of_mul_right_invariant hopen Θ hr
  have rev (m : D.M) (v v' : V) : b (τ m v) (σ m v') = b v v' := by
    rw [← hb.1, hi, hb.1]
  have hwt : IsSmooth (w.act σ) := isSmooth_comp w.levi.symm.toMonoidHom w.levi.symm.continuous hs
  have left (k : G) :
      Integrable (fun n : D.N => Θ (w.rep⁻¹ * ((n : G) * k))) dn ∧
        (∫ n : D.N, Θ (w.rep⁻¹ * ((n : G) * k)) ∂dn) =
          b (D.eval (w.act σ) (J f) k) (D.eval (w.act τ) g k) := by
    let y := D.eval (w.act τ) g k
    obtain ⟨ha, he⟩ := scalar_test H.forward (hj f k) ⟨b y, smooth_test ht rev y⟩
    change Integrable (fun n : D.N => b y (D.eval σ f (w.rep⁻¹ * n * k))) dn at ha
    change (∫ n : D.N, b y (D.eval σ f (w.rep⁻¹ * n * k)) ∂dn) =
      b y (D.eval (w.act σ) (J f) k) at he
    have hf : (fun n : D.N => Θ (w.rep⁻¹ * ((n : G) * k))) =
        fun n : D.N => conj (b y (D.eval σ f (w.rep⁻¹ * n * k))) := by
      funext n
      unfold Θ
      rw [mul_inv_cancel_left, eval_n H.unimodular g, hb.1, mul_assoc]
    rw [hf]
    refine ⟨ha.mono (Complex.continuous_conj.comp_aestronglyMeasurable ha.aestronglyMeasurable)
      (ae_of_all _ fun n => by rw [Complex.norm_conj]), ?_⟩
    rw [integral_conj, he, hb.1]
  have right (k : G) : Integrable (fun n : D.N => Θ ((n : G) * k)) dn ∧
      (∫ n : D.N, Θ ((n : G) * k) ∂dn) = b (D.eval σ f k) (D.eval τ (J' g) k) := by
    let y := D.eval σ f k
    have htest := smooth_test (τ := w.act τ) hwt (fun m => hi (w.levi.symm m)) y
    have he := scalar_test H.reverse (hj' g k) ⟨b y, htest⟩
    simp only [inv_inv, mul_assoc] at he
    unfold Θ
    simp_rw [eval_n H.unimodular f]
    exact he
  have il := integrable_iwasawaCoordinates (μ := ν) hopen H.isOpen H.compact
    (fun x => Θ (w.rep⁻¹ * x)) (fun x y hy => by rw [← mul_assoc, hr _ y hy])
    (fun k _ => (left k).1)
  have ir := integrable_iwasawaCoordinates (μ := ν) hopen H.isOpen H.compact Θ hr
    (fun k _ => (right k).1)
  have e := integral_translate ν H Θ hc hM
  rw [integral_prod _ il, integral_prod _ ir] at e
  simp_rw [fun k => (left k).2, fun k => (right k).2] at e
  exact e

end Langlands.Endoscopy.CoTempered.ReflectionAdjoint
