import Langlands.Covering.KazhdanPatterson.CoverInducingTrace

/-! # Finite central averaging in orbital kernels -/

noncomputable section

namespace Langlands.KazhdanPatterson.CoverInduced

open MeasureTheory Measure HarmonicAnalysis BaseChange.TwistedLocalDescent Filter _root_.Topology

universe u

variable {E G : Type u} [Group E] [Group G] (q : E →* G)

/-- The projection on an inverse image subgroup. -/
def subProj (P : Subgroup G) : P.comap q →* P where
  toFun p := ⟨q p.val, p.property⟩
  map_one' := Subtype.ext (map_one q)
  map_mul' x y := Subtype.ext (map_mul q x.val y.val)

theorem subProj_surj (hs : Function.Surjective q) (P : Subgroup G) :
    Function.Surjective (subProj q P) := by
  rintro ⟨p,hp⟩
  obtain ⟨x,rfl⟩ := hs p
  exact ⟨⟨x,hp⟩, rfl⟩

variable [TopologicalSpace E] [IsTopologicalGroup E] [TopologicalSpace G]

omit [IsTopologicalGroup E] in
theorem continuous_subProj (hc : Continuous q) (P : Subgroup G) :
    Continuous (subProj q P) := (hc.comp continuous_subtype_val).subtype_mk _

/-- A compactly supported test function descends by averaging on the fibers. -/
theorem exists_average [T2Space G] [Fintype q.ker] (hc : Continuous q) (ho : IsOpenMap q)
    (hs : Function.Surjective q) (f : SchwartzBruhat E) :
    ∃ b : SchwartzBruhat G, ∀ x, b (q x) = (Fintype.card q.ker : ℂ)⁻¹ *
      ∑ z : q.ker, f (z.val * x) := by
  classical
  let a := fun x => (Fintype.card q.ker : ℂ)⁻¹ * ∑ z : q.ker, f (z.val * x)
  have ha : IsLocallyConstant a := by
    refine (IsLocallyConstant.iff_eventually_eq _).mpr fun x => ?_
    have he (z : q.ker) : ∀ᶠ y in 𝓝 x, f (z.val * y) = f (z.val * x) :=
      (IsLocallyConstant.iff_eventually_eq _).mp
        (f.locallyConstant.comp_continuous (continuous_const.mul continuous_id)) x
    filter_upwards [eventually_all.mpr he] with y hy
    unfold a
    simp_rw [hy]
  choose s h using (show ∀ y, ∃ x, q x = y from hs)
  let b := fun y => a (s y)
  have hb (x : E) : b (q x) = a x := by
    let w : q.ker := ⟨s (q x) * x⁻¹, by simp [MonoidHom.mem_ker, h]⟩
    unfold b a
    congr 1
    refine Fintype.sum_equiv (Equiv.mulRight w) _ _ fun z => ?_
    change f (z.val * s (q x)) = f (z.val * (s (q x) * x⁻¹) * x)
    simp [mul_assoc]
  refine ⟨⟨b, ?_, ?_⟩, hb⟩
  · intro U
    have he : b ∘ q = a := funext hb
    have hpre : IsOpen (q ⁻¹' (b ⁻¹' U)) := by
      rw [← Set.preimage_comp, he]
      exact ha U
    simpa only [Set.image_preimage_eq _ hs] using ho _ hpre
  · refine HasCompactSupport.intro (f.hasCompactSupport.image hc) fun y hy => ?_
    obtain ⟨x,rfl⟩ := hs y
    rw [hb]
    unfold a
    refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun z _ => image_eq_zero_of_notMem_tsupport ?_)
    exact fun hz => hy ⟨_, hz, by rw [map_mul, show q z.val = 1 from z.property, one_mul]⟩

theorem integral_average [MeasurableSpace E] [BorelSpace E] [MeasurableSpace G] [BorelSpace G]
    (hc : Continuous q) (μ : Measure E) [μ.IsHaarMeasure] {Z : Type u} [Fintype Z] [Nonempty Z]
    (z : Z → E) {f : E → ℂ} {b : G → ℂ} (hf : Integrable f μ)
    (hb : Measurable b) (he : ∀ x, b (q x) = (Fintype.card Z : ℂ)⁻¹ * ∑ i, f (z i * x)) :
    ∫ y, b y ∂(μ.map q) = ∫ x, f x ∂μ := by
  have hi (i : Z) : Integrable (fun x => f (z i * x)) μ := by
    have h := measurePreserving_mul_left μ (z i)
    have hm : Integrable f (μ.map (z i * ·)) := by rwa [h.map_eq]
    exact (integrable_map_measure hm.aestronglyMeasurable h.measurable.aemeasurable).mp hm
  rw [integral_map hc.measurable.aemeasurable hb.aestronglyMeasurable]
  simp_rw [he]
  rw [integral_const_mul, integral_finsetSum _ (fun i _ => hi i)]
  simp_rw [integral_mul_left_eq_self]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, inv_mul_cancel_left₀]
  exact_mod_cast Fintype.card_ne_zero

attribute [local instance] subgroupMeas subgroupBorel subgroupSC

variable
  [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G]
  [TotallyDisconnectedSpace G] [Fintype q.ker]

/-- The compact integral of the orbital kernel descends with the pushforward measures. -/
theorem orbital_average (hc : Continuous q) (hz : q.ker ≤ Subgroup.center E)
    (P K : Subgroup G) (hp : IsClosed (P : Set G))
    [MeasurableSpace P] [BorelSpace P] [MeasurableSpace K] [BorelSpace K]
    (ν : Measure (P.comap q)) [ν.IsHaarMeasure] (κ : Measure (K.comap q))
    (Q : Set P) (ho : IsOpen Q) (δ : P → ℝ) (hd : Continuous δ)
    (f : SchwartzBruhat E) (b : SchwartzBruhat G)
    (he : ∀ x, b (q x) = (Fintype.card q.ker : ℂ)⁻¹ * ∑ z : q.ker, f (z.val * x)) :
    (∫ k : K.comap q, twistedOrbitalKernel (MonoidHom.id E) ν (subProj q P ⁻¹' Q)
        (δ ∘ subProj q P) f k ∂κ) =
      ∫ k : K, twistedOrbitalKernel (MonoidHom.id G) (ν.map (subProj q P)) Q δ b k
        ∂(κ.map (subProj q K)) := by
  have hm : Continuous fun k : K =>
      twistedOrbitalKernel (MonoidHom.id G) (ν.map (subProj q P)) Q δ b k := by
    obtain ⟨J, -, -, hJ⟩ := Hecke.TestFunction.commonCompactOpenBiInvariance G {b} ⊤
    have hb := hJ b (Finset.mem_singleton_self b)
    exact (continuous_twistedOrbitalKernel (MonoidHom.id G) continuous_id _ Q δ b
      J.toSubgroup J.isOpen (fun v hv w hw g => by rw [hb.2 ⟨w,hw⟩, hb.1 ⟨v,hv⟩])).comp
        continuous_subtype_val
  rw [integral_map (continuous_subProj q hc K).measurable.aemeasurable hm.aestronglyMeasurable]
  congr 1
  funext k
  have hP := continuous_subProj q hc P
  have hcl : IsClosed (P.comap q : Set E) := hp.preimage hc
  let t := kernel hcl f k k
  let z : q.ker → P.comap q := fun i => ⟨i.val, show q i.val ∈ P by
    rw [show q i.val = 1 from i.property]; exact P.one_mem⟩
  symm
  unfold twistedOrbitalKernel
  apply integral_average (subProj q P) hP ν z
  · apply Integrable.indicator _ (ho.preimage hP).measurableSet
    exact (((Complex.continuous_ofReal.comp (hd.comp hP)).mul t.continuous).integrable_of_hasCompactSupport
      t.hasCompactSupport.mul_left)
  · apply Measurable.indicator _ ho.measurableSet
    exact ((Complex.continuous_ofReal.comp hd).mul (kernel hp b (q k) (q k)).continuous).measurable
  · intro p
    have hs (i : q.ker) : subProj q P (z i * p) = subProj q P p := by
      apply Subtype.ext
      change q (i.val * p.val) = q p.val
      rw [map_mul, show q i.val = 1 from i.property, one_mul]
    by_cases h : subProj q P p ∈ Q
    · simp only [Set.indicator, Set.mem_preimage, hs, h, ite_true, Function.comp_apply,
        MonoidHom.id_apply]
      change (δ (subProj q P p) : ℂ) * b ((q k.val)⁻¹ * q p.val * q k.val) = _
      rw [← map_inv, ← map_mul, ← map_mul, he, mul_left_comm, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      change _ = _ * f (k.val⁻¹ * (i.val * p.val) * k.val)
      rw [← mul_assoc k.val⁻¹, Subgroup.mem_center_iff.mp (hz i.property) k.val⁻¹]
      simp only [mul_assoc]
    · simp [Set.indicator, hs, h]

end Langlands.KazhdanPatterson.CoverInduced
