import Langlands.Endoscopy.Weighted.RaoOrbit
import Langlands.Global.OrbitSection
import Langlands.Analysis.Local.CompactFactorizationRightModular
import Langlands.Analysis.Local.QuotientInvariantComparison

/-! # Compact averaging of a relatively invariant measure on an orbit

`raoOrbit` proves `RaoOrbitStatement`. Orbit representatives come from a Borel
section of the orbit map. The compact average of the pushforward measure is
invariant under conjugation by the whole group, it is carried by the image of
the injective orbit map from the quotient by the full stabilizer, and
uniqueness of right invariant quotient measures fixes the scalar.
-/

noncomputable section
open MeasureTheory MeasureTheory.Measure Topology Set Function Langlands.QuotientIntegration
open Langlands.Endoscopy.SimultaneousTransfer
open scoped ENNReal NNReal

namespace Langlands.Endoscopy.Weighted.Unramified

universe t w z

attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

namespace RaoOrbit

/-- Right conjugation is jointly continuous on a topological twisted space. -/
theorem continuous_conj {M : Type w} [Group M] [TopologicalSpace M] [IsTopologicalGroup M]
    {Y : Type z} [TopologicalSpace Y] (C : TwistedSpace M Y) (hC : C.IsTopological) :
    Continuous (fun z : M × Y => C.conj z.1 z.2) := by
  have h1 : Continuous (fun z : M × Y => C.left z.1⁻¹ z.2) :=
    hC.continuous_left.comp (continuous_fst.inv.prodMk continuous_snd)
  exact hC.continuous_right.comp (h1.prodMk continuous_fst)

/-- Conjugation by the identity is trivial. -/
theorem conj_one {M : Type w} [Group M] {Y : Type z} (C : TwistedSpace M Y) (y : Y) :
    C.conj 1 y = y := by
  rw [TwistedSpace.conj, inv_one, C.one_left, C.right_one]

/-- Conjugation by `g⁻¹` undoes conjugation by `g`. -/
theorem conj_inv_conj {M : Type w} [Group M] {Y : Type z} (C : TwistedSpace M Y) (g : M)
    (y : Y) : C.conj g⁻¹ (C.conj g y) = y := by
  rw [← C.conj_mul, mul_inv_cancel, conj_one]

/-- The orbit map `A g ↦ g⁻¹ p g` on the quotient by the full stabilizer is injective. -/
theorem orbit_injective {M : Type w} [Group M] {Y : Type z} (C : TwistedSpace M Y) (p : Y) :
    Injective (C.orbitFunction p id) := by
  intro q r
  induction q using Quotient.inductionOn with
  | h a =>
    induction r using Quotient.inductionOn with
    | h b =>
      intro he
      change C.conj a p = C.conj b p at he
      apply Quotient.sound
      apply QuotientGroup.rightRel_apply.mpr
      change C.conj (b * a⁻¹) p = p
      rw [C.conj_mul, ← he, ← C.conj_mul, mul_inv_cancel, conj_one]

/-- A continuous injection from a σ-compact space into a Hausdorff space is a
measurable embedding for the Borel structures. -/
theorem measurableEmbedding_of_continuous_injective {X : Type w} {Y : Type z}
    [TopologicalSpace X] [SigmaCompactSpace X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y] {e : X → Y}
    (hc : Continuous e) (hi : Injective e) : MeasurableEmbedding e := by
  refine ⟨hi, hc.measurable, ?_⟩
  intro S hS
  have heq : e '' S = ⋃ n, (fun q : compactCovering X n => e q) '' (Subtype.val ⁻¹' S) := by
    ext x
    constructor
    · rintro ⟨q, hq, rfl⟩
      obtain ⟨n, hn⟩ := exists_mem_compactCovering q
      exact mem_iUnion.mpr ⟨n, ⟨q, hn⟩, hq, rfl⟩
    · intro h
      obtain ⟨n, q, hq, rfl⟩ := mem_iUnion.mp h
      exact ⟨q.val, hq, rfl⟩
  rw [heq]
  apply MeasurableSet.iUnion
  intro n
  let _ := isCompact_iff_compactSpace.mp (isCompact_compactCovering X n)
  have hh : IsClosedEmbedding (fun q : compactCovering X n => e q) :=
    (hc.comp continuous_subtype_val).isClosedEmbedding (hi.comp Subtype.val_injective)
  exact hh.measurableEmbedding.measurableSet_image' (measurable_subtype_coe hS)

end RaoOrbit
open RaoOrbit

/-- Choose orbit representatives by a Borel section, average over the compact
factor and compare with the specified quotient measure. -/
theorem raoOrbit : RaoOrbitStatement.{t,w,z} := by
  intro M _ _ _ _ _ _ _ _ Y _ _ _ _ C hC p A hA dm _ _ m Q L hQ hL hQL dl _ E _ _ _ ν _ _ hν
    ξ hξ horb hcov
  subst hA
  have : CompactSpace L := isCompact_iff_compactSpace.mp hL
  have : SecondCountableTopology L := inferInstanceAs (SecondCountableTopology ↥(L : Set M))
  let : LocallyCompactSpace Q := hQ.locallyCompactSpace
  have : SecondCountableTopology Q := inferInstanceAs (SecondCountableTopology ↥(Q : Set M))
  have hAc : IsClosed (C.centralizer p : Set M) := m.closed
  let : LocallyCompactSpace (C.centralizer p) := hAc.locallyCompactSpace
  have : SecondCountableTopology (C.centralizer p) :=
    inferInstanceAs (SecondCountableTopology ↥(C.centralizer p : Set M))
  let : T2Space (LeftQuotient (C.centralizer p)) := leftQuotient_t2Space _ hAc
  let : LocallyCompactSpace (LeftQuotient (C.centralizer p)) :=
    leftQuotient_locallyCompactSpace _
  let : SecondCountableTopology (LeftQuotient (C.centralizer p)) :=
    (leftQuotient_isOpenQuotientMap _).secondCountableTopology
  have hconj := continuous_conj C hC
  have hcg : ∀ g : M, Continuous (C.conj g) := fun g =>
    hconj.comp (continuous_const.prodMk continuous_id)
  -- Measurable orbit representatives.
  let o : M → Y := fun g => C.conj g p
  have ho : Continuous o := hconj.comp (continuous_id.prodMk continuous_const)
  obtain ⟨s, hs, hso⟩ := Langlands.Global.WeilSiegel.exists_measurable_orbit_section o ho
  let r : E → M := fun x => s (ξ x)
  have hr : Measurable r := hs.comp hξ.continuous.measurable
  have hrae : ∀ᵐ x ∂ν, C.conj (r x) p = ξ x := by
    filter_upwards [horb] with x hx
    obtain ⟨a, ha⟩ := hx
    exact hso (ξ x) ⟨a, ha⟩
  -- The compact average of the pushforward of `ν`.
  let σ : Measure Y := ν.map ξ
  let b : E × L → Y := fun z => C.conj z.2.val (ξ z.1)
  have hb : Continuous b :=
    hconj.comp ((continuous_subtype_val.comp continuous_snd).prodMk
      (hξ.continuous.comp continuous_fst))
  let N : Measure Y := (ν.prod dl).map b
  have hInt : ∀ f : Y → ℝ≥0∞, Measurable f →
      ∫⁻ y, f y ∂N = ∫⁻ l : L, ∫⁻ y, f (C.conj l.val y) ∂σ ∂dl := by
    intro f hf
    have hj : Measurable (fun z : E × L => f (b z)) := hf.comp hb.measurable
    rw [lintegral_map hf hb.measurable, lintegral_prod_symm _ hj.aemeasurable]
    congr 1
    funext l
    exact (lintegral_map (f := fun y => f (C.conj l.val y)) (hf.comp (hcg l.val).measurable)
      hξ.continuous.measurable).symm
  have hPK : ∀ g : M, ∃ q : Q, ∃ k ∈ L, Q.subtype q * k = g := by
    intro g
    obtain ⟨q, hq, l, hl, h⟩ := hQL g
    exact ⟨⟨q, hq⟩, l, hl, h⟩
  have hNinv : ∀ g : M, N.map (C.conj g) = N := by
    intro g
    apply Measure.ext_of_lintegral
    intro f hf
    let φ : M → ℝ≥0∞ := fun h => ∫⁻ y, f (C.conj h y) ∂σ
    have hφ : Measurable φ := (hf.comp hconj.measurable).lintegral_prod_right'
    have hmod : ∀ (q : Q) (h : M),
        φ (Q.subtype q * h) = (Measure.modularCharacter q : ℝ≥0∞) * φ h := by
      intro q h
      have hh : Measurable (fun y => f (C.conj h y)) := hf.comp (hcg h).measurable
      change ∫⁻ y, f (C.conj (q.val * h) y) ∂σ = _
      simp_rw [C.conj_mul]
      rw [← lintegral_map hh (hcg q.val).measurable, hcov q, lintegral_smul_measure]
      rfl
    rw [lintegral_map hf (hcg g).measurable, hInt (fun y => f (C.conj g y)) (hf.comp (hcg g).measurable), hInt f hf]
    simp_rw [← C.conj_mul]
    exact CompactFactorization.lintegral_compact_mul_right_of_modular_hom Q.subtype
      hQ.isClosedEmbedding_subtypeVal L hL hPK dm dl φ hφ hmod g
  have hNfin : IsFiniteMeasureOnCompacts N := by
    constructor
    intro K hK
    let D := (fun z : M × Y => C.conj z.1 z.2) '' ((L : Set M) ×ˢ K)
    have hD : IsCompact D := (hL.prod hK).image hconj
    have hsub : b ⁻¹' K ⊆ (ξ ⁻¹' D) ×ˢ univ := by
      rintro ⟨x, l⟩ hx
      refine ⟨⟨(l.val⁻¹, b (x, l)), ⟨L.inv_mem l.2, hx⟩, ?_⟩, mem_univ _⟩
      exact conj_inv_conj C l.val (ξ x)
    rw [Measure.map_apply hb.measurable hK.isClosed.measurableSet]
    calc (ν.prod dl) (b ⁻¹' K) ≤ (ν.prod dl) ((ξ ⁻¹' D) ×ˢ univ) := measure_mono hsub
      _ = ν (ξ ⁻¹' D) * dl univ := Measure.prod_prod _ _
      _ < ∞ := ENNReal.mul_lt_top (hξ.isCompact_preimage hD).measure_lt_top
          (measure_lt_top dl univ)
  -- Transport to the quotient by the full stabilizer.
  let e := C.orbitFunction p id
  have hec : Continuous e :=
    (leftQuotient_isOpenQuotientMap _).isQuotientMap.continuous_iff.mpr ho
  have he : MeasurableEmbedding e :=
    measurableEmbedding_of_continuous_injective hec (orbit_injective C p)
  have hout : N (range e)ᶜ = 0 := by
    rw [Measure.map_apply hb.measurable he.measurableSet_range.compl]
    apply measure_mono_null (t := {x | ¬ ∃ a, C.conj a p = ξ x} ×ˢ univ)
    · rintro ⟨x, l⟩ hx
      refine ⟨fun ⟨a, ha⟩ => hx ⟨leftQuotientMap _ (a * l.val), ?_⟩, mem_univ _⟩
      change C.conj (a * l.val) p = C.conj l.val (ξ x)
      rw [C.conj_mul, ha]
    · rw [Measure.prod_prod, show ν {x | ¬ ∃ a, C.conj a p = ξ x} = 0 from ae_iff.mp horb,
        zero_mul]
  let N' := N.comap e
  have : IsFiniteMeasureOnCompacts N' := IsFiniteMeasureOnCompacts.comap' N hec he
  have : N'.Regular := inferInstance
  have hmapN' : N'.map e = N := by
    rw [show N' = N.comap e from rfl, he.map_comap]
    exact Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hout)
  have hN'0 : N' ≠ 0 := by
    intro hz
    have h0 : N univ = 0 := by simp [← hmapN', hz]
    rw [Measure.map_apply hb.measurable MeasurableSet.univ, preimage_univ, ← univ_prod_univ,
      Measure.prod_prod] at h0
    exact mul_ne_zero (measure_univ_ne_zero.mpr hν)
      (isOpen_univ.measure_pos dl univ_nonempty).ne' h0
  have hN'inv : ∀ g : M, MeasurePreserving (rightTranslate _ g) N' N' := by
    intro g
    refine ⟨(rightTranslate _ g).continuous.measurable, he.map_injective ?_⟩
    have hE : e ∘ rightTranslate _ g = C.conj g ∘ e := by
      funext q
      induction q using Quotient.inductionOn with
      | h k => exact C.conj_mul k g p
    rw [Measure.map_map he.measurable (rightTranslate _ g).continuous.measurable, hE,
      ← Measure.map_map (hcg g).measurable he.measurable, hmapN', hNinv g]
  have : (m.ν).Regular := m.compat.regular
  obtain ⟨c, hc, hmc⟩ := exists_pos_smul_eq_of_rightInvariant_quotient (C.centralizer p) hAc
    m.dh m.ν N' m.compat.nonzero hN'0 m.compat.right_invariant hN'inv
  refine ⟨r, c, hr, hrae, hc, ?_⟩
  have hΦ : Measurable (fun z : E × L => leftQuotientMap (C.centralizer p) (r z.1 * z.2.val)) :=
    (leftQuotient_isOpenQuotientMap _).continuous.measurable.comp
      ((hr.comp measurable_fst).mul (measurable_subtype_coe.comp measurable_snd))
  refine ⟨hΦ, ?_⟩
  have hmapΦ : (ν.prod dl).map
      (fun z : E × L => leftQuotientMap (C.centralizer p) (r z.1 * z.2.val)) = N' := by
    apply he.map_injective
    rw [Measure.map_map he.measurable hΦ, hmapN']
    apply Measure.map_congr
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hrae] with z hz
    change C.conj (r z.1 * z.2.val) p = C.conj z.2.val (ξ z.1)
    rw [C.conj_mul, hz]
  rw [Measure.prod_smul_right, Measure.map_smul, hmapΦ, hmc]
  exact hΦ.aemeasurable

end Langlands.Endoscopy.Weighted.Unramified
