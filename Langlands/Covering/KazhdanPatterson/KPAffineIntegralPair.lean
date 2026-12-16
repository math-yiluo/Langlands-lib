import Langlands.Covering.KazhdanPatterson.KPAffineGenericCentral
import Langlands.Covering.KazhdanPatterson.KPAffineCoverTrace
import Langlands.Covering.KazhdanPatterson.KPTracePlace
import Langlands.Covering.KazhdanPatterson.KPFixedCentreTameDegree

/-! # Integral trace ratios for the tame affine pair -/

noncomputable section
namespace Langlands.KazhdanPatterson
open MeasureTheory GeneralLinear JacquetLanglands BaseChange HarmonicAnalysis
  AffineGeneric ValuativeRel LocalField KTheory
open NormalizedTwoCocycle.Extension (projection inl)
attribute [local instance] trivialCoefficientAction
open private valuation_eq_one_of_residueNormalizedAbsoluteValue_eq_one
  residue_natCast_ne_zero_of_valuation_eq_one from Langlands.Covering.KazhdanPatterson.KPCoprimePowerStarSign

/-- Local equality of volumes extends to a compact open set on which the
projection is injective. -/
theorem kpSheetVolume {E G : Type*} [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E]
    [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G] {π : E → G} (hop : IsOpenMap π)
    {μ : Measure G} {ν : Measure E}
    (hv : ∀ x : E, ∃ U : Set E, IsOpen U ∧ x ∈ U ∧ Set.InjOn π U ∧ ∀ J ⊆ U, μ (π '' J) = ν J)
    {S : Set E} (ho : IsOpen S) (hc : IsCompact S) (hi : Set.InjOn π S) : μ (π '' S) = ν S := by
  let P := fun t : Set E => ∃ U : Set E, IsOpen U ∧ t ⊆ U ∧ U ⊆ S ∧ ∀ J ⊆ U, μ (π '' J) = ν J
  suffices h : P S by
    obtain ⟨U,_,hs,_,he⟩ := h
    exact he S hs
  apply hc.induction_on (p := P)
  · refine ⟨∅, isOpen_empty, Set.Subset.rfl, Set.empty_subset _, fun J hJ => ?_⟩
    simp [Set.eq_empty_of_subset_empty hJ]
  · rintro s t h ⟨U,hU,ht,hs,he⟩
    exact ⟨U,hU,h.trans ht,hs,he⟩
  · rintro s t ⟨U,hU,hs,hu,he⟩ ⟨V,hV,ht,hv',he'⟩
    refine ⟨U ∪ V, hU.union hV, Set.union_subset_union hs ht, Set.union_subset hu hv', fun J hJ => ?_⟩
    have hj := hJ.trans (Set.union_subset hu hv')
    have hd : J \ U ⊆ V := fun x hx => (hJ hx.1).resolve_left hx.2
    have heq : π '' (J \ U) = π '' J \ π '' U := by
      rw [(hi.mono hj).image_sdiff, hi.image_inter hj hu]
      ext x; simp only [Set.mem_sdiff, Set.mem_inter_iff]; tauto
    rw [← measure_inter_add_sdiff J hU.measurableSet, ← he _ Set.inter_subset_right, ← he' _ hd,
      hi.image_inter hj hu, heq, measure_inter_add_sdiff _ (hop _ hU).measurableSet]
  · intro x hx
    obtain ⟨U,hU,hxU,_,he⟩ := hv x
    exact ⟨U ∩ S, mem_nhdsWithin_of_mem_nhds ((hU.inter ho).mem_nhds ⟨hxU,hx⟩), U ∩ S,
      hU.inter ho, Set.Subset.rfl, Set.inter_subset_right, fun J hJ => he J (hJ.trans Set.inter_subset_left)⟩

namespace KPTracePlace
variable {m n : ℕ} [NeZero n] {c : ℤ} (p : KPTracePlace m n c)

/-- A supercusp pair with raw and central matching whose covering traces are
nonnegative integer multiples of the nonzero normalized linear trace. -/
def IntegralPair (x : p.Test) : Prop :=
  IsGLSupercuspForm x.1 ∧ IsCoverSupercuspForm p.G x.2 ∧
  HasVanishingNonEllipticOrbitalIntegrals x.1 ∧ HasVanishingNonEllipticCoverOrbitalIntegrals p.G x.2 ∧
  KPStarOrbitalMatch p.hn p.K p.H c x.1 (fun y =>
    ∑ a, x.2 (inl p.G a * y) * (p.ε.val a : ℂ)) ∧
  (∀ (μ : Measure p.Fˣ) [μ.IsHaarMeasure], ∃ ν : Measure (Subgroup.center p.E), ν.IsHaarMeasure ∧
    ∀ ω : p.Fˣ →* ℂˣ, IsOpen (ω.ker : Set p.Fˣ) →
      AreKPCentralAverageMatching p.hn p.K p.H c p.ε μ ν ω x.1 x.2) ∧
  p.linear x ≠ 0 ∧ ∀ a : p.Term, ∃ k : ℕ, p.cover a x = p.linear x * k

private theorem root_trace (hω : p.ω = 1) (hk : (n : Residue p.F) ≠ 0)
    {ϖ : p.Fˣ} {ψ : AddChar (Residue p.F) ℂ}
    (ht : Character.distribution p.μ p.π.representation p.hs.isAdmissible
        (affineGenericTest ϖ ψ (fun _ => 1)) = (p.μ.real (iwahoriRadical (F := p.F) m : Set p.Lin) : ℂ)) :
    Character.distribution p.μ p.π.representation p.hs.isAdmissible
      (kpAffineRootSum n ϖ ψ (fun _ : Fin (m+1) => (n : Residue p.F)⁻¹)) =
        (n : ℂ) * (p.μ.real (iwahoriRadical (F := p.F) m : Set p.Lin) : ℂ) := by
  have hcard : Fintype.card (rootsOfUnity n p.F) = n := by
    rw [← Nat.card_eq_fintype_card]
    exact ((mem_primitiveRoots (NeZero.pos n)).mp p.hζ.choose_spec).card_rootsOfUnity
  unfold kpAffineRootSum
  rw [map_sum]
  simp only [mul_inv_cancel₀ hk, ← map_inv, distribution_leftTranslate_of_scalar p.μ
    p.π.representation p.hs.isAdmissible _ _ (p.hact _), ht, hω, MonoidHom.one_apply,
    Units.val_one, one_mul, Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul]

private theorem factor_tame (habs : residueNormalizedAbsoluteValue p.F (n : p.F) = 1) :
    p.factor * n = ((n / kpCenterDegree (m+1) n c : ℕ) : ℂ) := by
  have hd := kpCenterDegree_dvd (m+1) n c
  have hdz : (kpCenterDegree (m+1) n c : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.pos_of_dvd_of_pos hd (NeZero.pos n)).ne'
  rw [factor, habs, kpCharacterLiftConstant_of_tame c habs, Complex.ofReal_one, one_pow,
    one_mul, Complex.ofReal_natCast]
  apply mul_left_cancel₀ hdz
  rw [mul_inv_cancel_left₀ hdz, ← Nat.cast_mul, Nat.mul_div_cancel' hd]

end KPTracePlace
open scoped KPTracePlace

/-- At a tame place the unit affine trace and trivial scalar action on the linear
representation suffice to construct a matching pair with integral trace ratios. -/
def KPAffineIntegralPairStatement : Prop :=
  ∀ {m n : ℕ} [NeZero n] {c : ℤ} (p : KPTracePlace m n c),
    residueNormalizedAbsoluteValue p.F (n : p.F) = 1 → p.ω = 1 →
    ∀ {ϖ : p.Fˣ} {ψ : AddChar (Residue p.F) ℂ},
    Iwasawa.IsUniformizingElement (valuation p.F) ϖ → ψ ≠ 1 →
    Character.distribution p.μ p.π.representation p.hs.isAdmissible
        (affineGenericTest ϖ ψ (fun _ => 1)) = (p.μ.real (iwahoriRadical (F := p.F) m : Set p.Lin) : ℂ) →
    ∃ x : p.Test, p.IntegralPair x


set_option maxHeartbeats 2400000 in
theorem kpAffineIntegralPair : KPAffineIntegralPairStatement := by
  intro m n _ c p habs hω ϖ ψ hϖ hψ ht
  have hk : (n : Residue p.F) ≠ 0 := residue_natCast_ne_zero_of_valuation_eq_one
    (valuation_eq_one_of_residueNormalizedAbsoluteValue_eq_one habs)
  have hA (a : rootsOfUnity n p.F) : a ^ n = 1 := Subtype.ext a.property
  obtain ⟨S,ho,hc,hs,hi,hs'⟩ := kpAffineSplitting p.G p.D hA hk
  let r := fun _ : Fin (m+1) => (n : Residue p.F)⁻¹
  have hr : ∀ i, r i ≠ 0 := fun _ => inv_ne_zero hk
  let f := kpAffineRootSum n ϖ ψ r
  let ft := kpAffinePullback S ho hc p.D.continuous_projection (affineGenericTest ϖ ψ r)
  have hft : IsCoverSupercuspForm p.G ft ∧ HasVanishingNonEllipticCoverOrbitalIntegrals p.G ft :=
    kpAffineCoverOrbit hϖ hψ hr hA hk hs hs'
  have hv : p.μ (iwahoriRadical (F := p.F) m : Set p.Lin) = p.ν (S : Set p.E) := by
    rw [← hs]
    exact kpSheetVolume p.D.isOpenMap_projection (kpLocalSheetMeasure p.D p.ν).choose_spec.2 ho hc hi
  have hl : p.linear (f,ft) = (p.ν.real (S : Set p.E) : ℂ) * ((n / kpCenterDegree (m+1) n c : ℕ) : ℂ) := by
    change p.factor * Character.distribution p.μ p.π.representation p.hs.isAdmissible f = _
    rw [p.root_trace hω hk ht, ← mul_assoc, p.factor_tame habs, measureReal_def, hv, mul_comm]
    rfl
  refine ⟨(f,ft), ?_, hft.1, kpAffineRootSum.vanishing hϖ hψ hr hk, hft.2,
    kpAffineGenericMatch (ho := ho) (hc := hc) (hp := p.D.continuous_projection)
      p.hn p.hζ p.K p.H c p.hH p.diagonal habs hi hs' p.ε hϖ hψ hr, ?_, ?_, ?_⟩
  · exact fun B hB μ hμ => (kpAffineRootSum.cusp hϖ hψ hr hk B hB μ hμ).2
  · intro μ _
    obtain ⟨ν,hν,h⟩ := kpAffineGenericCentral p.hn p.hζ p.K p.H c p.hH p.diagonal habs p.D μ
    exact ⟨ν,hν,fun ω hω' => h S ho hc hs hi hs' p.ε ω hω' ϖ ψ r hϖ hψ hr⟩
  · rw [hl]
    have hd := kpCenterDegree_dvd (m+1) n c
    have hpos := Nat.div_pos (Nat.le_of_dvd (NeZero.pos n) hd) (Nat.pos_of_dvd_of_pos hd (NeZero.pos n))
    have hvol : 0 < p.ν.real (S : Set p.E) := ENNReal.toReal_pos
      (ho.measure_pos p.ν ⟨1,S.one_mem⟩).ne' hc.measure_lt_top.ne
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hvol.ne') (Nat.cast_ne_zero.mpr hpos.ne')
  · intro a
    rw [hl]
    exact kpAffineCoverTrace p.G p.H c p.hn hA p.diagonal (hilbertNormResiduePairing_skew p.hζ p.hH)
      (hilbertNormResiduePairing_radical p.hζ p.hH) p.ν S ho hc p.D.continuous_projection hs hs'
      hϖ ψ (n : Residue p.F)⁻¹ p.ε a.L.obj.representation a.ha a.L.property

#check KPAffineIntegralPairStatement
end Langlands.KazhdanPatterson
