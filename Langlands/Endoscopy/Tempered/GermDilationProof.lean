import Langlands.Endoscopy.Tempered.GermDilationStatement
import Langlands.HarmonicAnalysis.HaarAbsoluteValueComparison
import Langlands.Representation.Plancherel.FieldUnitsTopologyProof

/-! # The regular normalization of contracting tests -/

noncomputable section
open scoped Topology NNReal
namespace Langlands.Endoscopy.Tempered
open MeasureTheory HarmonicAnalysis HarmonicAnalysis.UnitConjugation Filter

universe g i v y o k f

namespace GermDilation

/-- Transport a test supported inside an open partial homeomorphism by zero extension. -/
theorem transport {Y : Type y} {G : Type g} [TopologicalSpace Y]
    [TopologicalSpace G] [T2Space G] (e : OpenPartialHomeomorph Y G)
    (φ : SchwartzBruhat Y) (h : Function.support φ ⊆ e.source) :
    ∃ b : SchwartzBruhat G, InChart e φ b := by
  let K := e '' Function.support φ
  have hc : IsCompact K := (Hecke.TestFunction.isCompact_support φ).image_of_continuousOn
    (e.continuousOn.mono h)
  let b := e.target.indicator fun g => φ (e.symm g)
  have hz (g : G) (hg : g ∉ K) : b g = 0 := by
    by_cases ht : g ∈ e.target
    · rw [show b g = φ (e.symm g) from Set.indicator_of_mem ht _]
      exact not_ne_iff.mp (fun hn => hg ⟨e.symm g, hn, e.right_inv ht⟩)
    · exact Set.indicator_of_notMem ht _
  have hl : IsLocallyConstant b := by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro g
    by_cases ht : g ∈ e.target
    · have hf := (IsLocallyConstant.iff_eventually_eq _).mp φ.locallyConstant (e.symm g)
      filter_upwards [e.open_target.mem_nhds ht, (e.continuousAt_symm ht).eventually hf]
        with w hw heq
      simp only [b, Set.indicator_of_mem hw, Set.indicator_of_mem ht, heq]
    · have hg : g ∉ K := by
        rintro ⟨y, hy, rfl⟩
        exact ht (e.map_source (h hy))
      filter_upwards [hc.isClosed.isOpen_compl.mem_nhds hg] with w hw
      exact (hz w hw).trans (hz g hg).symm
  refine ⟨⟨b, hl, HasCompactSupport.intro' hc hc.isClosed hz⟩, h, ?_, ?_⟩
  · intro g hg
    change b g ≠ 0 at hg
    exact by_contra fun ht => hg (Set.indicator_of_notMem ht (fun z => φ (e.symm z)))
  · intro y hy
    change b (e y) = φ y
    simp only [b, Set.indicator_of_mem (e.map_source hy), e.left_inv hy]

section Field
variable {F : Type f} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

theorem tendsToZero {t : ℕ → Fˣ} (ht : Tendsto (fun n => (t n : F)) atTop (𝓝 0)) :
    Tendsto (fun n => dilationRadius (t n)) atTop (𝓝 0) := by
  have h := ((Plancherel.continuous_residueNormalizedAbsoluteValue F).tendsto 0).comp ht
  rw [map_zero] at h
  have ha (u : Fˣ) : ((distribHaarChar F u : ℝ≥0) : ℝ) =
      LocalField.residueNormalizedAbsoluteValue F (u : F) := by
    rw [← (haarAbsoluteValueComparison F).1 (u : F), LinearHaarScaling.Internal.absE_units]
    rfl
  simpa only [dilationRadius, ha, Function.comp_def, Complex.ofReal_zero] using
    (Complex.continuous_ofReal.tendsto 0).comp h

private theorem radius_ne (t : Fˣ) : dilationRadius t ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (NNReal.coe_ne_zero.mpr distribHaarChar_pos.ne')

private theorem radius_inv (t : Fˣ) : dilationRadius t⁻¹ = (dilationRadius t)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  simp only [dilationRadius, ← Complex.ofReal_mul, ← NNReal.coe_mul, ← map_mul,
    inv_mul_cancel, map_one, NNReal.coe_one, Complex.ofReal_one]

variable {Y : Type y} [AddCommGroup Y] [Module F Y] [TopologicalSpace Y]
  [IsModuleTopology F Y]

/-- A single threshold works for the whole compact support of a fixed test. -/
theorem small {t : ℕ → Fˣ} (ht : Tendsto (fun n => (t n : F)) atTop (𝓝 0))
    (d : ℕ) (φ : SchwartzBruhat Y) {U : Set Y} (hu : U ∈ 𝓝 (0 : Y)) :
    ∀ᶠ n in atTop, Function.support (regularDilation d (t n) φ) ⊆ U := by
  obtain ⟨V, hv, hvo, hv0⟩ := mem_nhds_iff.mp hu
  let W := (fun p : F × Y => p.1 • p.2) ⁻¹' V
  have hw : IsOpen W := hvo.preimage (continuous_fst.smul continuous_snd)
  have hs : ({0} : Set F) ×ˢ Function.support φ ⊆ W := by
    rintro ⟨c, y⟩ ⟨hc, -⟩
    change c = 0 at hc
    change c • y ∈ V
    rwa [hc, zero_smul]
  obtain ⟨A, B, ha, -, ha0, hb, hab⟩ := generalized_tube_lemma isCompact_singleton
    (Hecke.TestFunction.isCompact_support φ) hw hs
  have h2 : Tendsto (fun n => (t n : F) ^ 2) atTop (𝓝 0) := by simpa using ht.pow 2
  filter_upwards [h2.eventually (ha.mem_nhds (ha0 (Set.mem_singleton 0)))] with n hn
  intro y hy
  have hy' : (t n ^ 2)⁻¹ • y ∈ Function.support φ := by
    intro he
    apply hy
    change _ * φ ((t n ^ 2)⁻¹ • y) = (0 : ℂ)
    rw [he, mul_zero]
  have hp : (t n : F) ^ 2 • ((t n ^ 2)⁻¹ • y) ∈ V :=
    hab (a := ((t n : F) ^ 2, (t n ^ 2)⁻¹ • y)) ⟨hn, hb hy'⟩
  rw [← Units.val_pow_eq_pow_val, ← Units.smul_def, smul_inv_smul] at hp
  exact hv hp

variable [FiniteDimensional F Y] [MeasurableSpace Y] [BorelSpace Y]

theorem scaled (ψ : UnitaryAdditiveCharacter F) {β : LinearMap.BilinForm F Y}
    (hs : β.IsSymm) (hn : β.Nondegenerate) (dY : AdditiveHaarMeasure Y)
    {D : Distribution Y} {m d : ℕ} (hD : SquareHomogeneous F D m) (hmd : m ≤ d)
    (t : Fˣ) (φ : SchwartzBruhat Y) :
    D (pairingFourierSB ψ hs hn dY (regularDilation d t φ)) =
      dilationRadius t ^ (d - m) * D (pairingFourierSB ψ hs hn dY φ) := by
  have hj : (((distribHaarChar F (t ^ 2) ^ Module.finrank F Y : ℝ≥0) : ℝ) : ℂ) =
      (dilationRadius t ^ 2) ^ Module.finrank F Y := by
    simp only [dilationRadius, map_pow, NNReal.coe_pow, Complex.ofReal_pow]
  have hc : (dilationRadius t ^ 2) ^ Module.finrank F Y ≠ 0 :=
    pow_ne_zero _ (pow_ne_zero _ (radius_ne t))
  rw [regularDilation, map_smul, pairingFourierSB_scalarDilation, map_smul,
    D.map_smul_of_tower, NNReal.smul_def, Complex.real_smul, hj, ← inv_pow,
    hD t⁻¹, radius_inv, smul_eq_mul, ← mul_assoc, div_mul_cancel₀ _ hc,
    ← mul_assoc, inv_pow, ← pow_sub₀ _ (radius_ne t) hmd]

end Field
end GermDilation

open GermDilation

/-- Normalized test functions for a germ of characters and homogeneous orbits. -/
theorem germDilation : GermDilationStatement.{g,i,v,y,o,k,f} := by
  classical
  intro F _ _ _ _ ψ Y _ _ _ _ _ _ _ β hs hn dY G _ _ _ _ _ _ _ _ μ _ I π O _ D e t
    T h0 he ht hr hl hg
  let R (n : ℕ) (φ : SchwartzBruhat Y) := regularDilation D.dim (t n) φ
  let C (n : ℕ) (φ : SchwartzBruhat Y) : SchwartzBruhat G :=
    if h : Function.support (R n φ) ⊆ e.source then (transport e (R n φ) h).choose else 0
  have hC (φ : SchwartzBruhat Y) : ∀ᶠ n in atTop, InChart e (R n φ) (C n φ) := by
    filter_upwards [small ht D.dim φ (e.open_source.mem_nhds h0)] with n h
    rw [show C n φ = _ from dite_eq_left h]
    exact (transport e (R n φ) h).choose_spec
  refine ⟨C, hC, ?_, tendsToZero ht, (fun j => Nat.sub_pos_of_lt (D.smaller j)), ?_⟩
  · intro φ V hv
    have hv' : e ⁻¹' V ∈ 𝓝 (0 : Y) :=
      (e.continuousAt h0).preimage_mem_nhds (by rwa [he])
    filter_upwards [hC φ, small ht D.dim φ hv'] with n hc h
    intro z hz
    have hz' := hc.2.1 hz
    have hy : e.symm z ∈ Function.support (R n φ) := by
      rw [Function.mem_support, ← hc.2.2 _ (e.map_target hz'), e.right_inv hz']
      exact hz
    have hmem : e (e.symm z) ∈ V := h hy
    rwa [e.right_inv hz'] at hmem
  · intro a φ
    obtain ⟨U, hu, hU⟩ := hg a
    filter_upwards [hC φ, small ht D.dim φ hu] with n hc h
    change Character.distribution μ (π.rep a) (π.adm a) (C n φ) =
      (∑ r, D.coeff a r * D.regular r (T φ)) +
        ∑ j, dilationRadius (t n) ^ (D.dim - D.lowerDim j) * D.lowerCoeff a j *
          D.lower j (T φ)
    rw [hU (R n φ) _ h hc]
    congr 1
    · refine Finset.sum_congr rfl fun r _ => ?_
      dsimp only [R, T]
      rw [scaled ψ hs hn dY (hr r) le_rfl, Nat.sub_self, pow_zero, one_mul]
    · refine Finset.sum_congr rfl fun j _ => ?_
      dsimp only [R, T]
      rw [scaled ψ hs hn dY (hl j) (D.smaller j).le, ← mul_assoc,
        mul_comm (D.lowerCoeff a j)]

end Langlands.Endoscopy.Tempered
