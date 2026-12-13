import Langlands.Representation.RealReductive.EllipticCompactIntegration
import Langlands.Representation.RealReductive.CartanConjugationSections
import Langlands.Representation.RealReductive.EllipticCartanRootCharacter
import Langlands.Representation.RealReductive.SphericalXiInversion
import Langlands.Representation.RealReductive.XiSquareWeightIntegrable

/-! # The discriminant-weighted integral of the spherical function -/

noncomputable section

open MeasureTheory MeasureTheory.Measure Set
open scoped ENNReal

namespace Langlands.RealReductive.RealReductiveGroup

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
attribute [local instance] maximalCompactMeasurableSpace maximalCompactBorelSpace

universe u v

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (R : RealReductiveGroup A G)
  {h : LieSubalgebra ℝ R.lieAlgebra}
  [MeasurableSpace (R.cartanSubgroup h)] [BorelSpace (R.cartanSubgroup h)]

local notation "K" => R.maximalCompact
local notation "dk" => R.maximalCompactHaar
local notation "H" => R.cartanSubgroup h

private theorem compact_average (ψ : K → ℝ) (hψ : Continuous ψ) (hp : ∀ k, 0 ≤ ψ k) :
    let φ := fun t : K => ∫ k, ψ (k⁻¹ * t * k) ∂dk
    Continuous φ ∧ (∀ t, 0 ≤ φ t) ∧ (∀ k t, φ (k⁻¹ * t * k) = φ t) ∧
      (∫ t, φ t ∂dk) = ∫ t, ψ t ∂dk := by
  let := R.secondCountableTopology
  let := R.locallyCompactSpace
  let := R.t2Space
  let F (t k : K) := ψ (k⁻¹ * t * k)
  have hF : Continuous (Function.uncurry F) := hψ.comp
    ((continuous_snd.inv.mul continuous_fst).mul continuous_snd)
  refine ⟨?_, fun t => integral_nonneg (fun _ => hp _), ?_, ?_⟩
  · simpa only [setIntegral_univ] using
      (continuous_parametric_integral_of_continuous (μ := dk) hF isCompact_univ)
  · intro l t
    change (∫ k, ψ (k⁻¹ * (l⁻¹ * t * l) * k) ∂dk) = ∫ k, F t k ∂dk
    rw [← integral_mul_left_eq_self (F t) l]
    simp only [F, mul_inv_rev, mul_assoc]
  · change (∫ t, ∫ k, F t k ∂dk ∂dk) = _
    rw [integral_integral_swap (hF.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))]
    have he (k : K) : (∫ t, F t k ∂dk) = ∫ t, ψ t ∂dk := by
      rw [← integral_mul_right_eq_self ψ k,
        ← integral_mul_left_eq_self (fun t => ψ (t * k)) k⁻¹]
    simp only [he, integral_const, probReal_univ, one_smul]

private theorem length_compact_left (k : K) (g : G) :
    R.cartanLength ((k : G) * g) = R.cartanLength g := by
  obtain ⟨e, he⟩ := (cartanDecomposition A G R).1
  obtain ⟨⟨l, X⟩, h⟩ := e.surjective g
  rw [he, cartanMap_apply] at h
  rw [← h, ← mul_assoc, ← Subgroup.coe_mul, ← cartanMap_apply, ← cartanMap_apply,
    cartanLength_cartanMap, cartanLength_cartanMap]

variable [MeasurableSpace R.zeroGroup] [BorelSpace R.zeroGroup]

private theorem insert_compact_average [CompactSpace H]
    (μ : Measure R.zeroGroup) [μ.IsHaarMeasure] (μH : Measure H) [μH.IsHaarMeasure]
    (F : H → R.zeroGroup → ℝ≥0∞) (hF : Continuous (Function.uncurry F)) :
    (∫⁻ t, ∫⁻ g, F t g ∂μ ∂μH) =
      ∫⁻ g, ∫⁻ t, ∫⁻ k, F t ((R.maximalCompactZeroGroupEquiv k : R.zeroGroup) * g) ∂dk ∂μH ∂μ := by
  let := R.secondCountableTopology
  let := R.secondCountableTopology_zeroGroup
  let := R.locallyCompactSpace_zeroGroup
  let i (k : K) : R.zeroGroup := R.maximalCompactZeroGroupEquiv k
  have hi : Continuous i := continuous_subtype_val.comp R.maximalCompactZeroGroupEquiv.continuous
  let T (g : R.zeroGroup) (t : H) (k : K) := F t (i k * g)
  have hm : Measurable (Function.uncurry (fun p : R.zeroGroup × H => T p.1 p.2)) :=
    (hF.comp ((continuous_snd.comp continuous_fst).prodMk
      ((hi.comp continuous_snd).mul (continuous_fst.comp continuous_fst)))).measurable
  rw [lintegral_lintegral_swap (f := fun g t => ∫⁻ k, T g t k ∂dk)
    hm.lintegral_prod_right.aemeasurable]
  apply lintegral_congr
  intro t
  have ht : Continuous (Function.uncurry (fun g k => T g t k)) :=
    hF.comp (continuous_const.prodMk ((hi.comp continuous_snd).mul continuous_fst))
  rw [lintegral_lintegral_swap ht.measurable.aemeasurable]
  simp only [T, lintegral_mul_left_eq_self, lintegral_const, measure_univ, mul_one]

/-- The polar weight here is evaluated on the conjugator. The full discriminant is
included in the density so that compact conjugation averaging can be used. -/
def ellipticXiKernel (d : R.IwasawaCoordinates) (r : ℕ) (t : H) (g : R.zeroGroup) : ℝ≥0∞ :=
  ENNReal.ofReal (|R.weylDiscriminant (t : G)| *
    (sphericalXi d ((g : G)⁻¹ * (t : G) * (g : G)) * ((1 + R.cartanLength (g : G)) ^ r)⁻¹))

omit [MeasurableSpace (R.cartanSubgroup h)] [BorelSpace (R.cartanSubgroup h)]
  [MeasurableSpace R.zeroGroup] [BorelSpace R.zeroGroup] in
theorem continuous_ellipticXiKernel (d : R.IwasawaCoordinates) (r : ℕ) :
    Continuous (Function.uncurry (R.ellipticXiKernel (h := h) d r)) := by
  have ht : Continuous (fun z : H × R.zeroGroup => (z.1 : G)) :=
    continuous_subtype_val.comp (continuous_subtype_val.comp continuous_fst)
  have hg : Continuous (fun z : H × R.zeroGroup => (z.2 : G)) :=
    continuous_subtype_val.comp continuous_snd
  apply ENNReal.continuous_ofReal.comp
  exact (R.continuous_weylDiscriminant.comp ht).abs.mul
    (((continuous_sphericalXi d).comp ((hg.inv.mul ht).mul hg)).mul
      (((continuous_const.add (R.continuous_cartanLength_of_traceForm.comp hg)).pow r).inv₀
        fun z => pow_ne_zero r (ne_of_gt (add_pos_of_pos_of_nonneg one_pos (R.cartanLength_nonneg (z.2 : G))))))

set_option maxHeartbeats 650000 in
/-- Weighted integrability in the Cartan parameter and conjugator. -/
theorem exists_ellipticXiKernel_lt_top (hR : R.IsConnectedRealPoints) (hh : R.IsEllipticCartan h)
    (d : R.IwasawaCoordinates) (μ : Measure R.zeroGroup) [μ.IsHaarMeasure]
    (μH : Measure H) [μH.IsHaarMeasure] [μH.IsMulRightInvariant] :
    ∃ r : ℕ, (∫⁻ t, ∫⁻ g, R.ellipticXiKernel d r t g ∂μ ∂μH) < ∞ := by
  have hI := connectedRealPointsInnerType A G R hR
  let := R.compactSpace_cartanSubgroup_of_isEllipticCartan hI hh
  let := R.secondCountableTopology
  let := R.t2Space
  obtain ⟨B,hB,hbound⟩ := R.exists_elliptic_integral_le hR hh μH
  obtain ⟨r₀,hr₀⟩ := R.xiSquareWeightIntegrable d μ inferInstance
  obtain ⟨r,hr⟩ := exists_nat_ge r₀
  let w (g : G) := ((1 + R.cartanLength g) ^ r)⁻¹
  have hw (g : G) : 0 ≤ w g := inv_nonneg.mpr (pow_nonneg
    (add_nonneg zero_le_one (R.cartanLength_nonneg g)) _)
  let W (g : R.zeroGroup) := sphericalXi d (g : G) ^ 2 * w g
  have hW : Integrable W μ := by
    have he (g : G) : (1 + R.cartanLength g) ^ (-(r : ℝ)) = w g := by
      rw [Real.rpow_neg (add_nonneg zero_le_one (R.cartanLength_nonneg _)), Real.rpow_natCast]
    simpa only [W, he] using hr₀ r hr
  refine ⟨r, ?_⟩
  rw [R.insert_compact_average μ μH _ (R.continuous_ellipticXiKernel d r)]
  have hfin : (∫⁻ g, ENNReal.ofReal (B * W g) ∂μ) < ∞ := by
    rw [← ofReal_integral_eq_lintegral_ofReal (hW.const_mul B) (ae_of_all _ fun g =>
      mul_nonneg hB (mul_nonneg (sq_nonneg _) (hw g)))]
    exact ENNReal.ofReal_lt_top
  refine lt_of_le_of_lt (lintegral_mono fun g => ?_) hfin
  let ψ (k : K) := sphericalXi d ((g : G)⁻¹ * (k : G) * g) * w g
  have hψ : Continuous ψ := ((continuous_sphericalXi d).comp
    ((continuous_const.mul continuous_subtype_val).mul continuous_const)).mul continuous_const
  have hp (k : K) : 0 ≤ ψ k := mul_nonneg (sphericalXi_pos d _).le (hw _)
  let φ (y : K) := ∫ k, ψ (k⁻¹ * y * k) ∂dk
  obtain ⟨hcφ,hpφ,hcl,hav⟩ := R.compact_average ψ hψ hp
  have hiφ : (∫ y, φ y ∂dk) = W g := by
    refine hav.trans ?_
    unfold ψ
    rw [integral_mul_const]
    have he : (∫ k : K, sphericalXi d ((g : G)⁻¹ * (k : G) * g) ∂dk) = sphericalXi d g ^ 2 := by
      exact (integral_sphericalXi_mul_compact_mul d (g : G)⁻¹ g).trans (by
        rw [R.sphericalXi_inversion hI d, sq])
    rw [he]
  let D (t : H) := |R.weylDiscriminant (t : G)|
  have hD : Continuous D := (R.continuous_weylDiscriminant.comp
    (continuous_subtype_val.comp continuous_subtype_val)).abs
  let j := R.ellipticToK hR hh
  have hM : Integrable (fun t => D t * φ (j t)) μH :=
    (hD.mul (hcφ.comp (R.continuous_ellipticToK hR hh))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hle := hbound φ hcφ hpφ hcl
  rw [hiφ] at hle
  refine le_trans ?_ (ENNReal.ofReal_le_ofReal hle)
  rw [ofReal_integral_eq_lintegral_ofReal hM (ae_of_all _ fun t => mul_nonneg (abs_nonneg _) (hpφ _))]
  refine le_of_eq (lintegral_congr fun t => ?_)
  have hct : Continuous (fun k : K => D t * ψ (k⁻¹ * j t * k)) := continuous_const.mul
    (hψ.comp ((continuous_id.inv.mul continuous_const).mul continuous_id))
  change _ = ENNReal.ofReal (D t * ∫ k, ψ (k⁻¹ * j t * k) ∂dk)
  rw [← integral_const_mul, ofReal_integral_eq_lintegral_ofReal
    (hct.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (ae_of_all _ fun k => mul_nonneg (abs_nonneg _) (hp _))]
  apply lintegral_congr
  intro k
  change ENNReal.ofReal (D t * (sphericalXi d (((k : G) * (g : G))⁻¹ * (t : G) *
    ((k : G) * (g : G))) * w ((k : G) * (g : G)))) =
    ENNReal.ofReal (D t * (sphericalXi d ((g : G)⁻¹ * ((k : G)⁻¹ * (t : G) * (k : G)) * (g : G)) * w g))
  simp only [w, R.length_compact_left, mul_inv_rev, mul_assoc]

end Langlands.RealReductive.RealReductiveGroup
