import Langlands.Global.AdelicLocalL2DerivativeBoundProof
import Langlands.Automorphic.GroupSchemeInvariantFunctionGrowth

/-! # Local `L²` control for smooth compact-finite and center-finite functions -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj ContDiff ENNReal Manifold NNReal

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Global

open Langlands.GroupScheme Langlands.Automorphic.GroupSchemeFunctions
open Langlands.Geometry.Manifold Langlands.Analysis AdelicGroupPoints
open InfiniteAdelicGroupPoints (smoothModel)

/-- A smooth adelic function that is finite under the archimedean compact and enveloping
center has a local `L²` estimate for each iterated derivative. The same compact set of
right increments and constant work at each evaluation point. -/
def AdelicLocalL2DerivativeBoundOfSmoothFiniteStatement : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (G : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom],
    IsConnectedReductive G →
    ∀ (K : Subgroup (AdelicGroupPoints F G)) {d : ℕ}
      (hsmooth : SmoothOfRelativeDimension d G.X.hom)
      (hcalc : AdelicDifferentialCommutator F G hsmooth),
    IsMaximalCompactSubgroup F G K →
    ∀ Φ : AdelicGroupPoints F G → ℂ,
      IsAdelicSmoothFunction F G Φ →
      IsInfiniteSubgroupFiniteFunction F G (K.comap (ofInfinite F G).toMonoidHom) Φ →
      IsCenterFiniteFunction F G hsmooth hcalc Φ →
      ∀ D : List (smoothModel F d), ∃ (S : Set (AdelicGroupPoints F G)) (C : ℝ≥0),
        IsCompact S ∧ ∀ g : AdelicGroupPoints F G,
          ‖adelicIteratedDirectionalValue hsmooth D Φ g‖ₑ ^ 2 ≤
            (C : ℝ≥0∞) * ∫⁻ s in S, ‖Φ (g * s)‖ₑ ^ 2
              ∂(Measure.haar : Measure (AdelicGroupPoints F G))

/-- Apply the archimedean elliptic interior estimate to the common equation of the infinite
slices and pass to an adelic integral using the given finite open level. -/
theorem adelicLocalL2DerivativeBoundOfSmoothFinite :
    AdelicLocalL2DerivativeBoundOfSmoothFiniteStatement := by
  intro F _ _ G _ _ _ hG K d hsmooth hcalc hK Φ hΦ hKfin hZfin D
  let := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
  let := InfiniteAdelicGroupPoints.smoothChartedSpace F G hsmooth
  let : LieGroup 𝓘(ℝ, InfiniteAdelicGroupPoints.smoothModel F d) ∞
      (InfiniteAdelicGroupPoints F G) := InfiniteAdelicGroupPoints.smoothLieGroup F G hsmooth
  let Kinf := K.comap (ofInfinite F G).toMonoidHom
  obtain ⟨n, r, X, Ptop, Plow, _, hr, htop, hlow, hsym, hsol⟩ :=
    exists_elliptic_functionInfiniteSlices F G hsmooth hcalc hG Kinf
      hK.isMaximalCompact_comap_ofInfinite Φ hΦ.2.1 hKfin hZfin
  let μInf : Measure (InfiniteAdelicGroupPoints F G) := Measure.haar
  obtain ⟨V, C, hV, hC, hest⟩ := exists_lieWord_derivative_l2_evaluation μInf hr X Ptop Plow
    htop hlow hsym (fun i : Fin D.length => D.get i) (List.finRange D.length)
  obtain ⟨L, hLo, hL⟩ := hΦ.2.2
  obtain ⟨S, c, hSc, hlift⟩ := exists_lintegral_infiniteSlice_le F G L hLo hV
  refine ⟨S, C.toNNReal ^ 2 * c, hSc, fun g => ?_⟩
  -- the pointwise bound along the archimedean slice through `g`
  have hpt : ‖adelicIteratedDirectionalValue hsmooth D Φ g‖ₑ ≤
      C * eLpNorm (fun x => Φ (g * ofInfinite F G x)) 2 (μInf.restrict V) := by
    let a := infinite F G g
    let b := finite F G g
    let ψ := functionInfiniteSlice F G Φ b
    have hψ : ContMDiff 𝓘(ℝ, InfiniteAdelicGroupPoints.smoothModel F d) 𝓘(ℝ, ℂ) ∞ ψ :=
      (InfiniteAdelicGroupPoints.isPlotSmooth_iff_contMDiff F G hsmooth ψ).mp
        (hΦ.2.1 b)
    have he : (fun x => ψ (a * x)) = fun x => Φ (g * ofInfinite F G x) := by
      funext x
      change Φ (pair F G (a * x) b) = _
      conv_rhs => rw [← pair_projections F G g, ofInfinite_eq_pair, AdelicGroupPoints.pair_mul,
        mul_one]
    have hu : ContMDiff 𝓘(ℝ, InfiniteAdelicGroupPoints.smoothModel F d) 𝓘(ℝ, ℂ) ∞
        (fun x => Φ (g * ofInfinite F G x)) := by
      rw [← he]
      exact hψ.comp (contMDiff_const.mul contMDiff_id)
    have husol : ∀ x, lieWordAction X (Ptop + Plow) (fun x => Φ (g * ofInfinite F G x)) x = 0 := by
      intro x
      rw [← he, lieWordAction_leftTranslation]
      exact hsol b (a * x)
    have h1 := hest _ hu husol
    rw [← foldr_groupDirectionalValue_eq_lieWordDerivative] at h1
    have h2 := adelicIteratedDirectionalValue_mul_ofInfinite hsmooth D Φ g 1
    rw [map_one, mul_one] at h2
    rw [h2]
    exact h1
  -- square, and pass to the adelic integral
  have hsq : eLpNorm (fun x => Φ (g * ofInfinite F G x)) 2 (μInf.restrict V) ^ 2 =
      ∫⁻ x in V, ‖Φ (g * ofInfinite F G x)‖ₑ ^ 2 ∂μInf := by
    have h : eLpNorm (fun x => Φ (g * ofInfinite F G x)) ((2 : ℝ≥0) : ℝ≥0∞)
        (μInf.restrict V) ^ ((2 : ℝ≥0) : ℝ) =
        ∫⁻ x in V, ‖Φ (g * ofInfinite F G x)‖ₑ ^ ((2 : ℝ≥0) : ℝ) ∂μInf :=
      eLpNorm_nnreal_pow_eq_lintegral two_ne_zero
        (hΦ.1.comp (continuous_const.mul (ofInfinite F G).continuous)).aestronglyMeasurable
    simpa only [ENNReal.coe_ofNat, NNReal.coe_ofNat, ENNReal.rpow_two] using h
  calc ‖adelicIteratedDirectionalValue hsmooth D Φ g‖ₑ ^ 2
      ≤ (C * eLpNorm (fun x => Φ (g * ofInfinite F G x)) 2 (μInf.restrict V)) ^ 2 :=
        pow_le_pow_left₀ zero_le hpt 2
    _ = C ^ 2 * ∫⁻ x in V, ‖Φ (g * ofInfinite F G x)‖ₑ ^ 2 ∂μInf := by rw [mul_pow, hsq]
    _ ≤ C ^ 2 * ((c : ℝ≥0∞) * ∫⁻ s in S, ‖Φ (g * s)‖ₑ ^ 2
          ∂(Measure.haar : Measure (AdelicGroupPoints F G))) :=
        mul_le_mul_right (hlift Φ hΦ.1 hL g) _
    _ = ((C.toNNReal ^ 2 * c : ℝ≥0) : ℝ≥0∞) * ∫⁻ s in S, ‖Φ (g * s)‖ₑ ^ 2
          ∂(Measure.haar : Measure (AdelicGroupPoints F G)) := by
        rw [ENNReal.coe_mul, ENNReal.coe_pow, ENNReal.coe_toNNReal hC, mul_assoc]

end Langlands.Global
