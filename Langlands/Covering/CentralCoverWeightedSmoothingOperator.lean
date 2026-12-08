import Langlands.Covering.CentralCoverRightConvolutionDifferentiation
import Langlands.Covering.CentralCoverUniformGrowthCompare
import Langlands.Covering.CentralCoverWeightedChamberLocalIntegrability
import Langlands.Covering.CentralCoverWeightedPointwiseConvolution

/-! # Weighted smoothing into the uniform-growth space on a finite central covering -/

noncomputable section

universe u v w

open AlgebraicGeometry CategoryTheory MeasureTheory Set
open scoped BigOperators CategoryTheory.MonObj ENNReal NNReal Topology

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Covering.CentralCover

open Langlands.GroupScheme Langlands.Global AdelicGroupPoints LeftCosetSpace
  WeightedSiegel RepresentationGrowth
open Langlands.Automorphic.GroupSchemeFunctions

variable {F : Type u} [Field F] [NumberField F]
  {G P : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left] [IsAffine P.X.left]
  [LocallyOfFiniteType G.X.hom] {p : P ⟶ G} [IsClosedImmersion p.hom.hom.left]
  {K : Subgroup (AdelicGroupPoints F G)} (hK : IsIwasawaCompact p K)
  {E : Type v} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  {π : E →* AdelicGroupPoints F G} (hπ : IsFiniteCentralCovering π)
  {σ : rationalSubgroup F G →* E} (hσ : IsRationalLift π σ)
  {N d : ℕ} (rho : MatrixRepresentation G (Fin N))
  (hsmooth : SmoothOfRelativeDimension d G.X.hom)
  (hcalc : AdelicDifferentialCommutator F G hsmooth)

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩

local notation "A" => AdelicGroupPoints F G
local notation "Γ" => rationalSubgroup F G
local notation "X" => LeftCosetSpace σ.range
local notation "qE" => LeftCosetSpace.mk σ.range
local notation "μ" => coverHaarMeasure hπ
local notation "UEA" => AdelicEnvelopingAlgebra F G hsmooth

/-- A polynomial weight bound and rational reduction with polynomial height
control give a growth threshold for continuous smoothing on the covering. -/
def CoverWeightedSmoothingOperatorStatement : Prop :=
  have := ‹IsAffine P.X.left›
  have := ‹IsClosedImmersion p.hom.hom.left›
  ∀ (hN : 0 < N) (hrho : IsClosedSubgroup rho)
    (ell : RealCharacterDual F P → ℝ), Continuous ell →
  ∀ (W r : ℝ), 0 < W → 0 ≤ r →
  (∀ a : A, Real.exp (ell (hK.height a)) ≤ W * adelicHeight F G rho a ^ r) →
  ∀ (Y : Set A) (M t : ℝ), 0 < M → 0 ≤ t →
  (∀ x : A, ∃ q : Γ, q.val * x ∈ Y ∧
    adelicHeight F G rho (q.val * x) ≤ M * adelicHeight F G rho x ^ t) →
  ∃ R₀ : ℝ, 0 ≤ R₀ ∧ ∀ R ≥ R₀,
  ∀ (Kf : Set (FiniteAdelicGroupPoints F G)), IsCompact Kf → MapsTo (finite F G) Y Kf →
  ∀ (S : Set (RealCharacterDual F P)), IsOpen S → MapsTo hK.height Y S →
  ∀ (h : E → ℂ), IsCoverTestFunction π h →
  (∀ x : E, π x ∈ Y → ∀ a ∈ tsupport h, hK.height (π (x * a)) ∈ S) →
  ∀ (L : Subgroup E), IsLeftInvariantUnder L h →
  ∀ (B : Type w) [NormedAddCommGroup B] [NormedSpace ℂ B] (rep : B →ₗ[ℂ] (X → ℂ)),
  (∀ b, Measurable (rep b)) →
  ∀ D : ℝ, 0 ≤ D →
  (∀ b, let I := coverChamberSquareIntegral hK hπ ell S (rep b ∘ qE)
    I < ∞ ∧ Real.sqrt I.toReal ≤ D * ‖b‖) →
  ∃ T : B →L[ℂ] UniformGrowthFrechetSpace hsmooth hcalc rho π σ hN hrho R L,
    ∀ b x, UniformGrowthFrechetSpace.toFun hsmooth hcalc rho π σ hN hrho R L (T b) x =
      coverRightConvolution hπ h (rep b ∘ qE) x

include hσ in
theorem coverWeightedSmoothingOperator :
    CoverWeightedSmoothingOperatorStatement hK hπ (σ := σ) rho hsmooth hcalc := by
  intro hN hrho ell hell W r hW hr hweight Y M t hM ht hY
  obtain ⟨R₁, hR₁, hbound⟩ := coverWeightedPointwiseConvolution hK hπ hσ N rho
    hN hrho ell hell W r hW hr hweight
  refine ⟨t * R₁, mul_nonneg ht hR₁, ?_⟩
  intro R hR Kf hKf hfin S hS hSY h hh hSupp L hL B _ _ rep hrep D hD hnorm
  let := hπ.locallyCompactSpace
  let := isHaarMeasure_coverHaarMeasure hπ
  let : MeasurableSpace (RealCharacterDual F P) := borel _
  let : BorelSpace (RealCharacterDual F P) := ⟨rfl⟩
  have hcover (x : A) : ∃ q : Γ, hK.height (q.val * x) ∈ S := by
    obtain ⟨q, hq, _⟩ := hY x
    exact ⟨q, hSY hq⟩
  have hloc (b : B) : LocallyIntegrable (rep b ∘ qE) μ :=
    coverWeightedChamberLocalIntegrability hK hπ hσ ell hell S hS hcover (rep b)
      (hrep b) (hnorm b).1
  let out (b : B) := coverRightConvolution hπ h (rep b ∘ qE)
  have hConv (b : B) := coverRightConvolutionDifferentiation d hsmooth hcalc hπ hh (hloc b)
  choose hSmooth hDerivative using fun b => (hConv b).2
  have hInvariant (k : E → ℂ) (b : B) :
      IsLeftInvariantUnder σ.range (coverRightConvolution hπ k (rep b ∘ qE)) := by
    intro q hq x
    simp only [coverRightConvolution, Function.comp_apply, mul_assoc,
      mk_subgroup_mul σ.range ⟨q, hq⟩]
  let C₀ : ℝ := (N : ℝ) ^ (∑ v : NumberField.InfinitePlace F, v.mult)
  have hC₀ : 0 < C₀ := pow_pos (by exact_mod_cast hN) _
  let H := adelicHeight F G rho
  let ν := adelicSourceNorm F G rho
  have hH (x : A) : 1 ≤ H x := one_le_adelicHeight F G rho hN x
  obtain ⟨C, hC, hpoint⟩ := hbound Kf hKf (tsupport h) hh.2.1
  have hdiff (a : UEA) : ∃ c : ℝ, 0 ≤ c ∧ ∀ b x,
      ‖coverEnvelopingValue hcalc (hSmooth b) a x‖ ≤ c * ‖b‖ * ν (π x) ^ R := by
    let k := coverConvolutionKernelDerivative hπ hcalc hh a
    obtain ⟨hk, hsub⟩ := coverConvolutionKernelDerivative_testFunction d hsmooth hcalc hπ hh a
    have hkLp : MemLp k 2 ((μ).restrict (tsupport h)) :=
      hk.1.1.memLp_of_hasCompactSupport hk.2.1
    let K₂ := ‖hkLp.toLp k‖
    refine ⟨C * M ^ R₁ * K₂ * D * C₀ ^ R, by positivity, fun b x => ?_⟩
    obtain ⟨q, hq, hqx⟩ := hY (π x)
    let y := σ q * x
    have hyπ : π y = q.val * π x := by simp only [y, map_mul, hσ q]
    have hy : π y ∈ Y := by rw [hyπ]; exact hq
    have hyHeight : H (π y) ≤ M * H (π x) ^ t := by rw [hyπ]; exact hqx
    have heq : coverEnvelopingValue hcalc (hSmooth b) a x =
        coverRightConvolution hπ k (rep b ∘ qE) y := by
      rw [hDerivative b a]
      exact (hInvariant k b (σ q) ⟨q, rfl⟩ x).symm
    rw [heq]
    have hybound := (hpoint S hS.measurableSet y (hfin hy) (hSupp y hy)
      (rep b) (hrep b) (hnorm b).1 k hkLp ((subset_tsupport k).trans hsub)).2
    refine hybound.trans ?_
    have hxy : H (π y) ^ R₁ ≤ M ^ R₁ * H (π x) ^ R := calc
      _ ≤ (M * H (π x) ^ t) ^ R₁ := Real.rpow_le_rpow (zero_le_one.trans (hH _)) hyHeight hR₁
      _ = M ^ R₁ * H (π x) ^ (t * R₁) := by
        rw [Real.mul_rpow hM.le (Real.rpow_nonneg (zero_le_one.trans (hH _)) t),
          ← Real.rpow_mul (zero_le_one.trans (hH _))]
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (hH _) hR)
        (Real.rpow_nonneg hM.le _)
    calc
      _ ≤ C * (M ^ R₁ * H (π x) ^ R) * K₂ * (D * ‖b‖) :=
        mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hxy hC) (norm_nonneg _))
          (hnorm b).2 (Real.sqrt_nonneg _)
          (mul_nonneg (mul_nonneg hC (mul_nonneg (Real.rpow_nonneg hM.le _)
            (Real.rpow_nonneg (zero_le_one.trans (hH _)) _))) (norm_nonneg _))
      _ = _ := by
        rw [show H (π x) = C₀ * ν (π x) from adelicHeight_eq_scalar_mul_sourceNorm F G rho _,
          Real.mul_rpow hC₀.le (adelicSourceNorm_pos F G rho hN _).le]
        ring
  let V := UniformGrowthFrechetSpace hsmooth hcalc rho π σ hN hrho R L
  let v (b : B) : V := by
    let s (x : E) := Classical.choose ((hSmooth b).2.1 x)
    have hs (x : E) : IsArchimedeanSlice π (out b) x (s x).val :=
      Classical.choose_spec ((hSmooth b).2.1 x)
    refine ⟨out b, hInvariant h b, (hSmooth b).1, coverRightConvolution_rightInvariant hπ hL,
      s, hs, fun a => ?_⟩
    obtain ⟨c, _, hc⟩ := hdiff a
    exact ⟨c * ‖b‖, fun x => by
      rw [← coverEnvelopingValue_of_slice hcalc hπ (hSmooth b) a (hs x)]
      exact hc b x⟩
  have hv (b : B) : UniformGrowthFrechetSpace.toFun hsmooth hcalc rho π σ hN hrho R L (v b) =
      out b := rfl
  let T : B →ₗ[ℂ] V :=
    { toFun := v
      map_add' := by
        intro b₁ b₂
        apply UniformGrowthFrechetSpace.toFun_injective hsmooth hcalc rho π σ hN hrho R L
        rw [UniformGrowthFrechetSpace.toFun_add, hv, hv, hv]
        funext x
        simp only [out, coverRightConvolution, Function.comp_apply, map_add, Pi.add_apply, mul_add]
        exact integral_add ((hConv b₁).1 x) ((hConv b₂).1 x)
      map_smul' := by
        intro z b
        apply UniformGrowthFrechetSpace.toFun_injective hsmooth hcalc rho π σ hN hrho R L
        rw [RingHom.id_apply, UniformGrowthFrechetSpace.toFun_smul, hv, hv]
        funext x
        simp only [out, coverRightConvolution, Function.comp_apply, map_smul, Pi.smul_apply,
          smul_eq_mul, mul_left_comm (h _) z, integral_const_mul] }
  refine ⟨⟨T, ?_⟩, fun b x => congrFun (hv b) x⟩
  apply UniformGrowthFrechetSpace.continuous_of_weightedDerivative
  intro a
  obtain ⟨c, hc, ha⟩ := hdiff a
  let Dₐ := (weightedDerivativeLinearMap hsmooth hcalc rho π σ hN hrho R L hπ.isCoveringMap a).comp T
  have hnormD (b : B) : ‖Dₐ b‖ ≤ c * ‖b‖ := by
    apply lp.norm_le_of_forall_le (mul_nonneg hc (norm_nonneg _))
    intro x
    change ‖weightedDerivative hsmooth hcalc rho π σ hN hrho R L a (v b) x‖ ≤ _
    let s := Classical.choose ((hSmooth b).2.1 x)
    have hs : IsArchimedeanSlice π (out b) x s.val := Classical.choose_spec ((hSmooth b).2.1 x)
    have hpos : 0 < ν (π x) ^ R := Real.rpow_pos_of_pos (adelicSourceNorm_pos F G rho hN _) _
    rw [weightedDerivative_apply_of_isArchimedeanSlice hsmooth hcalc rho π σ hN hrho R L
      hπ.isCoveringMap a (v b) x ((hv b).symm ▸ hs),
      ← coverEnvelopingValue_of_slice hcalc hπ (hSmooth b) a hs, norm_mul, norm_inv,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos, ← div_eq_mul_inv, div_le_iff₀ hpos]
    exact ha b x
  exact (Dₐ.mkContinuous c hnormD).continuous

end Langlands.Covering.CentralCover
