import Langlands.Global.AdelicIntertwiningModerateGrowthProof
import Langlands.Global.AdelicIntertwiningAutomorphyReduction
import Langlands.Global.AdelicEisensteinLineContinuation
import Langlands.Global.AdelicLeadingCuspidalInjectivityReduction
import Langlands.Global.AdelicStandardParabolicIwasawa
import Langlands.Global.AdelicIntertwiningParameterShift
import Langlands.Representation.Plancherel.ParabolicRepresentedComparison

/-! # Uniform convergence of the intertwining integral on an imaginary translate -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory Set
open scoped CategoryTheory.MonObj Topology

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Global.StandardParabolicFamily

open GroupScheme AdelicGroupPoints RepresentationGrowth Automorphic.GroupSchemeFunctions
  RealTorusSpace Langlands.Group.RelativeWeylIndexing

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  (fam : StandardParabolicFamily F G) (I J : StandardIndex F G fam.i fam.ν)
  {K : Subgroup (AdelicGroupPoints F G)} (hK : IsIwasawaCompact (fam.p I) K)
  {n : ℕ}

attribute [local instance] StandardParabolicFamily.isClosedImmersion_p StandardParabolicFamily.closedU

local notation "A" => AdelicGroupPoints F G
local notation "P" => fam.P I
local notation "p" => fam.p I
local notation "rad" => fam.iU J ≫ fam.p J
local notation "Z" => Fin n → ℝ
local notation "Ξ" => parabolicQuotientSubgroup F p (fam.iU I) (fam.l I)

set_option maxHeartbeats 1200000 in
private theorem continuous_imaginaryHeightPower (e : Z →ₗ[ℝ] RealCharacterParameter F P) :
    Continuous fun z : Z × A => hK.heightPower (imaginaryParameter F P (e z.1)) z.2 := by
  classical
  let L := (imaginaryParameter F P).comp e
  let b (i : Fin n) : Fin n → ℝ := Pi.single i 1
  have expand (t : Fin n → ℝ) : t = ∑ i, t i • b i := by
    have hsingle (i : Fin n) : t i • b i = Pi.single i (t i) := by
      ext j
      by_cases h : j = i
      · subst j
        simp [b]
      · simp [b, Pi.single_eq_of_ne h]
    simp only [hsingle]
    ext j
    simp only [Finset.sum_apply, Finset.sum_pi_single, Finset.mem_univ, ite_true]
  have he (t : Fin n → ℝ) (x : A) :
      complexParameterPairing F P (L t) (hK.height x) =
        ∑ i, t i • complexParameterPairing F P (L (b i)) (hK.height x) := by
    let M : Z →ₗ[ℝ] ℂ :=
      ((LinearMap.applyₗ (R := ℝ) (M₂ := ℂ) (hK.height x)).comp
        ((complexParameterPairing F P).restrictScalars ℝ)).comp L
    change M t = ∑ i, t i • M (b i)
    conv_lhs => rw [expand t]
    simp only [map_sum, map_smul]
  have hsum : Continuous fun z : Z × A =>
      ∑ i, z.1 i • complexParameterPairing F P (L (b i)) (hK.height z.2) :=
    continuous_finsetSum _ fun i _ =>
      ((continuous_apply i).comp continuous_fst).smul
        ((continuous_complexParameterPairing_apply (L (b i))).comp
          (hK.continuous_height.comp continuous_snd))
  change Continuous (fun z : Z × A =>
    Complex.exp (complexParameterPairing F P (L z.1) (hK.height z.2)))
  rw [show (fun z : Z × A =>
    Complex.exp (complexParameterPairing F P (L z.1) (hK.height z.2))) =
    (fun z => Complex.exp (∑ i, z.1 i • complexParameterPairing F P (L (b i)) (hK.height z.2)))
    from funext fun z => congrArg Complex.exp (he z.1 z.2)]
  exact Complex.continuous_exp.comp hsum

private theorem continuous_shiftedHeightPower
    (σ : ComplexCharacterParameter F P) (e : Z →ₗ[ℝ] RealCharacterParameter F P) :
    Continuous fun z : Z × A =>
      hK.heightPower (σ + imaginaryParameter F P (e z.1)) z.2 := by
  have heq : (fun z : Z × A => hK.heightPower (σ + imaginaryParameter F P (e z.1)) z.2) =
      fun z => hK.heightPower σ z.2 * hK.heightPower (imaginaryParameter F P (e z.1)) z.2 :=
    funext fun z => hK.heightPower_add' _ _ _
  rw [heq]
  exact ((hK.continuous_heightPower σ).comp continuous_snd).mul
    (fam.continuous_imaginaryHeightPower I hK e)

set_option maxHeartbeats 2600000 in
/-- In the regular convergence region, each Weyl intertwining integral
has a common polynomial height bound along the imaginary translate.
It is jointly continuous in the imaginary coordinates and adelic
point, and left invariant under the rational target Levi. -/
theorem exists_shiftedIntertwiningIntegral_bounds
    [Fintype (relativeWeylGroup fam.i)]
    [Mono (CommGroupScheme.groupHom (fam.f I)).hom.hom.left]
    {N : ℕ} (rho : MatrixRepresentation G (Fin N)) (hN : 0 < N) (hρ : IsClosedSubgroup rho)
    {φ : A → ℂ} (hφ : Continuous φ) (hInv : IsLeftInvariantUnder F G Ξ φ)
    (hGrowth : HasModerateGrowthFunction F G rho φ) :
    ∃ R : ℝ, ∀ σ, (fam.rootPresentation I).IsRegularParameter
        (fam.isCompatible I).splitComponent.isCentralSplitTorus.1.1
        fam.maximalSplit.isSplitSubtorus.1 R σ →
      ∀ (w : Over.mk (𝟙 (Spec (CommRingCat.of F))) ⟶ G.X)
        (c : fam.M J ⟶ fam.M I),
        IsWeylConjugation p (fam.l I) (fam.p J) (fam.l J) w c →
        ∀ e : Z →ₗ[ℝ] RealCharacterParameter F P,
          let E (t : Z) := hK.intertwiningIntegral (fam.iU I) rad w φ
            (σ + imaginaryParameter F P (e t))
          Continuous (fun z : Z × A => E z.1 z.2) ∧
            (∀ t, IsLeftInvariantUnder F G (rationalImage F (fam.l J ≫ fam.p J)) (E t)) ∧
            ∃ (B d : ℝ), 0 ≤ B ∧ 0 ≤ d ∧ ∀ t g, ‖E t g‖ ≤ B * adelicHeight F G rho g ^ d := by
  let : Mono fam.i.hom.hom.left := fam.maximalSplit.isSplitSubtorus.mono
  let r := fam.rootPresentation I
  let hU := fam.isUnipotentRadical I
  let hV := fam.isUnipotentRadical J
  let hp := (fam.isCompatible J).parabolic
  let hMul := Langlands.Plancherel.parabolicRadical_isIso_subgroupMultiplication (fam.rootPresentation J)
    fam.connectedReductive hV
  obtain ⟨R, hR⟩ := eisensteinGlobalMajorant F G P (fam.M I) (fam.U I) (fam.A I)
    p (fam.iU I) (fam.l I) (fam.a I) r
    (fam.isCompatible I).splitComponent.isCentralSplitTorus.1.1 fam.maximalSplit.isSplitSubtorus.1
    fam.connectedReductive hU hK rho hN hρ φ hInv hGrowth
  refine ⟨R, fun σ hσ w c hw e => ?_⟩
  intro E
  obtain ⟨b, d, hb, hb₀, hd, hBound⟩ := hR σ hσ
  let W := innerAdelicPoint F G w
  let V := AdelicSubgroupPoints.adelicPoints F G (SubgroupFunctor.range rad)
  let Γ := intertwiningRationalSubgroup F p (fam.iU I) rad W
  let dΓ := intertwiningMeasure F p (fam.iU I) rad W
  have hcls : ∀ δ δ' : AdelicSubgroupPoints.rationalSubgroup F G (SubgroupFunctor.range rad),
      intertwiningRationalCoset F p w δ = intertwiningRationalCoset F p w δ' →
        δ'.val * δ.val⁻¹ ∈ Γ := by
    intro δ δ' h
    have hrel := QuotientGroup.rightRel_apply.mp (Quotient.exact h)
    rw [parabolicRationalSubgroup, Subgroup.mem_subgroupOf] at hrel
    obtain ⟨u, _, hu⟩ := hrel
    exact mul_inv_mem_intertwiningRationalSubgroup r w fam.connectedReductive hU
      hp hV hMul hw δ.2 δ'.2 ⟨u, hu⟩
  obtain ⟨B, hBint, hB₀, hB⟩ := exists_integrable_unfolding_majorant hK rad w rho hN
    hV.1.smooth hV.1.connectedSpace hV.1.isUnipotent Γ
    (isDiscrete_intertwiningRationalSubgroup F p (fam.iU I) rad W)
    hcls (fam.isCompatible I).levi hU φ hInv σ b hb hb₀ d hd hBound
  have hBInt : Integrable B dΓ := hBint
  let H := adelicHeight F G rho
  let L (z : Z × A) (q : LeftCosetSpace Γ) :=
    hK.intertwiningIntegrand (fam.iU I) rad w φ (σ + imaginaryParameter F P (e z.1)) z.2 q
  have hL (z : Z × A) (q : LeftCosetSpace Γ) : ‖L z q‖ ≤ B q * H z.2 ^ d := by
    have heq : ‖L z q‖ = ‖hK.parameterTwist φ σ (W⁻¹ * (q.out : V).val * z.2)‖ := by
      simp only [L, W, IsIwasawaCompact.intertwiningIntegrand, IsIwasawaCompact.parameterTwist,
        norm_mul, hK.norm_heightPower, map_add, EisensteinLine.parameterRealPart_imaginaryParameter',
        add_zero]
    rw [heq]
    exact hB q z.2
  refine ⟨?_, ?_, ∫ q, B q ∂dΓ, d, integral_nonneg hB₀, hd, fun t g => ?_⟩
  · let hClosed := AdelicSubgroupPoints.isClosed_adelicPoints_range F G rad
    let : LocallyCompactSpace V := hClosed.locallyCompactSpace
    let : PolishSpace V := hClosed.polishSpace
    let : BorelSpace (LeftCosetSpace Γ) := LeftCosetSpace.discreteQuotientBorelSpace Γ
      (isDiscrete_intertwiningRationalSubgroup F p (fam.iU I) rad W)
    have hu : IsLeftInvariantUnder F G (parabolicUnipotentImage F p (fam.iU I)) φ :=
      fun x hx => hInv x (Subgroup.mem_sup_left hx)
    rw [continuous_iff_continuousAt]
    intro z₀
    obtain ⟨C, hC, hCn⟩ := exists_compact_mem_nhds z₀.2
    obtain ⟨D, hD⟩ := (hC.image (continuous_adelicHeight F G rho hN)).bddAbove
    have hCn' : Prod.snd ⁻¹' C ∈ 𝓝 z₀ := continuous_snd.continuousAt.preimage_mem_nhds hCn
    let D₀ := max D 1
    change ContinuousAt (fun z => ∫ q, L z q ∂dΓ) z₀
    refine continuousAt_of_dominated (bound := fun q => B q * D₀ ^ d) ?_ ?_ (hBInt.mul_const _) ?_
    · exact Filter.Eventually.of_forall fun z =>
        (hK.continuous_intertwiningIntegrand (fam.iU I) rad w hU.1.isUnipotent hu hφ
          (σ + imaginaryParameter F P (e z.1)) z.2).aestronglyMeasurable
    · filter_upwards [hCn'] with z hz
      exact Filter.Eventually.of_forall fun q => (hL z q).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (zero_le_one.trans (one_le_adelicHeight F G rho hN z.2))
          ((hD ⟨z.2, hz, rfl⟩).trans (le_max_left _ _)) hd) (hB₀ q))
    · refine Filter.Eventually.of_forall fun q => ?_
      let a := W⁻¹ * (q.out : V).val
      have hArg : Continuous (fun z : Z × A => a * z.2) :=
        continuous_const.mul continuous_snd
      have hPow := (fam.continuous_shiftedHeightPower I hK σ e).comp (continuous_fst.prodMk hArg)
      exact ((hφ.comp hArg).mul hPow).continuousAt
  · intro t x hx g
    obtain ⟨m, hm⟩ := hx
    change map F (fam.M J) G (fam.l J ≫ fam.p J) (rational F (fam.M J) m) = x at hm
    rw [← hm]
    exact hK.intertwiningIntegral_levi_rational_mul hw hU (fam.isCompatible I).levi hV hInv
      (σ + imaginaryParameter F P (e t)) m g
  · change ‖∫ q, L (t, g) q ∂dΓ‖ ≤ _
    calc
      _ ≤ ∫ q, B q * H g ^ d ∂dΓ :=
        norm_integral_le_of_norm_le (hBInt.mul_const _) (Filter.Eventually.of_forall (hL (t, g)))
      _ = _ := integral_mul_const _ _

end Langlands.Global.StandardParabolicFamily
