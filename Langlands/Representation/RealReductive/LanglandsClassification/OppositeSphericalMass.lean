import Langlands.Representation.RealReductive.LanglandsClassification.OppositeCoefficientMajorant
import Langlands.Representation.RealReductive.IwasawaPositiveRootBasis
import Langlands.Representation.RealReductive.SphericalXiChamberPolynomialBound

/-! # Spherical mass on the opposite radical -/

set_option autoImplicit false

noncomputable section

namespace Langlands.RealReductive.ParabolicPair

open Function Langlands.Archimedean Langlands.LinearLieGroup MeasureTheory Set

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
attribute [local instance 100] LieRing.ofAssociativeRing

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} {P S : ParabolicPair R}
  (h : P.IsMinimalRefinement S)

local notation "N̄" => P.coverNbar (MonoidHom.id G)
local notation "Q" => G ⧸ P.inducingSubgroup
local notation "K" => R.maximalCompact
local notation "Kₘ" => P.zeroLevi.maximalCompact
local notation "dk" => R.maximalCompactHaar
local notation "dkₘ" => HarishChandraSchwartz.normalizedHaar Kₘ
local notation "T" => zeroLeviRefinement h
local notation "dₘ" => minimalIwasawaCoordinates (zeroLeviRefinement h) (isMinimal_zeroLeviRefinement h)
local notation "d" => minimalIwasawaCoordinates S (And.left h)
local notation "A" => P.inductionSplitCoord
local notation "mk" => (QuotientGroup.mk : G → Q)

attribute [local instance] RealReductiveGroup.maximalCompactMeasurableSpace
  RealReductiveGroup.maximalCompactBorelSpace
local instance : CompactSpace K := R.compactSpace_maximalCompact
local instance : CompactSpace Kₘ := P.zeroLevi.compactSpace_maximalCompact

private def compactLeviInclusion (k : Kₘ) : K :=
  ⟨((k : P.zeroLeviSubgroup) : G), P.zeroLevi_maximalCompact.le k.property⟩

private theorem inducingLevi_of_levi (z : P.leviSubgroup) :
    P.inducingLevi ⟨(z : G), P.leviSubgroup_le_inducingSubgroup z.property⟩ = z :=
  Subtype.ext (P.inducingLevi_eq z.property P.nilradicalSubgroup.one_mem (mul_one _))

private theorem zeroLeviPart_of_zeroLevi (z : P.zeroLeviSubgroup) :
    P.zeroLeviPart ⟨(z : G), z.property.1⟩ = z := by
  apply Subtype.ext
  rw [P.coe_zeroLeviPart, P.splitCoord_of_mem z.property, P.splitPartExp_zero, inv_one, mul_one]

include h in
private theorem sphericalXi_inductionZeroLeviPart_compact_mul_inducing
    (k : K) (s : P.inducingSubgroup) :
    RealReductiveGroup.sphericalXi dₘ (P.inductionZeroLeviPart ((k : G) * s)) =
      RealReductiveGroup.sphericalXi dₘ (P.zeroLeviPart (P.inducingLevi s)) := by
  let g : G := (k : G) * s
  let c := P.compactPart g
  let r := P.inducingPart g
  let z := r * s⁻¹
  have hcr : (c : G) * r = (k : G) * s := P.compactPart_mul_inducingPart g
  have hz : (z : G) = (c : G)⁻¹ * (k : G) := by
    change (r : G) * (s : G)⁻¹ = (c : G)⁻¹ * (k : G)
    rw [← inv_mul_cancel_left (c : G) (r : G), hcr]
    simp only [mul_assoc, mul_inv_cancel, mul_one]
  have hzK : (z : G) ∈ K :=
    hz ▸ R.maximalCompact.mul_mem (R.maximalCompact.inv_mem c.property) k.property
  have hzM := P.mem_zeroLeviSubgroup_of_mem_inducing hzK z.property
  let zₘ : P.zeroLeviSubgroup := ⟨z, hzM⟩
  let j : Kₘ := ⟨zₘ, by rw [P.zeroLevi_maximalCompact]; exact hzK⟩
  have hL : P.inducingLevi z = ⟨(z : G), hzM.1⟩ :=
    Subtype.ext (P.inducingLevi_eq hzM.1 P.nilradicalSubgroup.one_mem (mul_one _))
  have hzs : z * s = r := inv_mul_cancel_right r s
  change RealReductiveGroup.sphericalXi dₘ (P.zeroLeviPart (P.inducingLevi r)) = _
  rw [← hzs, map_mul, map_mul, hL, zeroLeviPart_of_zeroLevi zₘ]
  exact RealReductiveGroup.sphericalXi_compact_mul dₘ j _

private theorem sphericalXi_eq_compactLeviAverage (a : G) :
    RealReductiveGroup.sphericalXi d a =
      ∫ k : K, ∫ j : Kₘ, Real.exp (-S.rho
        (S.inductionSplitCoord (a * (k : G) * ((j : P.zeroLeviSubgroup) : G)))) ∂dkₘ ∂dk := by
  let F (k : K) (j : Kₘ) := Real.exp (-S.rho
    (S.inductionSplitCoord (a * (k : G) * ((j : P.zeroLeviSubgroup) : G))))
  have hF : Continuous (uncurry F) :=
    (S.rho.continuous_of_finiteDimensional.comp (S.continuous_inductionSplitCoord.comp
      ((continuous_const.mul (continuous_subtype_val.comp continuous_fst)).mul
        (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd))))).neg.rexp
  have hFi := hF.integrable_of_hasCompactSupport (μ := Measure.prod dk dkₘ)
    (HasCompactSupport.of_compactSpace _)
  change RealReductiveGroup.sphericalXi d a = ∫ k, ∫ j, F k j ∂dkₘ ∂dk
  rw [integral_integral_swap hFi]
  have hinner (j : Kₘ) :
      (∫ k, F k j ∂dk) = ∫ k : K, Real.exp (-S.rho (S.inductionSplitCoord (a * (k : G)))) ∂dk := by
    simpa only [F, Subgroup.coe_mul, mul_assoc, compactLeviInclusion] using
      integral_mul_right_eq_self (μ := dk)
        (fun k : K => Real.exp (-S.rho (S.inductionSplitCoord (a * (k : G)))))
        (compactLeviInclusion j)
  simp_rw [hinner]
  rw [integral_const, Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
  have he := S.sphericalXi_mul_inv_eq_integral_splitWeights h.1 a 1
  simpa only [inv_one, mul_one, one_mul, S.inductionSplitCoord_compact, map_zero, neg_zero,
    Real.exp_zero, RealReductiveGroup.maximalCompactHaar, HarishChandraSchwartz.normalizedHaar] using he

include h in
private theorem exp_neg_rho_refinement_mul_inducing
    (X : P.splitPart) (k : K) (j : Kₘ) (n : N̄) (s : P.inducingSubgroup)
    (hs : (k : G) * (s : G) = n) :
    let m := P.zeroLeviPart (P.inducingLevi s)
    let a : G := P.splitPartExp X
    let z : G := P.oppositeSplitConj X n
    Real.exp (-S.rho (S.inductionSplitCoord (a * (k : G) * ((j : P.zeroLeviSubgroup) : G)))) =
      Real.exp (P.rho (A n) - P.rho X) *
        Real.exp (-S.rho (S.inductionSplitCoord (z * ((m⁻¹ * (j : P.zeroLeviSubgroup) : P.zeroLeviSubgroup) : G)))) := by
  intro m a z
  let aP : P.inducingSubgroup := ⟨a, P.leviSubgroup_le_inducingSubgroup (P.splitPartExp X).property⟩
  let jL : P.leviSubgroup := ⟨((j : P.zeroLeviSubgroup) : G), (j : P.zeroLeviSubgroup).property.1⟩
  let jP : P.inducingSubgroup := ⟨(jL : G), P.leviSubgroup_le_inducingSubgroup jL.property⟩
  have he : a * (k : G) * ((j : P.zeroLeviSubgroup) : G) = z * (↑(aP * s⁻¹ * jP) : G) := by
    rw [show z = a * (n : G) * a⁻¹ from P.coe_oppositeSplitConj X n, ← hs]
    change a * (k : G) * ((j : P.zeroLeviSubgroup) : G) =
      (a * ((k : G) * (s : G)) * a⁻¹) * (a * (s : G)⁻¹ * ((j : P.zeroLeviSubgroup) : G))
    group
  have hz : P.inducingLevi (aP * s⁻¹ * jP) = P.splitPartExp X * (P.inducingLevi s)⁻¹ * jL := by
    rw [map_mul, map_mul, map_inv, inducingLevi_of_levi, inducingLevi_of_levi]
  have hm : P.zeroLeviPart (P.inducingLevi (aP * s⁻¹ * jP)) =
      m⁻¹ * (j : P.zeroLeviSubgroup) := by
    have ha := P.zeroLeviPart_mul_splitPartExp (P.splitPartExp X)
    rw [P.splitCoord_splitPartExp] at ha
    have ha₁ : P.zeroLeviPart (P.splitPartExp X) = 1 := by
      apply Subtype.ext
      exact (mul_left_inj (a := (a : G))).mp (ha.trans (one_mul _).symm)
    rw [hz, map_mul, map_mul, map_inv, ha₁, one_mul]
    exact congrArg (m⁻¹ * ·) (zeroLeviPart_of_zeroLevi (j : P.zeroLeviSubgroup))
  have hX : P.splitCoord (P.inducingLevi (aP * s⁻¹ * jP)) = X - A n := by
    rw [hz, P.splitCoord_mul, P.splitCoord_mul, P.splitCoord_splitPartExp,
      P.splitCoord_inv, P.splitCoord_of_mem (m := jL) (j : P.zeroLeviSubgroup).property, add_zero,
      ← hs, P.inductionSplitCoord_compact_mul_inducing, sub_eq_add_neg]
  rw [he, inductionSplitCoord_refinement_mul_inducing h, hm, hX, map_add, rho_eq_refinementSplit_add_refinementLevi h
    (Submodule.inclusion h.2.1 (X - A n))]
  change Real.exp (-(S.rho _ + (P.rho _ + (T).rho _))) = _
  simp only [Submodule.inclusion_apply, refinementSplitProjection_inclusion h,
    refinementLeviProjection_inclusion h, map_zero, map_sub, ← Real.exp_add]
  congr 1
  ring

private theorem integral_exp_neg_rho_zeroLevi (m : P.zeroLeviSubgroup) :
    (∫ j : Kₘ, Real.exp (-S.rho (S.inductionSplitCoord ((m * (j : P.zeroLeviSubgroup) :
      P.zeroLeviSubgroup) : G))) ∂dkₘ) = RealReductiveGroup.sphericalXi dₘ m := by
  let mL : P.leviSubgroup := ⟨(m : G), m.property.1⟩
  let s : P.inducingSubgroup := ⟨(mL : G), P.leviSubgroup_le_inducingSubgroup mL.property⟩
  have hs : P.inducingLevi s = mL := inducingLevi_of_levi mL
  have hm : (m : G) = (↑(1 : K) : G) * (s : G) := (one_mul _).symm
  have hA : A (m : G) = 0 := by
    rw [hm, P.inductionSplitCoord_compact_mul_inducing, hs, P.splitCoord_of_mem (m := mL) m.property]
  have hXi := sphericalXi_inductionZeroLeviPart_compact_mul_inducing h (1 : K) s
  rw [← hm, hs, zeroLeviPart_of_zeroLevi m] at hXi
  change (∫ j : Kₘ, Real.exp (-S.rho (S.inductionSplitCoord
    ((m : G) * ((j : P.zeroLeviSubgroup) : G)))) ∂dkₘ) = _
  rw [integral_refined_splitWeight h, hA, map_zero, neg_zero, Real.exp_zero, one_mul, hXi]

variable [MeasurableSpace (G ⧸ P.inducingSubgroup)] [BorelSpace (G ⧸ P.inducingSubgroup)]
  [MeasurableSpace (P.coverNbar (MonoidHom.id G))] [BorelSpace (P.coverNbar (MonoidHom.id G))]

/-- On any measurable subset compressed into a fixed compact set by a split element, the
unshifted opposite weight has mass bounded by a constant times normalized spherical Xi. -/
theorem exists_integral_oppositeXiWeight_zero_le (hR : R.IsInnerType) {L : Set G} (hL : IsCompact L) :
    ∃ B : ℝ, ∀ (X : P.splitPart) {E : Set N̄}, MeasurableSet E →
      (∀ n ∈ E, (P.oppositeSplitConj X n : G) ∈ L) →
      (∫ n in E, oppositeXiWeight h 0 n ∂P.oppositeHaar) ≤
        Real.exp B * (Real.exp (P.rho X) * RealReductiveGroup.sphericalXi d (P.splitPartExp X : G)) := by
  obtain ⟨B, hB⟩ := S.exists_bound_inductionSplitCoord_left_compact (-S.rho) hL
  refine ⟨B, fun X E hE hEL => ?_⟩
  let a : G := P.splitPartExp X
  let F : N̄ → ℝ := E.indicator fun n =>
    Real.exp (2 * P.rho (A n) - (B + P.rho X)) * oppositeXiWeight h 0 n
  let J (k : K) (j : Kₘ) := Real.exp (-S.rho
    (S.inductionSplitCoord (a * (k : G) * ((j : P.zeroLeviSubgroup) : G))))
  let U (k : K) : ℝ := ∫ j : Kₘ, J k j ∂dkₘ
  let V (k : K) : ℝ := extend P.oppositeCellMap F 0 (mk (k : G))
  have hJ : Continuous (uncurry J) :=
    (S.rho.continuous_of_finiteDimensional.comp (S.continuous_inductionSplitCoord.comp
      ((continuous_const.mul (continuous_subtype_val.comp continuous_fst)).mul
        (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd))))).neg.rexp
  let : SecondCountableTopology G := R.secondCountableTopology
  have hU : Continuous U := by
    simpa only [U, Measure.restrict_univ] using
      continuous_parametric_integral_of_continuous (μ := dkₘ) hJ isCompact_univ
  have hU₀ (k : K) : 0 ≤ U k := integral_nonneg fun _ => Real.exp_nonneg _
  have hF₀ : Continuous (fun n : N̄ =>
      Real.exp (2 * P.rho (A n) - (B + P.rho X)) * oppositeXiWeight h 0 n) :=
    ((continuous_const.mul (P.rho.continuous_of_finiteDimensional.comp
      (P.continuous_inductionSplitCoord.comp continuous_subtype_val))).sub continuous_const).rexp.mul
        (continuous_oppositeXiWeight h 0)
  have hF : Measurable F := hF₀.measurable.indicator hE
  have hV : Measurable V := ((P.isOpenEmbedding_oppositeCellMap.measurableEmbedding.measurable_extend
    hF measurable_const).comp (QuotientGroup.continuous_mk.comp continuous_subtype_val).measurable)
  have hV₀ (k : K) : 0 ≤ V k := by
    rcases em (mk (k : G) ∈ range P.oppositeCellMap) with ⟨n, hn⟩ | hn
    · dsimp only [V]
      rw [← hn, P.isOpenEmbedding_oppositeCellMap.injective.extend_apply]
      exact indicator_nonneg (fun _ _ => mul_nonneg (Real.exp_nonneg _) (oppositeXiWeight_pos h 0 _).le) _
    · dsimp only [V]
      rw [extend_apply' _ _ _ hn]
      exact le_rfl
  have hVU (k : K) : V k ≤ U k := by
    rcases em (mk (k : G) ∈ range P.oppositeCellMap) with ⟨n, hn⟩ | hn
    · dsimp only [V]
      rw [← hn, P.isOpenEmbedding_oppositeCellMap.injective.extend_apply]
      by_cases hnE : n ∈ E
      · let s : P.inducingSubgroup := ⟨(k : G)⁻¹ * n, QuotientGroup.eq.mp hn.symm⟩
        have hs : (k : G) * (s : G) = n := mul_inv_cancel_left _ _
        let m := P.zeroLeviPart (P.inducingLevi s)
        let z : G := P.oppositeSplitConj X n
        let w (j : Kₘ) : G := (↑(m⁻¹ * (j : P.zeroLeviSubgroup)) : G)
        let c := Real.exp (P.rho (A n) - P.rho X - B)
        have hdom (j : Kₘ) :
            c * Real.exp (-S.rho (S.inductionSplitCoord (w j))) ≤ J k j := by
          have he := exp_neg_rho_refinement_mul_inducing h X k j n s hs
          change J k j = Real.exp (P.rho (A n) - P.rho X) *
            Real.exp (-S.rho (S.inductionSplitCoord (z * w j))) at he
          dsimp only [c]
          rw [he, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
          have hb := hB z (hEL n hnE) (w j)
          change -S.rho (S.inductionSplitCoord (w j)) - -S.rho (S.inductionSplitCoord (z * w j)) ≤ B at hb
          linarith
        have hc : Continuous (fun j => c * Real.exp (-S.rho (S.inductionSplitCoord (w j)))) :=
          continuous_const.mul (S.rho.continuous_of_finiteDimensional.comp
            (S.continuous_inductionSplitCoord.comp (continuous_subtype_val.comp
              (continuous_const.mul continuous_subtype_val)))).neg.rexp
        calc
          F n = ∫ j, c * Real.exp (-S.rho (S.inductionSplitCoord (w j))) ∂dkₘ := by
            rw [integral_const_mul, integral_exp_neg_rho_zeroLevi h]
            have hm := sphericalXi_inductionZeroLeviPart_compact_mul_inducing h k s
            rw [hs] at hm
            rw [RealReductiveGroup.sphericalXi_inv, ← hm]
            simp only [F, indicator_of_mem hnE, oppositeXiWeight, add_zero, c, ← mul_assoc, ← Real.exp_add]
            congr 2
            ring
          _ ≤ U k := integral_mono
            (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
            ((hJ.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
              (HasCompactSupport.of_compactSpace _)) hdom
      · simpa only [F, indicator_of_notMem hnE] using hU₀ k
    · simpa only [V, extend_apply' _ _ _ hn, Pi.zero_apply] using hU₀ k
  have hu : Integrable U dk := hU.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hv : Integrable V dk := hu.mono' hV.aestronglyMeasurable
    (ae_of_all _ fun k => by rw [Real.norm_of_nonneg (hV₀ k)]; exact hVU k)
  have hi := integral_mono hv hu hVU
  rw [← sphericalXi_eq_compactLeviAverage h a] at hi
  rw [show (∫ k, V k ∂dk) = ∫ n : N̄, P.oppositeCompactWeight (n : G) * F n ∂P.oppositeHaar from
    P.integral_extend_oppositeCell hR hF] at hi
  have he (n : N̄) : P.oppositeCompactWeight (n : G) * F n =
      Real.exp (-(B + P.rho X)) * E.indicator (oppositeXiWeight h 0) n := by
    by_cases hn : n ∈ E
    · simp only [F, hn, indicator_of_mem, oppositeCompactWeight, ← mul_assoc, ← Real.exp_add]
      congr 2
      ring
    · simp only [F, indicator_of_notMem hn, mul_zero]
  simp_rw [he, integral_const_mul, integral_indicator hE] at hi
  have hc : Real.exp (B + P.rho X) * Real.exp (-(B + P.rho X)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hi' := mul_le_mul_of_nonneg_left hi (Real.exp_nonneg (B + P.rho X))
  rwa [← mul_assoc, hc, one_mul, Real.exp_add, mul_assoc] at hi'

/-- The unshifted weight has polynomial mass on measurable sets whose images along the
regular contraction ray lie in a fixed compact set. -/
theorem exists_oppositeRay_mass_polynomial_bound (hR : R.IsInnerType) {L : Set G}
    (hL : IsCompact L) :
    ∃ (C : ℝ) (degree : ℕ), 0 < C ∧
      ∀ (t : ℝ), 0 ≤ t → ∀ {E : Set N̄}, MeasurableSet E →
        (∀ n ∈ E, (P.oppositeSplitConj (t • P.regularElement) n : G) ∈ L) →
        (∫ n in E, oppositeXiWeight h 0 n ∂P.oppositeHaar) ≤ C * (1 + t) ^ degree := by
  obtain ⟨B, hB⟩ := exists_integral_oppositeXiWeight_zero_le h hR hL
  obtain ⟨r, b, α, hpos, hroot, _⟩ := (d).positiveRootBasis
  obtain ⟨C, degree, hC, hbound⟩ := (d).sphericalXiChamberPolynomialBound b α hpos hroot
  let e : S.splitPart →ₗ[ℝ] (d).split :=
    S.splitLieInclusion.codRestrict (d).split.toSubmodule fun X => X.property
  let β (i : Fin r) : Module.Dual ℝ S.splitPart := (α i).comp e
  have hβ (i : Fin r) : β i ∈ S.positiveRoots := by
    have hp : 0 < β i S.regularElement := hpos i
    have hne : (↑(b i : R.lieAlgebra) : 𝔸) ≠ 0 := by
      intro hz
      exact b.ne_zero i (Subtype.ext (Subtype.ext hz))
    have hb : (↑(b i : R.lieAlgebra) : 𝔸) ∈ S.rootSpace (β i) :=
      S.mem_rootSpace.mpr ⟨(b i : R.lieAlgebra).property,
        fun X => congrArg Subtype.val (hroot i (e X))⟩
    refine ⟨⟨?_, ?_⟩, hp⟩
    · intro hz
      exact hp.ne' (by rw [hz, LinearMap.zero_apply])
    · intro hz
      exact hne (by simpa only [hz, Submodule.mem_bot] using hb)
  let H : R.pSpace := ⟨P.regularLie, R.mem_pSpace.mpr (P.dagger_eq _ P.regular_mem)⟩
  let length := R.cartanLength (P.splitPartExp P.regularElement : G)
  have hlength : 0 ≤ length := R.cartanLength_nonneg _
  refine ⟨Real.exp B * C * (1 + length) ^ degree, degree, by positivity, ?_⟩
  intro t ht E hE hEL
  let X := t • P.regularElement
  let Y : S.splitPart := ⟨(X : 𝔸), h.2.1 X.property⟩
  have hchamber (i : Fin r) : 0 ≤ α i (e Y) := by
    change 0 ≤ (β i).comp (Submodule.inclusion h.2.1) X
    rcases restrict_positiveRoot_refinement h (hβ i) with hzero | hp
    · rw [hzero, LinearMap.zero_apply]
    · rw [show X = t • P.regularElement from rfl, map_smul, smul_eq_mul]
      exact mul_nonneg ht hp.2.le
  have hρ : (d).rho (e Y) = P.rho X := by
    rw [S.minimalIwasawaCoordinates_rho h.1]
    change S.rho Y = P.rho X
    rw [rho_eq_refinementSplit_add_refinementLevi h Y]
    simp only [Y, refinementSplitProjection_inclusion h, refinementLeviProjection_inclusion h,
      map_zero, add_zero]
  have hlength_eq : R.cartanLength (P.splitPartExp X : G) = t * length := by
    change R.cartanLength (R.exp ((t • H : R.pSpace) : R.lieAlgebra)) =
      t * R.cartanLength (R.exp (H : R.lieAlgebra))
    rw [R.cartanLength_exp_eq_sqrt_traceForm, R.cartanLength_exp_eq_sqrt_traceForm]
    simp only [SetLike.val_smul, map_smul, LinearMap.smul_apply, smul_eq_mul]
    rw [show t * (t * involutionTraceForm R.dagger (H : R.lieAlgebra)
        (H : R.lieAlgebra)) / 2 =
      (t * t) * (involutionTraceForm R.dagger (H : R.lieAlgebra) (H : R.lieAlgebra) / 2)
        by ring,
      Real.sqrt_mul (mul_nonneg ht ht), Real.sqrt_mul_self ht]
  have hXi := hbound (e Y) hchamber
  rw [hρ, show R.exp (e Y : R.lieAlgebra) = (P.splitPartExp X : G) from rfl, hlength_eq] at hXi
  calc
    _ ≤ Real.exp B * (Real.exp (P.rho X) * RealReductiveGroup.sphericalXi d (P.splitPartExp X : G)) :=
      hB X hE hEL
    _ ≤ Real.exp B * (Real.exp (P.rho X) *
        (C * Real.exp (-P.rho X) * (1 + t * length) ^ degree)) := by gcongr
    _ = (Real.exp B * C) * (1 + t * length) ^ degree := by
      have he : Real.exp (P.rho X) * Real.exp (-P.rho X) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      calc
        _ = (Real.exp B * C) * ((Real.exp (P.rho X) * Real.exp (-P.rho X)) *
            (1 + t * length) ^ degree) := by ring
        _ = _ := by rw [he, one_mul]
    _ ≤ (Real.exp B * C) * ((1 + length) * (1 + t)) ^ degree := by
      gcongr
      nlinarith
    _ = _ := by rw [mul_pow]; ring

end Langlands.RealReductive.ParabolicPair
