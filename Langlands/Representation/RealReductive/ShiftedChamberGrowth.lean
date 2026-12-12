import Langlands.Analysis.MvPolynomialEvaluationBound
import Langlands.Representation.RealReductive.CartanLengthGeometry
import Langlands.Representation.RealReductive.CompactTranslateSpherical
import Langlands.Representation.RealReductive.FaceRayDirection

/-! # Growth bounds on translates of the closed chamber -/

noncomputable section

open Set

set_option autoImplicit false

namespace Langlands.RealReductive

open Langlands.Analysis Langlands.LinearLieGroup

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra

universe u v x

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} {P : ParabolicPair R} {f : G → ℂ}

/-- Points lying strictly between zero and `T` in the chamber order. -/
def shiftedChamberSamplingRegion (P : ParabolicPair R) (T : P.splitPart) : Set P.splitPart :=
  P.openPositiveChamber ∩ (fun S => T - S) ⁻¹' P.openPositiveChamber

private theorem exists_uniform_compactTranslate_bound (hf : Continuous f)
    (hK : IsKBifiniteFunction R f) :
    ∃ (m : ℕ) (a : Fin m → R.maximalCompact × R.maximalCompact) (C : ℝ), 0 < C ∧
      ∀ (k : R.maximalCompact × R.maximalCompact) (g : G),
        ‖f ((k.1 : G) * g * (k.2 : G))‖ ≤
          C * ∑ j, ‖f (((a j).1 : G) * g * ((a j).2 : G))‖ := by
  let W := compactTranslateSpace R f
  let : FiniteDimensional ℂ W := hK
  let : CompactSpace R.maximalCompact := isCompact_iff_compactSpace.mp R.isCompact_maximalCompact
  obtain ⟨b, a, hba⟩ := exists_compactTranslateBasis f hK
  obtain ⟨n, pts, ℓ, hℓ, hinterp⟩ := exists_interpolation W
  let t (k : R.maximalCompact × R.maximalCompact) : W :=
    ⟨biTranslate (k.1 : G) (k.2 : G) f,
      biTranslate_mem_compactTranslateSpace f k (mem_compactTranslateSpace f)⟩
  have ht (k : R.maximalCompact × R.maximalCompact) :
      t k = ∑ j : Fin n, f ((k.1 : G) * pts j * (k.2 : G)) • (⟨ℓ j, hℓ j⟩ : W) := by
    apply Subtype.ext
    funext g
    simpa only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, t, biTranslate_apply] using hinterp (t k : G → ℂ) (t k).property g
  have hc (i : Fin (Module.finrank ℂ W)) :
      Continuous (fun k : R.maximalCompact × R.maximalCompact => b.repr (t k) i) := by
    have hrepr (k : R.maximalCompact × R.maximalCompact) :
        b.repr (t k) i = ∑ j : Fin n,
          f ((k.1 : G) * pts j * (k.2 : G)) * b.repr ⟨ℓ j, hℓ j⟩ i := by
      have h := congrArg (b.coord i) (ht k)
      simpa only [map_sum, map_smul, smul_eq_mul, Module.Basis.coord_apply] using h
    simp_rw [hrepr]
    exact continuous_finsetSum _ fun j _ =>
      (hf.comp (((continuous_subtype_val.comp continuous_fst).mul continuous_const).mul
        (continuous_subtype_val.comp continuous_snd))).mul continuous_const
  have hB (i : Fin (Module.finrank ℂ W)) :
      ∃ B : ℝ, 0 ≤ B ∧ ∀ k, ‖b.repr (t k) i‖ ≤ B := by
    obtain ⟨B, hB⟩ := isCompact_univ.bddAbove_image (hc i).norm.continuousOn
    exact ⟨max B 0, le_max_right _ _, fun k => (hB ⟨k, mem_univ _, rfl⟩).trans (le_max_left _ _)⟩
  choose B hB₀ hB using hB
  let C := 1 + ∑ i, B i
  have hsum : 0 ≤ ∑ i, B i := Finset.sum_nonneg fun i _ => hB₀ i
  refine ⟨_, a, C, by dsimp [C]; linarith, ?_⟩
  intro k g
  have h := congrArg (compactTranslateEvaluation f g) (b.sum_repr (t k))
  simp only [map_sum, map_smul, smul_eq_mul, compactTranslateEvaluation_apply, hba] at h
  rw [show f ((k.1 : G) * g * (k.2 : G)) = (t k : G → ℂ) g from rfl, ← h, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [norm_mul]
  refine mul_le_mul_of_nonneg_right ((hB i k).trans ?_) (norm_nonneg _)
  exact (Finset.single_le_sum (fun j _ => hB₀ j) (Finset.mem_univ i)).trans (by dsimp [C]; linarith)

namespace CoefficientExpansion

variable {X : Type x}

/-- Every exponent inherits a closed-chamber real-part bound from the leading
exponents when the expansion has positive-root shift coverage. -/
theorem exponents_sub_rho_le_of_leadingExponents_le (E : CoefficientExpansion P X)
    (hfin : E.HasFiniteLeadingExponents) (η : Module.Dual ℝ P.splitPart)
    (hη : ∀ ν ∈ E.leadingExponents, ∀ H ∈ P.closedPositiveChamber, (ν H).re - P.rho H ≤ η H) :
    ∀ ν ∈ E.exponents, ∀ H ∈ P.closedPositiveChamber, (ν H).re - P.rho H ≤ η H := by
  intro ν hν H hH
  have hshift (τ : Module.Dual ℝ P.splitPart) (hτ : τ ∈ AddSubmonoid.closure P.positiveRoots) :
      0 ≤ τ H := by
    induction hτ using AddSubmonoid.closure_induction with
    | mem α hα => exact hH α hα
    | zero => simp
    | add α β _ _ hα hβ => exact add_nonneg hα hβ
  obtain ⟨μ, hμ, τ, hτ, rfl⟩ := hfin.2 ν hν
  change ((μ H - (τ H : ℂ)).re - P.rho H) ≤ η H
  simp only [Complex.sub_re, Complex.ofReal_re]
  linarith [hη μ hμ H hH, hshift τ hτ]

variable (E : CoefficientExpansion P (R.maximalCompact × R.maximalCompact))

private abbrev splitCoordinates :=
  (Module.finBasis ℝ P.splitPart).equivFun

private theorem exists_splitCoordinates_norm_le_length :
    ∃ D : ℝ, 0 < D ∧ ∀ H : P.splitPart,
      ‖splitCoordinates (P := P) H‖ ≤ D * R.cartanLength (P.splitPartExp H : G) := by
  let L := splitCoordinates (P := P)
  let i := (P.splitPart.inclusion P.splitPart_le).codRestrict R.pSpace
    (fun H => R.mem_pSpace.mpr (P.dagger_eq H H.property))
  let e := (i.comp L.symm.toLinearMap).toContinuousLinearMap
  have he : Function.Injective e := by
    intro x y heq
    apply L.symm.injective
    apply Subtype.ext
    exact congrArg (fun z : R.pSpace => ((z : R.lieAlgebra) : 𝔸)) heq
  obtain ⟨D, hD, hnorm⟩ := R.exists_norm_le_mul_cartanLength_exp e he
  have heH (H : P.splitPart) : R.exp (e (L H) : R.lieAlgebra) = (P.splitPartExp H : G) := by
    rw [P.coe_splitPartExp]
    congr 1
    exact Subtype.ext (congrArg (fun Z : P.splitPart => (Z : 𝔸)) (L.symm_apply_apply H))
  exact ⟨D, hD, fun H => by simpa only [heH] using hnorm (L H)⟩

private theorem norm_term (ν : P.ComplexDual) (k : R.maximalCompact × R.maximalCompact)
    (H : P.splitPart) :
    ‖E.term ν k H‖ = ‖E.coefficient ν k H‖ * Real.exp ((ν H).re - P.rho H) := by
  rw [term, norm_mul, Complex.norm_exp, Complex.sub_re, Complex.ofReal_re]

/-- Leading-exponent inequalities imply a polynomial times exponential bound, uniform
in the two compact factors, on any open translate of the closed chamber. -/
theorem exists_shiftedChamberGrowthBound (hE : E.IsChamberExpansion f)
    (hfin : E.HasFiniteLeadingExponents) (hf : Continuous f)
    (hK : IsKBifiniteFunction R f) (η : Module.Dual ℝ P.splitPart)
    (hη : ∀ ν ∈ E.leadingExponents, ∀ H ∈ P.closedPositiveChamber, (ν H).re - P.rho H ≤ η H)
    {T : P.splitPart} (hT : T ∈ P.openPositiveChamber) :
    ∃ C : ℝ, 0 < C ∧
      ∀ H ∈ P.closedPositiveChamber, ∀ k₁ k₂ : R.maximalCompact,
        ‖f ((k₁ : G) * (P.splitPartExp (T + H) : G) * (k₂ : G))‖ ≤
          C * (1 + R.cartanLength (P.splitPartExp (T + H) : G)) ^ E.degreeBound *
            Real.exp (η (T + H)) := by
  classical
  let L := splitCoordinates (P := P)
  let U := (fun z => L.symm z) ⁻¹' shiftedChamberSamplingRegion P T
  have hL : Continuous L.symm := L.symm.continuous_of_finiteDimensional
  have hU : IsOpen U :=
    (P.isOpen_openPositiveChamber.inter
      (P.isOpen_openPositiveChamber.preimage (continuous_const.sub continuous_id))).preimage hL
  have hne : U.Nonempty := by
    refine ⟨L ((1 / 2 : ℝ) • T), ?_⟩
    change L.symm (L _) ∈ P.openPositiveChamber ∧ T - L.symm (L _) ∈ P.openPositiveChamber
    rw [L.symm_apply_apply, show T - (1 / 2 : ℝ) • T = (1 / 2 : ℝ) • T by module]
    have h : (1 / 2 : ℝ) • T ∈ P.openPositiveChamber := by
      intro α hα
      exact map_smul α (1 / 2 : ℝ) T ▸ mul_pos (by norm_num) (hT α hα)
    exact ⟨h, h⟩
  obtain ⟨m, pts, A, hA, hpol⟩ := exists_mvPolynomial_eval_bound E.degreeBound hU hne
  let sample (j : Fin m) := L.symm (pts j).val
  have hsamp (j : Fin m) : sample j ∈ P.openPositiveChamber := (pts j).property.1
  have hdiff (j : Fin m) : T - sample j ∈ P.openPositiveChamber := (pts j).property.2
  have hη' := E.exponents_sub_rho_le_of_leadingExponents_le hfin η hη
  let w (k : R.maximalCompact × R.maximalCompact) (ν : P.ComplexDual) :=
    ∑ j, ‖E.term ν k (sample j)‖ * Real.exp (-η (sample j))
  have hsum (k : R.maximalCompact × R.maximalCompact) : Summable (w k) :=
    summable_sum fun j _ => ((hE _ (hsamp j) k).1).mul_right _
  have hw (k : R.maximalCompact × R.maximalCompact) : 0 ≤ ∑' ν, w k ν :=
    tsum_nonneg fun ν => Finset.sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (Real.exp_nonneg _)
  obtain ⟨D, hD, hlength⟩ := exists_splitCoordinates_norm_le_length (R := R) (P := P)
  let M := max D 1
  have hnorm (H : P.splitPart) :
      (1 + ‖L H‖) ^ E.degreeBound ≤
        M ^ E.degreeBound * (1 + R.cartanLength (P.splitPartExp H : G)) ^ E.degreeBound := by
    rw [← mul_pow, mul_add, mul_one]
    exact pow_le_pow_left₀ (by positivity) (add_le_add (le_max_right _ _)
      ((hlength H).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (R.cartanLength_nonneg _)))) _
  let growth (H : P.splitPart) :=
    (1 + R.cartanLength (P.splitPartExp H : G)) ^ E.degreeBound * Real.exp (η H)
  have hpos (H : P.splitPart) : 0 ≤ growth H :=
    mul_nonneg (pow_nonneg (by linarith [R.cartanLength_nonneg (P.splitPartExp H : G)]) _)
      (Real.exp_nonneg _)
  have hsingle (H : P.splitPart) (hH : H ∈ P.closedPositiveChamber)
      (k : R.maximalCompact × R.maximalCompact) :
      ‖f ((k.1 : G) * (P.splitPartExp (T + H) : G) * (k.2 : G))‖ ≤
        (A * M ^ E.degreeBound * ∑' ν, w k ν) * growth (T + H) := by
    let Y := T + H
    have hY : Y ∈ P.openPositiveChamber := fun α hα => by
      rw [map_add]
      exact add_pos_of_pos_of_nonneg (hT α hα) (hH α hα)
    have hb (ν : P.ComplexDual) :
        ‖E.term ν k Y‖ ≤ (A * (1 + ‖L Y‖) ^ E.degreeBound * Real.exp (η Y)) * w k ν := by
      by_cases hν : ν ∈ E.exponents
      swap
      · have hz : E.coefficient ν k Y = 0 := by
          by_contra hn
          exact hν ⟨k, Y, hn⟩
        rw [norm_term, hz, norm_zero, zero_mul]
        exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by positivity)
      let r (Z : P.splitPart) := Real.exp ((ν Z).re - P.rho Z)
      have he (j : Fin m) : r Y ≤ Real.exp (η Y) * (r (sample j) * Real.exp (-η (sample j))) := by
        have hYj : Y - sample j ∈ P.closedPositiveChamber := by
          rw [show Y - sample j = (T - sample j) + H by dsimp [Y]; abel]
          intro α hα
          rw [map_add]
          exact add_nonneg ((hdiff j α hα).le) (hH α hα)
        have hbound := hη' ν hν _ hYj
        simp only [map_sub, Complex.sub_re] at hbound
        dsimp only [r]
        rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
        linarith
      have hp := hpol (E.polynomial ν k) (E.totalDegree_le ν k) (L Y)
      have hpol' : ‖E.coefficient ν k Y‖ ≤
          A * (1 + ‖L Y‖) ^ E.degreeBound * ∑ j, ‖E.coefficient ν k (sample j)‖ := by
        simpa only [coefficient, sample, ← Module.Basis.equivFun_apply,
          LinearEquiv.apply_symm_apply, L, splitCoordinates] using hp
      have hsumle : (∑ j, ‖E.coefficient ν k (sample j)‖ * r Y) ≤ Real.exp (η Y) * w k ν := by
        dsimp only [w]
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun j _ => ?_
        rw [norm_term]
        change _ ≤ Real.exp (η Y) * ((‖E.coefficient ν k (sample j)‖ * r (sample j)) *
          Real.exp (-η (sample j)))
        calc
          _ ≤ ‖E.coefficient ν k (sample j)‖ * (Real.exp (η Y) *
              (r (sample j) * Real.exp (-η (sample j)))) :=
            mul_le_mul_of_nonneg_left (he j) (norm_nonneg _)
          _ = _ := by ring
      rw [norm_term]
      change ‖E.coefficient ν k Y‖ * r Y ≤ _
      calc
        _ ≤ (A * (1 + ‖L Y‖) ^ E.degreeBound * ∑ j, ‖E.coefficient ν k (sample j)‖) * r Y :=
          mul_le_mul_of_nonneg_right hpol' (Real.exp_nonneg _)
        _ = (A * (1 + ‖L Y‖) ^ E.degreeBound) * ∑ j, ‖E.coefficient ν k (sample j)‖ * r Y := by
          rw [← Finset.sum_mul, mul_assoc]
        _ ≤ (A * (1 + ‖L Y‖) ^ E.degreeBound) * (Real.exp (η Y) * w k ν) :=
          mul_le_mul_of_nonneg_left hsumle (mul_nonneg hA.le (by positivity))
        _ = _ := (mul_assoc _ _ _).symm
    let c := A * (1 + ‖L Y‖) ^ E.degreeBound * Real.exp (η Y)
    obtain ⟨habs, ht⟩ := hE Y hY k
    calc
      _ = ‖∑' ν, E.term ν k Y‖ := congrArg norm ht.tsum_eq.symm
      _ ≤ ∑' ν, ‖E.term ν k Y‖ := norm_tsum_le_tsum_norm habs
      _ ≤ ∑' ν, c * w k ν := habs.tsum_le_tsum hb ((hsum k).mul_left c)
      _ = c * ∑' ν, w k ν := tsum_mul_left
      _ ≤ _ := by
        dsimp only [c, growth]
        calc
          _ ≤ (A * (M ^ E.degreeBound *
              (1 + R.cartanLength (P.splitPartExp Y : G)) ^ E.degreeBound) * Real.exp (η Y)) *
              ∑' ν, w k ν :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left (hnorm Y) hA.le) (Real.exp_nonneg _)) (hw k)
          _ = _ := by ring
  obtain ⟨n, a, C, hC, hcompact⟩ := exists_uniform_compactTranslate_bound hf hK
  let B := ∑ i, A * M ^ E.degreeBound * ∑' ν, w (a i) ν
  have hB : 0 ≤ B := Finset.sum_nonneg fun i _ =>
    mul_nonneg (mul_nonneg hA.le (pow_nonneg (le_trans zero_le_one (le_max_right _ _)) _)) (hw (a i))
  refine ⟨1 + C * B, by linarith [mul_nonneg hC.le hB], fun H hH k₁ k₂ => ?_⟩
  refine (hcompact (k₁, k₂) (P.splitPartExp (T + H) : G)).trans ?_
  calc
    _ ≤ C * ∑ i, (A * M ^ E.degreeBound * ∑' ν, w (a i) ν) * growth (T + H) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hsingle H hH (a i)) hC.le
    _ = (C * B) * growth (T + H) := by
      dsimp only [B]
      rw [mul_assoc C, Finset.sum_mul]
    _ ≤ (1 + C * B) * growth (T + H) := mul_le_mul_of_nonneg_right (by linarith) (hpos _)
    _ = _ := by dsimp [growth]; ring

end CoefficientExpansion

end Langlands.RealReductive
