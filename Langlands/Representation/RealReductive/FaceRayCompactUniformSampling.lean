import Langlands.Representation.RealReductive.FaceRayClosedSplitSampling
import Langlands.Representation.RealReductive.ZeroLeviClosedCartanContinuity
import Langlands.Representation.RealReductive.ZeroLeviCompactTranslateLimit
import Batteries.Tactic.OpenPrivate
import Mathlib.Algebra.Polynomial.Eval.Defs

/-! # Exact face-ray samples on compact subsets of the zero Levi -/

noncomputable section

set_option autoImplicit false

open Filter Metric Module Polynomial Set Langlands.Analysis
open scoped InnerProductSpace Topology

namespace Langlands.RealReductive.CoefficientExpansion

open private splitSample from Langlands.Representation.RealReductive.ZeroLeviCompactTranslateLimit
open private eventually_polynomial_mul_decay from Langlands.Analysis.HolomorphicRayCoefficientRecovery

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} (P₀ : ParabolicPair R)

local instance compactUniformNormedRing : NormedRing 𝔸 := moduleNormedRing 𝔸
local instance compactUniformNormedAlgebra : NormedAlgebra ℝ 𝔸 := moduleNormedAlgebra 𝔸

/-- Polynomially bounded exact sampling weights recover data from the neutral
face-ray polynomials of a compact-bifinite unitary matrix coefficient
uniformly on compact subsets of the zero Levi. -/
def FaceRayCompactUniformSamplingStatement : Prop :=
  ∀ (hmin : P₀.IsMinimal) {H₀ : P₀.splitPart} (hH₀ : H₀ ∈ P₀.closedPositiveChamber),
    let P := P₀.chamberPointParabolic hmin H₀
    let h := P₀.chamberPointStandardFace hmin hH₀
    ∀ (π : HilbertRepresentation.{v, w} G), π.IsUnitary → IsAdmissibleLC π.action R.maximalCompact →
    ∀ (x : π.Space) (y : harishChandraSpace R π.toFrechet),
      let f (g : G) := ⟪x, π.action g (hcSubtype R π y)⟫_ℂ
      IsKBifiniteFunction R f →
      ∀ (E₀ : CoefficientExpansion P₀ (R.maximalCompact × R.maximalCompact))
        (E : CoefficientExpansion P (R.maximalCompact × P.zeroLeviSubgroup × R.maximalCompact)),
        E₀.IsChamberExpansion f → E.IsRegrouping h E₀ → E.IsFaceExpansion f →
        (∀ U : P₀.splitPart, ∃ B : ℝ, 0 ≤ B ∧ ∀ ν ∈ E₀.exponents, |(ν U).im| ≤ B) →
        ∀ H ∈ P.openPositiveChamber, ∀ {B : Set P.ComplexDual} [Fintype B] (δ : ℝ), 0 < δ →
          (∀ ν ∈ E.exponents, ν ∉ B → (ν H).re ≤ -δ) →
          ∀ d : ℕ, (∀ a (ν : B), (E.rayPolynomial ν.val a H).natDegree ≤ d) →
            ∀ (extract : (B → ℂ[X]) → ℂ) (S : Finset ℝ) (w : ℝ → S → ℂ) (D : ℝ), 0 ≤ D →
              (∀ t, ∑ u, ‖w t u‖ ≤ D * (1 + |t|) ^ d) →
              (∀ q : B → ℂ[X], (∀ i, (q i).natDegree ≤ d) → ∀ t,
                (∑ u : S, w t u * (∑ a : B, (q a).eval ((t + u.val : ℝ) : ℂ) *
                  Complex.exp (a.val H * ((t + u.val : ℝ) : ℂ)))) = extract q) →
              ∀ (k₁ k₂ : R.maximalCompact) (K : Set P.zeroLeviSubgroup), IsCompact K →
                TendstoUniformlyOn
                  (fun t m => ∑ u : S, w t u * normalizedFaceValue f (k₁, m, k₂) H (t + u.val))
                  (fun m => extract (fun ν => E.rayPolynomial ν.val (k₁, m, k₂) H)) atTop K

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1500000 in
theorem faceRayCompactUniformSampling : FaceRayCompactUniformSamplingStatement.{u, v, w} P₀ := by
  intro hmin H₀ hH₀ P h π hu ha x y f hKfin E₀ E hch hreg hface him H hH B _ δ hδ hgap
    d hdeg extract S w D hD hw hrec
  classical
  let Q := P₀.zeroLeviMinimalPair P hmin h.splitPart_le
  let V := compactTranslateSpace R f
  let : FiniteDimensional ℂ V := hKfin
  obtain ⟨b, kk, hkk⟩ := exists_compactTranslateBasis f hKfin
  let shift (t : ℝ) (u : S) := (t + u.val) • H
  let weight (t : ℝ) (u : S) := w t u * Complex.exp (↑(P.rho H * (t + u.val)) : ℂ)
  let A (t : ℝ) := (splitSample P (shift t) (weight t)).comp V.subtype
  let Trans (a : R.maximalCompact × R.maximalCompact) : V :=
    ⟨biTranslate (a.1 : G) (a.2 : G) f, biTranslate_mem_compactTranslateSpace f a (mem_compactTranslateSpace f)⟩
  let q (a : R.maximalCompact × R.maximalCompact) (m : P.zeroLeviSubgroup) :=
    extract (fun ν => E.rayPolynomial ν.val (a.1, m, a.2) H)
  have hby (j) : b j = Trans (kk j) := by
    apply Subtype.ext
    funext g
    exact hkk j g
  have hA (t : ℝ) (a : R.maximalCompact × R.maximalCompact) (m : P.zeroLeviSubgroup) :
      A t (Trans a) m = ∑ u : S, w t u * normalizedFaceValue f (a.1, m, a.2) H (t + u.val) := by
    change (∑ u : S, weight t u * f
      ((a.1 : G) * ((P.splitPartExp (shift t u) : G) * (m : G)) * (a.2 : G))) = _
    simp only [weight, shift, normalizedFaceValue, mul_assoc]
  have hp (a : R.maximalCompact × R.maximalCompact) (m : P.zeroLeviSubgroup) :
      Tendsto (fun t => A t (Trans a) m) atTop (𝓝 (q a m)) := by
    obtain ⟨C, T, hC, hrem⟩ := faceRayPointwiseRemainder P E f hface H hH (B := B) δ hδ hgap
      (a.1, m, a.2)
    let J := ∑ u : S, |u.val|
    have hJ (u : S) : |u.val| ≤ J :=
      Finset.single_le_sum (f := fun u : S => |u.val|) (fun u _ => abs_nonneg _) (Finset.mem_univ _)
    have hbound : ∀ᶠ t : ℝ in atTop, ‖A t (Trans a) m - q a m‖ ≤
        D * C * Real.exp ((δ / 2) * J) * ((1 + |t|) ^ d * Real.exp (-(δ / 2) * t)) := by
      filter_upwards [eventually_ge_atTop (T + J)] with t ht
      dsimp only [q]
      rw [hA, ← hrec (fun ν => E.rayPolynomial ν.val (a.1, m, a.2) H) (hdeg _) t]
      have hsum : (∑ u : S, w t u * normalizedFaceValue f (a.1, m, a.2) H (t + u.val)) -
          (∑ u : S, w t u * (∑ ν : B, (E.rayPolynomial ν.val (a.1, m, a.2) H).eval
            ((t + u.val : ℝ) : ℂ) * Complex.exp (ν.val H * ((t + u.val : ℝ) : ℂ)))) =
          ∑ u : S, w t u * faceRayRemainder P E f (B := B) H (a.1, m, a.2) (t + u.val) := by
        simp only [faceRayRemainder, mul_sub, Finset.sum_sub_distrib]
      rw [hsum]
      calc
        _ ≤ ∑ u : S, ‖w t u‖ * ‖faceRayRemainder P E f (B := B) H (a.1, m, a.2) (t + u.val)‖ := by
          simpa only [norm_mul] using norm_sum_le _ (fun u : S =>
            w t u * faceRayRemainder P E f (B := B) H (a.1, m, a.2) (t + u.val))
        _ ≤ ∑ u : S, ‖w t u‖ * (C * Real.exp (-(δ / 2) * (t - J))) := by
          refine Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_left
            ((hrem _ (by linarith [(abs_le.mp (hJ u)).1])).trans ?_) (norm_nonneg _)
          exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
            (mul_le_mul_of_nonpos_left (by linarith [(abs_le.mp (hJ u)).1]) (by linarith))) hC
        _ ≤ D * (1 + |t|) ^ d * (C * Real.exp (-(δ / 2) * (t - J))) := by
          rw [← Finset.sum_mul]
          exact mul_le_mul_of_nonneg_right (hw t) (by positivity)
        _ = _ := by
          rw [show -(δ / 2) * (t - J) = (δ / 2) * J + -(δ / 2) * t by ring, Real.exp_add]
          ring
    have hdecay := (eventually_polynomial_mul_decay d (by positivity : 0 < δ / 2))
    have hExp : Tendsto (fun t : ℝ => D * C * Real.exp ((δ / 2) * J) * Real.exp (-(δ / 2 / 2) * t))
        atTop (𝓝 0) := by
      simpa only [mul_zero, Function.comp_apply, id_eq] using
        (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by linarith : -(δ / 2 / 2) < 0)))
          |>.const_mul (D * C * Real.exp ((δ / 2) * J))
    refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero' (Eventually.of_forall fun _ =>
      norm_nonneg _) ?_ hExp)
    filter_upwards [hbound, hdecay] with t hb he
    exact hb.trans (mul_le_mul_of_nonneg_left he (by positivity))
  obtain ⟨L, hL, _⟩ := P.zeroLeviCompactTranslateLimit f b shift weight (fun j => q (kk j))
    (fun j m => by rw [hby j]; exact hp (kk j) m)
  have hLq (a : R.maximalCompact × R.maximalCompact) (m : P.zeroLeviSubgroup) :
      L (Trans a) m = q a m := tendsto_nhds_unique (hL (Trans a) m) (hp a m)
  have heqA (t : ℝ) (k₁ k₂ : P.zeroLevi.maximalCompact) (v : V) :
      A t (compactTranslateRepresentation f (P.zeroLeviCompactMap k₁, P.zeroLeviCompactMap k₂) v) =
        biTranslate (k₁ : P.zeroLeviSubgroup)⁻¹ (k₂ : P.zeroLeviSubgroup) (A t v) := by
    funext m
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1
    let e := P.splitPartExp (shift t j)
    let a : P.leviSubgroup :=
      ⟨((k₁ : P.zeroLeviSubgroup) : G), (k₁ : P.zeroLeviSubgroup).property.1⟩
    have hc : Commute (a : G)⁻¹ (e : G) :=
      ((P.commute_splitPartExp a (shift t j)).map P.leviSubgroup.subtype).inv_left
    change (v : G → ℂ) ((a : G)⁻¹ * ((e : G) * m) * (k₂ : P.zeroLeviSubgroup)) =
      (v : G → ℂ) ((e : G) * ((a : G)⁻¹ * m * (k₂ : P.zeroLeviSubgroup)))
    rw [← mul_assoc (a : G)⁻¹, hc.eq]
    simp only [mul_assoc]
  have heqL (k₁ k₂ : P.zeroLevi.maximalCompact) (v : V) :
      L (compactTranslateRepresentation f (P.zeroLeviCompactMap k₁, P.zeroLeviCompactMap k₂) v) =
        biTranslate (k₁ : P.zeroLeviSubgroup)⁻¹ (k₂ : P.zeroLeviSubgroup) (L v) := by
    funext m
    apply tendsto_nhds_unique (hL _ m)
    refine (hL v ((k₁ : P.zeroLeviSubgroup)⁻¹ * m * (k₂ : P.zeroLeviSubgroup))).congr fun t => ?_
    exact congrFun (heqA t k₁ k₂ v).symm m
  have hc : Continuous f := (innerSL ℂ x).continuous.comp
    (π.continuous_action.comp (continuous_id.prodMk continuous_const))
  have hsplit (v : V) (K : Set Q.closedPositiveChamber) (hK : IsCompact K) :
      TendstoUniformlyOn (fun t T => A t v (Q.splitPartExp T.val : P.zeroLeviSubgroup))
        (fun T => L v (Q.splitPartExp T.val : P.zeroLeviSubgroup)) atTop K := by
    have hb (j) : TendstoUniformlyOn (fun (t : ℝ) (T : Q.closedPositiveChamber) =>
        A t (b j) (Q.splitPartExp T.val : P.zeroLeviSubgroup))
        (fun T => L (b j) (Q.splitPartExp T.val : P.zeroLeviSubgroup)) atTop K := by
      simp only [hby, hA, hLq]
      exact faceRayClosedSplitSampling P₀ hmin hH₀ π hu ha x y E₀ E hch hreg hface him H hH
        (B := B) δ hδ hgap d hdeg extract S w D hD hw hrec (kk j).1 (kk j).2 K hK
    have hsum (J : Finset _) : TendstoUniformlyOn
        (fun t T => ∑ j ∈ J, b.repr v j * A t (b j) (Q.splitPartExp T.val : P.zeroLeviSubgroup))
        (fun T => ∑ j ∈ J, b.repr v j * L (b j) (Q.splitPartExp T.val : P.zeroLeviSubgroup)) atTop K := by
      induction J using Finset.induction_on with
      | empty => simpa only [Finset.sum_empty] using
          (tendsto_const_nhds (x := (0 : ℂ))).tendstoUniformlyOn_const K
      | insert j J hj ih =>
        simp only [Finset.sum_insert hj]
        have huc : UniformContinuous (fun z : ℂ => b.repr v j * z) :=
          (ContinuousLinearMap.mul ℂ ℂ (b.repr v j)).uniformContinuous
        exact (huc.comp_tendstoUniformlyOn (hb j)).add ih
    have hsum' (A : V →ₗ[ℂ] (P.zeroLeviSubgroup → ℂ)) (T : Q.closedPositiveChamber) :
        (∑ j, b.repr v j * A (b j) (Q.splitPartExp T.val : P.zeroLeviSubgroup)) =
          A v (Q.splitPartExp T.val : P.zeroLeviSubgroup) := by
      simpa only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using
        congrArg (fun q : V => A q (Q.splitPartExp T.val : P.zeroLeviSubgroup)) (b.sum_repr v)
    have he (A : V →ₗ[ℂ] (P.zeroLeviSubgroup → ℂ)) :
        (fun T : Q.closedPositiveChamber =>
          ∑ j, b.repr v j * A (b j) (Q.splitPartExp T.val : P.zeroLeviSubgroup)) =
          fun T => A v (Q.splitPartExp T.val : P.zeroLeviSubgroup) := funext (hsum' A)
    convert hsum Finset.univ using 1
    · exact funext fun t => (he (A t)).symm
    · exact (he L).symm
  intro k₁ k₂ K hK
  have hG := P.zeroLeviClosedCartanUniformConvergence Q
    (P₀.zeroLeviMinimalPair_isMinimal P hmin h.splitPart_le) f hKfin hc A L heqL heqA
    hsplit (Trans (k₁, k₂)) K hK
  change TendstoUniformlyOn (fun t m => A t (Trans (k₁, k₂)) m)
    (fun m => L (Trans (k₁, k₂)) m) atTop K at hG
  simpa only [hA, hLq, q] using hG

end Langlands.RealReductive.CoefficientExpansion
