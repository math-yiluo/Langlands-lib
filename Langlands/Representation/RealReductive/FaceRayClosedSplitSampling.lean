import Langlands.Analysis.ShiftedExponentialPolynomialRecovery
import Langlands.Representation.RealReductive.ChamberPointCompactAffineRay
import Langlands.Representation.RealReductive.GlobalizationUniqueness
import Langlands.Representation.RealReductive.RegroupedFaceUniformRemainder
import Langlands.Representation.RealReductive.UnitaryCompactFiniteHolomorphicOrbit
import Batteries.Tactic.OpenPrivate

/-! # Exact face-ray samples on the closed complementary split chamber -/

noncomputable section

set_option autoImplicit false

open Filter Metric Module Polynomial Set Langlands.Analysis
open scoped InnerProductSpace Topology

namespace Langlands.RealReductive.CoefficientExpansion

open private splitPartExp_zeroLeviSplitInclusion from Langlands.Representation.RealReductive.FaceRayZeroLeviExpansion

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} (P₀ : ParabolicPair R)

local instance closedSplitNormedRing : NormedRing 𝔸 := moduleNormedRing 𝔸
local instance closedSplitNormedAlgebra : NormedAlgebra ℝ 𝔸 := moduleNormedAlgebra 𝔸

/-- Polynomially bounded exact sampling weights recover data from the neutral
face-ray polynomials of a unitary matrix coefficient uniformly on
compact subsets of the closed complementary split chamber. -/
def FaceRayClosedSplitSamplingStatement : Prop :=
  ∀ (hmin : P₀.IsMinimal) {H₀ : P₀.splitPart} (hH₀ : H₀ ∈ P₀.closedPositiveChamber),
    let P := P₀.chamberPointParabolic hmin H₀
    let h := P₀.chamberPointStandardFace hmin hH₀
    let Q := P₀.zeroLeviMinimalPair P hmin h.splitPart_le
    ∀ (π : HilbertRepresentation.{v, w} G), π.IsUnitary → IsAdmissibleLC π.action R.maximalCompact →
    ∀ (x : π.Space) (y : harishChandraSpace R π.toFrechet),
      let f (g : G) := ⟪x, π.action g (hcSubtype R π y)⟫_ℂ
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
              ∀ (k₁ k₂ : R.maximalCompact) (K : Set Q.closedPositiveChamber), IsCompact K →
                TendstoUniformlyOn
                  (fun t T => ∑ u : S, w t u * normalizedFaceValue f
                    (k₁, (Q.splitPartExp T.val : P.zeroLeviSubgroup), k₂) H (t + u.val))
                  (fun T => extract (fun ν => E.rayPolynomial ν.val
                    (k₁, (Q.splitPartExp T.val : P.zeroLeviSubgroup), k₂) H)) atTop K

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1500000 in
theorem faceRayClosedSplitSampling : FaceRayClosedSplitSamplingStatement.{u, v, w} P₀ := by
  intro hmin H₀ hH₀ P h Q π hu ha x y f E₀ E hch hreg hface him H hH B _ δ hδ hgap
    d hdeg extract S w D hD hw hrec k₁ k₂ K hK
  let L := zeroLeviSplitInclusion hmin h
  let X := Q.regularElement
  have hX : X ∈ Q.openPositiveChamber := fun _ hα => hα.2
  let XG : R.lieAlgebra := ⟨L X, P₀.splitPart_le (L X).property⟩
  let yk := harishChandraKAction R π.toFrechet k₂ y
  obtain ⟨r, C, V, hr, hC, hV, hVBound, hVeq⟩ := R.unitaryCompactFiniteHolomorphicOrbit π hu ha XG yk
  have hr₀ : |(0 : ℝ)| < r := by simpa only [abs_zero] using hr
  let m₀ (U : Q.splitPart) : P.zeroLeviSubgroup := Q.splitPartExp U
  let m (T : K) (s : ℝ) := m₀ (T.val.val + s • X)
  let g (t : ℝ) (T : K) : G := (k₁ : G) * (P.splitPartExp (t • H) : G) * (m₀ T.val.val : G)
  let coe (t : ℝ) : ℂ := Complex.exp (↑(P.rho H * t) : ℂ)
  let F (t : ℝ) (T : K) (s : ℂ) := coe t * ⟪x, π.action (g t T) (V s)⟫_ℂ
  have hF (t : ℝ) (T : K) : DifferentiableOn ℂ (F t T) (ball 0 r) := by
    let ℓ := (innerSL ℂ x).comp (π.action (g t T))
    exact (ℓ.differentiable.comp_differentiableOn hV).const_mul _
  have hbound (t : ℝ) (T : K) (s : ℂ) (hs : s ∈ ball 0 r) :
      ‖F t T s‖ ≤ (‖x‖ * C) * Real.exp (|P.rho H| * |t|) := by
    rw [show ‖F t T s‖ = Real.exp (P.rho H * t) * ‖⟪x, π.action (g t T) (V s)⟫_ℂ‖ by
      simp [F, coe, Complex.norm_exp]]
    have hExp : Real.exp (P.rho H * t) ≤ Real.exp (|P.rho H| * |t|) := by
      apply Real.exp_le_exp.mpr
      simpa only [abs_mul] using le_abs_self (P.rho H * t)
    rw [mul_comm (‖x‖ * C)]
    refine mul_le_mul hExp ((norm_inner_le_norm x _).trans ?_) (norm_nonneg _) (Real.exp_pos _).le
    rw [HilbertRepresentation.norm_action_of_isUnitary hu]
    exact mul_le_mul_of_nonneg_left (hVBound s hs) (norm_nonneg _)
  have hExpLevi (s : ℝ) : (m₀ (s • X) : G) = R.exp (s • XG) := by
    rw [← splitPartExp_zeroLeviSplitInclusion hmin h (s • X), P₀.coe_splitPartExp]
    congr 1
  have hFeq (t : ℝ) (T : K) (s : ℝ) (hs : |s| < r) :
      F t T (s : ℂ) = normalizedFaceValue f (k₁, m T s, k₂) H t := by
    have hmul : (m T s : G) = (m₀ T.val.val : G) * R.exp (s • XG) := by
      change ((Q.splitPartExp (T.val.val + s • X) : P.zeroLeviSubgroup) : G) = _
      rw [Q.splitPartExp_add, Subgroup.coe_mul, Subgroup.coe_mul, ← hExpLevi]
    simp only [F, hVeq s hs, normalizedFaceValue, f, hmul, coe, g, ← mul_assoc, map_mul]
    rfl
  let p (T : K) (s : ℝ) (ν : B) := E.rayPolynomial ν.val (k₁, m T s, k₂) H
  let Rem (t : ℝ) (T : K) (s : ℝ) :=
    F t T (s : ℂ) - ∑ ν : B, (p T s ν).eval (t : ℂ) * Complex.exp (ν.val H * (t : ℂ))
  have hRem (t : ℝ) (T : K) (s : ℝ) (hs : |s| < r) :
      Rem t T s = faceRayRemainder P E f (B := B) H (k₁, m T s, k₂) t := by
    simp only [Rem, hFeq t T s hs, faceRayRemainder, p]
  have hRemPoint (T : K) : ∃ (B' t₀ : ℝ), 0 ≤ B' ∧ ∀ t ≥ t₀,
      ‖Rem t T 0‖ ≤ B' * Real.exp (-(δ / 2) * t) := by
    simpa only [hRem _ _ 0 hr₀] using
      faceRayPointwiseRemainder P E f hface H hH (B := B) δ hδ hgap (k₁, m T 0, k₂)
  have hRemUniform (l u : ℝ) (hl : 0 < l) (_ : l ≤ u) (hu' : u < r) :
      ∃ (B' t₀ : ℝ), 0 ≤ B' ∧ ∀ t ≥ t₀, ∀ T s, s ∈ Icc l u →
        ‖Rem t T s‖ ≤ B' * Real.exp (-(δ / 2) * t) := by
    let K' : Set (Q.closedPositiveChamber × ℝ) := K ×ˢ Icc l u
    let split (a : Q.closedPositiveChamber × ℝ) : Q.splitPart := a.1.val + a.2 • X
    let base (a : K') := L (split a.val)
    have hbase : IsCompact (Set.range base) := by
      have hcont : Continuous fun a => L (split a) :=
        L.continuous_of_finiteDimensional.comp
          ((continuous_subtype_val.comp continuous_fst).add (continuous_snd.smul continuous_const))
      have hset : Set.range base = (fun a => L (split a)) '' K' := by
        ext q
        exact ⟨fun ⟨a, ha⟩ => ⟨a.val, a.property, ha⟩, fun ⟨a, ha, he⟩ => ⟨⟨a, ha⟩, he⟩⟩
      rw [hset]
      exact (hK.prod isCompact_Icc).image hcont
    have hopen := (P₀.chamberPointCompactAffineRay hmin hH₀ H hH X hX K hK l u hl).mono
      fun _ ht (a : K') => ht a.val.1 a.property.1 a.val.2 a.property.2
    obtain ⟨B', t₀, hB', hB⟩ := regroupedFaceUniformRemainder h E₀ E f hch hreg him H
      (P₀.chamberPointRho hmin H₀ hH₀ H) (B := B) δ hδ hgap k₁ k₂ base hbase
      (fun a : K' => m₀ (split a.val)) (fun a => LinearMap.mem_ker.mp (split a.val).property.2)
      (fun a => (splitPartExp_zeroLeviSplitInclusion hmin h (split a.val)).symm) hopen
    refine ⟨B', t₀, hB', fun t ht T s hs => ?_⟩
    have hs' : |s| < r := by
      rw [abs_of_nonneg (hl.le.trans hs.1)]
      exact hs.2.trans_lt hu'
    rw [hRem t T s hs']
    exact hB t ht ⟨(T.val, s), ⟨T.property, hs⟩⟩
  obtain ⟨B', hB', hlim⟩ := holomorphicRayCoefficientRecovery (fun ν : B => ν.val H) d F p
    r (‖x‖ * C) |P.rho H| (δ / 2) hr (by positivity) (abs_nonneg _) (by positivity) (fun _ _ => hdeg _)
    hF hbound hRemUniform hRemPoint extract S w D hD hw hrec
  have hdecay : Tendsto (fun t : ℝ => B' * Real.exp (-(δ / 2 / 4) * t)) atTop (𝓝 0) := by
    simpa only [mul_zero, Function.comp_apply, id_eq] using
      ((Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg
        (by linarith : -(δ / 2 / 4) < 0))).const_mul B')
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ), hdecay.eventually (gt_mem_nhds hε)] with t ht htε T hT
  have h := hlim t ht ⟨T, hT⟩
  have hF₀ (u : S) := hFeq (t + u.val) ⟨T, hT⟩ 0 hr₀
  simp only [Complex.ofReal_zero, m, m₀, zero_smul, add_zero] at hF₀
  simp only [hF₀, p, m, m₀, zero_smul, add_zero] at h
  rw [dist_eq_norm, norm_sub_rev]
  exact h.trans_lt htε

end Langlands.RealReductive.CoefficientExpansion
