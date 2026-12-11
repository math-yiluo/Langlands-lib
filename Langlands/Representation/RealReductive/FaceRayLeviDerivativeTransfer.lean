import Langlands.Representation.RealReductive.FaceExpansionRayLimit
import Langlands.Representation.RealReductive.LeviGroup
import Langlands.Representation.RealReductive.OrbitDirectionalSmooth
import Mathlib.Analysis.Calculus.UniformLimitsDeriv

/-! # Transfer of the neutral degree under Levi differentiation -/

open Filter Polynomial
open scoped Topology

set_option autoImplicit false

namespace Langlands.RealReductive.CoefficientExpansion

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} {P : ParabolicPair R}

private abbrev FaceParameters (P : ParabolicPair R) :=
  R.maximalCompact × P.zeroLeviSubgroup × R.maximalCompact

/-- Compact-uniform limits of samples related by a Levi derivative
transfer the neutral degree bound and give the derivative of the highest
coefficients. The derivative introduces no new frequency at that degree. -/
def FaceRayLeviDerivativeTransferStatement : Prop :=
  ∀ (E : Bool → CoefficientExpansion P (FaceParameters P)) (H : P.splitPart)
    (B : Set P.ComplexDual), (∀ ν ∈ B, (ν H).re = 0) →
    (∀ i, (E i).neutralExponents H ⊆ B) →
    let q (i : Bool) (ν : P.ComplexDual) (m : P.zeroLeviSubgroup) :=
      (E i).rayPolynomial ν (1, m, 1) H
    let Bound (i : Bool) (D : ℕ) :=
      ∀ m : P.zeroLeviSubgroup, ∀ ν ∈ (E i).neutralExponents H, (q i ν m).natDegree ≤ D
    ∀ (A : Bool → B → ℕ → ℝ → P.zeroLeviSubgroup → ℂ) (X : P.zeroLevi.lieAlgebra),
      (∀ μ D t m, HasDerivAt (fun s : ℝ => A false μ D t (m * P.zeroLevi.exp (s • X)))
        (A true μ D t m) 0) →
      (∀ i μ D, Bound i D → ∀ K : Set P.zeroLeviSubgroup, IsCompact K →
        TendstoUniformlyOn (A i μ D) (fun m => (q i μ.val m).coeff D) atTop K) →
      ∀ d : ℕ, Bound false d →
        Bound true d ∧
        (∀ μ : B, ∀ m : P.zeroLeviSubgroup,
          HasDerivAt (fun s : ℝ => (q false μ.val (m * P.zeroLevi.exp (s • X))).coeff d)
            ((q true μ.val m).coeff d) 0) ∧
        ∀ μ : B, (∀ m, (q false μ.val m).coeff d = 0) → ∀ m, (q true μ.val m).coeff d = 0

set_option maxHeartbeats 600000 in
theorem faceRayLeviDerivativeTransfer : FaceRayLeviDerivativeTransferStatement (P := P) := by
  let _ := moduleNormedRing 𝔸
  let _ := moduleNormedAlgebra 𝔸
  let _ := moduleNormedRing_completeSpace 𝔸
  intro E H B hre hsub q Bound A X hDiff hLim d hd
  have compare (D : ℕ) (hD : d ≤ D) (hbound : Bound true D) (μ : B) (m : P.zeroLeviSubgroup) :
      HasDerivAt (fun s : ℝ => (q false μ.val (m * P.zeroLevi.exp (s • X))).coeff D)
        ((q true μ.val m).coeff D) 0 := by
    let c (s : ℝ) := m * P.zeroLevi.exp (s • X)
    let I := Set.Ioo (-1 : ℝ) 1
    let J := Set.Icc (-1 : ℝ) 1
    have hc : Continuous c := (P.zeroLevi.continuous_mul_exp_smul X).comp
      (continuous_const.prodMk continuous_id)
    have hcomp (i : Bool) (hi : Bound i D) :
        TendstoUniformlyOn (fun t s => A i μ D t (c s)) (fun s => (q i μ.val (c s)).coeff D)
          atTop I :=
      ((hLim i μ D hi (c '' J) (isCompact_Icc.image hc)).comp c).mono
        (fun s hs => ⟨s, Set.Ioo_subset_Icc_self hs, rfl⟩)
    have hFalse : Bound false D := fun m ν hν => (hd m ν hν).trans hD
    have hs := hasDerivAt_of_tendstoUniformlyOn isOpen_Ioo (hcomp true hbound)
      (Eventually.of_forall fun t s _ => P.zeroLevi.hasDerivAt_mul_exp_smul (hDiff μ D t) m s)
      (fun s hs => (hcomp false hFalse).tendsto_at hs) (x := 0) (by simp)
    simpa only [c, zero_smul, P.zeroLevi.exp_zero, mul_one] using hs
  have lower (D : ℕ) (hD : d ≤ D) : Bound true D → Bound true d := by
    induction D, hD using Nat.le_induction with
    | base => exact id
    | succ D hD ih =>
      intro hbound
      apply ih
      intro m ν hν
      let μ : B := ⟨ν, hsub true hν⟩
      have hzero (z : P.zeroLeviSubgroup) : (q false ν z).coeff (D + 1) = 0 := by
        by_cases hmem : ν ∈ (E false).exponents
        · exact coeff_eq_zero_of_natDegree_lt
            ((hd z ν ⟨hmem, hre ν μ.property⟩).trans_lt (Nat.lt_succ_of_le hD))
        · change ((E false).rayPolynomial ν (1, z, 1) H).coeff (D + 1) = 0
          rw [(E false).rayPolynomial_eq_zero_of_notMem_exponents hmem, coeff_zero]
      have htop : (q true ν m).coeff (D + 1) = 0 :=
        (compare (D + 1) (hD.trans (Nat.le_succ D)) hbound μ m).unique
          ((hasDerivAt_const (0 : ℝ) (0 : ℂ)).congr_of_eventuallyEq
            (Eventually.of_forall fun s => hzero (m * P.zeroLevi.exp (s • X))))
      refine natDegree_le_iff_coeff_eq_zero.mpr fun k hk => ?_
      rcases eq_or_lt_of_le (Nat.succ_le_iff.mpr hk) with heq | hlt
      · exact heq ▸ htop
      · exact coeff_eq_zero_of_natDegree_lt ((hbound m ν hν).trans_lt hlt)
  have hbounded : Bound true d := lower (max d (E true).degreeBound) (le_max_left _ _)
    (fun m ν _ => ((E true).natDegree_rayPolynomial_le ν (1, m, 1) H).trans (le_max_right _ _))
  have hderiv := compare d le_rfl hbounded
  refine ⟨hbounded, hderiv, fun μ hzero m => ?_⟩
  exact (hderiv μ m).unique ((hasDerivAt_const (0 : ℝ) (0 : ℂ)).congr_of_eventuallyEq
    (Eventually.of_forall fun s => hzero (m * P.zeroLevi.exp (s • X))))

end Langlands.RealReductive.CoefficientExpansion
