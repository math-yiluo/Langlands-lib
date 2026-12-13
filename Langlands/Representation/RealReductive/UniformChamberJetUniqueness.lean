import Langlands.Representation.RealReductive.ChamberLogarithmicSystem
import Langlands.Representation.RealReductive.UniformChamberSplitOrder
import Mathlib.Analysis.ODE.Gronwall

/-! # Determination by bounded split jets in a fixed central system -/

noncomputable section

set_option autoImplicit false

open Set MvPolynomial
open scoped ContDiff Manifold

universe u v w

namespace Langlands.RealReductive.ParabolicPair

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} (P : ParabolicPair R)

local instance uniformJetNormedRing : NormedRing 𝔸 := moduleNormedRing 𝔸
local instance uniformJetNormedAlgebra : NormedAlgebra ℝ 𝔸 := moduleNormedAlgebra 𝔸
local instance uniformJetExpCharts : ChartedSpace R.lieAlgebra G := R.expChartedSpace

local notation "Ω" => Subtype (fun H : P.splitPart => H ∈ P.openPositiveChamber)

variable {I : Type w} [Fintype I] (b : Module.Basis I ℝ P.splitPart)

private theorem convex_openChamber : Convex ℝ P.openPositiveChamber := by
  intro X hX Y hY a b ha hb hab α hα
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  have hposX := hX α hα
  have hposY := hY α hα
  rcases ha.eq_or_lt with rfl | ha
  · simp only [zero_add] at hab
    simpa [hab] using hposY
  · exact add_pos_of_pos_of_nonneg (mul_pos ha hposX) (mul_nonneg hb hposY.le)

private theorem continuous_chamberCoefficient (q : P.chamberRadialCoefficients.toSubmodule) :
    Continuous (q : Ω → ℂ) := by
  obtain ⟨Q, hQ, hq⟩ := q.property
  rw [hq]
  have hs : Continuous (P.simpleRootExponential : P.splitPart → _) := by
    refine continuous_pi fun i => ?_
    have hi := (i : Module.Dual ℝ P.splitPart).continuous_of_finiteDimensional
    exact Complex.continuous_ofReal.comp hi.neg.rexp
  exact hQ.continuousOn.comp_continuous (hs.comp continuous_subtype_val)
    (fun H => P.norm_simpleRootExponential_lt_one H.property)

set_option maxHeartbeats 500000 in
private theorem zero_of_finite_system {J : Type*} [Fintype J]
    (F : ℝ → J → ℂ) (A : J → J → Icc (0 : ℝ) 1 → ℂ)
    (hA : ∀ i j, Continuous (A i j))
    (hF : ∀ t : Icc (0 : ℝ) 1,
      HasDerivAt F (fun i => ∑ j, A i j t * F t j) t)
    (hzero : F 0 = 0) : F 1 = 0 := by
  let T := Icc (0 : ℝ) 1
  let : CompactSpace T := isCompact_iff_compactSpace.mp isCompact_Icc
  choose C hC using fun i j =>
    isCompact_univ.exists_bound_of_continuousOn (hA i j).continuousOn
  let B i := ∑ j, max 0 (C i j)
  let M := ∑ i, B i
  have hM : 0 ≤ M := Finset.sum_nonneg fun i _ =>
    Finset.sum_nonneg fun j _ => le_max_left _ _
  have hBN (i : J) : B i ≤ M := Finset.single_le_sum (f := B)
    (fun a _ => Finset.sum_nonneg fun j _ => le_max_left _ _) (Finset.mem_univ _)
  have hnorm (t : T) : ‖fun i => ∑ j, A i j t * F t j‖ ≤ M * ‖F t‖ := by
    apply (pi_norm_le_iff_of_nonneg (mul_nonneg hM (norm_nonneg _))).mpr
    intro i
    calc
      ‖∑ j, A i j t * F t j‖ ≤ ∑ j, max 0 (C i j) * ‖F t‖ := by
        apply (norm_sum_le _ _).trans
        refine Finset.sum_le_sum fun j _ => ?_
        rw [norm_mul]
        exact mul_le_mul ((hC i j t (mem_univ t)).trans (le_max_right _ _))
          (norm_le_pi_norm (F t) j) (norm_nonneg _) (le_max_left _ _)
      _ = B i * ‖F t‖ := (Finset.sum_mul ..).symm
      _ ≤ M * ‖F t‖ := mul_le_mul_of_nonneg_right (hBN i) (norm_nonneg _)
  let F' (t : ℝ) : J → ℂ :=
    if ht : t ∈ T then fun i => ∑ j, A i j ⟨t, ht⟩ * F t j else 0
  have h := norm_le_gronwallBound_of_norm_deriv_right_le (f := F) (f' := F')
    (K := M) (ε := 0)
    (fun t ht => (hF ⟨t, ht⟩).continuousAt.continuousWithinAt)
    (fun t ht => by
      have hmem : t ∈ T := Ico_subset_Icc_self ht
      simpa only [F', dite_eq_left hmem] using (hF ⟨t, hmem⟩).hasDerivWithinAt)
    (le_refl ‖F 0‖) (fun t ht => by
      have hmem : t ∈ T := Ico_subset_Icc_self ht
      simpa only [add_zero, F', dite_eq_left hmem] using hnorm ⟨t, hmem⟩)
    1 (right_mem_Icc.mpr zero_le_one)
  simpa [hzero, gronwallBound_ε0] using h

/-- For a fixed cofinite central ideal, finitely many split jet orders at a
single point determine the chamber restrictions of all compact translates. -/
def UniformChamberJetUniquenessStatement : Prop :=
  have := ‹Fintype I›;
  P.IsMinimal → ∀ A : Ideal R.envelopingCenter,
    Module.Finite ℂ (R.envelopingCenter ⧸ A) →
    ∃ N : ℕ, ∀ {f : G → ℂ}
      (hf : ContMDiff 𝓘(ℝ, R.lieAlgebra) 𝓘(ℝ, ℂ) ∞ f)
      [FiniteDimensional ℂ (compactTranslateSpace R f)],
      A ≤ compactTranslateSmoothAnnihilator hf →
      ∀ H₀ : Ω, (∀ (a : BoundedSplitMonomial I N) (q : compactTranslateSpace R f),
        P.chamberSplitJet hf b a q H₀ = 0) →
      ∀ (H : Ω) (q : compactTranslateSpace R f), (q : G → ℂ) (P.splitPartExp H : G) = 0

set_option maxHeartbeats 1000000 in
theorem uniformChamberJetUniqueness : UniformChamberJetUniquenessStatement P b := by
  classical
  intro hP A hA
  obtain ⟨N, hN⟩ := P.uniformChamberSplitOrder b hP A hA
  refine ⟨N, ?_⟩
  intro f hf _ hann H₀ h₀ H q
  let W := compactTranslateSpace R f
  let c := Module.finBasis ℂ W
  let J := BoundedSplitMonomial I N × Fin (Module.finrank ℂ W)
  let jet (a : I →₀ ℕ) (j : Fin (Module.finrank ℂ W)) :=
    P.chamberSplitJet hf b a (c j)
  have hs (i : I) (m : J) : ∃ K : J → P.chamberRadialCoefficients.toSubmodule,
      ∀ X : Ω, jet (Finsupp.single i 1 + m.1.1) m.2 X =
        ∑ n, (K n : Ω → ℂ) X * jet n.1.1 n.2 X := by
    let a := Finsupp.single i 1 + m.1.1
    by_cases ha : a.degree ≤ N
    · let n : J := (⟨a, ha⟩, m.2)
      let K : J → P.chamberRadialCoefficients.toSubmodule :=
        Pi.single n ⟨1, P.chamberRadialCoefficients.one_mem⟩
      refine ⟨K, fun X => ?_⟩
      rw [Finset.sum_eq_single n]
      · simp [K, n, a]
      · intro j _ hj
        simp [K, Pi.single_eq_of_ne hj]
      · simp
    · have hlast : a.degree = N + 1 := by
        have hle := m.1.2
        change ¬Finsupp.degree (Finsupp.single i 1 + m.1.1) ≤ N at ha
        rw [map_add, Finsupp.degree_single] at ha
        change Finsupp.degree (Finsupp.single i 1 + m.1.1) = N + 1
        rw [map_add, Finsupp.degree_single]
        omega
      exact P.exists_eq_sum_chamberSplitJets hf b c
        (hN hf hann le_rfl (isHomogeneous_monomial (1 : ℂ) hlast)) (c m.2)
  choose K hK using hs
  let X := H.1 - H₀.1
  let γ (t : ℝ) := H₀.1 + t • X
  have hγ (t : Icc (0 : ℝ) 1) : γ t ∈ P.openPositiveChamber := by
    apply (P.convex_openChamber).segment_subset H₀.property H.property
    rw [segment_eq_image']
    exact ⟨t, t.property, rfl⟩
  let γ' (t : Icc (0 : ℝ) 1) : Ω := ⟨γ t, hγ t⟩
  let F (t : ℝ) (m : J) := jet m.1.1 m.2 (γ t)
  let C (m n : J) (t : Icc (0 : ℝ) 1) : ℂ :=
    ∑ i, (b.repr X i : ℂ) * (K i m n : Ω → ℂ) (γ' t)
  have hC (m n : J) : Continuous (C m n) := by
    have hcontγ : Continuous γ := continuous_const.add (continuous_id.smul continuous_const)
    have hγ' : Continuous γ' := (hcontγ.comp continuous_subtype_val).subtype_mk hγ
    exact continuous_finsetSum _ fun i _ =>
      continuous_const.mul ((P.continuous_chamberCoefficient (K i m n)).comp hγ')
  have hF (t : Icc (0 : ℝ) 1) : HasDerivAt F (fun m => ∑ n, C m n t * F t n) t := by
    apply hasDerivAt_pi.mpr
    intro m
    let j := jet m.1.1 m.2
    have hj : Differentiable ℝ j :=
      (P.contDiff_chamberSplitJet hf b m.1.1 (c m.2)).differentiable (by simp)
    have hline (Y Z : P.splitPart) (s : ℝ) :
        HasDerivAt (fun r : ℝ => Y + r • Z) Z s := by
      let L : ℝ →ₗ[ℝ] P.splitPart := (LinearMap.id (R := ℝ)).smulRight Z
      have h := L.toContinuousLinearMap.hasDerivAt (x := s)
      change HasDerivAt (fun r : ℝ => r • Z) ((1 : ℝ) • Z) s at h
      simpa only [one_smul] using h.const_add Y
    have hγder : HasDerivAt γ X t := by
      exact hline H₀.1 X t
    have hcomp := (hj (γ t)).hasFDerivAt.comp_hasDerivAt (t : ℝ) hγder
    have hcoord (i : I) :
        fderiv ℝ j (γ t) (b i) = jet (Finsupp.single i 1 + m.1.1) m.2 (γ t) := by
      have hcurve := hline (γ t) (b i) 0
      have hdiff : HasFDerivAt j (fderiv ℝ j (γ t)) (γ t + (0 : ℝ) • b i) := by
        simpa using (hj (γ t)).hasFDerivAt
      exact (hdiff.comp_hasDerivAt 0 hcurve).unique
        (P.hasDerivAt_chamberSplitJet hf b i m.1.1 (c m.2) (γ t))
    have hder : (∑ n, C m n t * F t n) = fderiv ℝ j (γ t) X := by
      calc
        (∑ n, C m n t * F t n) =
            ∑ n : J, ∑ i : I, (b.repr X i : ℂ) * ((K i m n : Ω → ℂ) (γ' t) * F t n) := by
          simp only [C, Finset.sum_mul, mul_assoc]
        _ = ∑ i : I, ∑ n : J, (b.repr X i : ℂ) * ((K i m n : Ω → ℂ) (γ' t) * F t n) :=
          Finset.sum_comm
        _ = ∑ i, b.repr X i • fderiv ℝ j (γ t) (b i) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [hcoord i]
          change _ = b.repr X i • jet (Finsupp.single i 1 + m.1.1) m.2 (γ' t)
          rw [hK i m (γ' t)]
          simp only [Complex.real_smul, Finset.mul_sum, F, γ']
        _ = fderiv ℝ j (γ t) X := by
          conv_rhs => rw [← b.sum_repr X, map_sum]
          simp only [map_smul]
    rw [hder]
    exact hcomp
  have hF0 : F 0 = 0 := by
    funext m
    simpa only [F, γ, zero_smul, add_zero, Pi.zero_apply] using h₀ m.1 (c m.2)
  have hF1 := zero_of_finite_system F C hC hF hF0
  let a : BoundedSplitMonomial I N := ⟨0, by simp⟩
  have hval (j : Fin (Module.finrank ℂ W)) : (c j : G → ℂ) (P.splitPartExp H : G) = 0 := by
    have hv := congrFun hF1 (a, j)
    have hγ1 : γ 1 = H := by simp [γ, X, add_sub_cancel]
    simpa [F, hγ1, jet, a] using hv
  let ev : W →ₗ[ℂ] ℂ := (LinearMap.proj (P.splitPartExp H : G)).comp W.subtype
  change ev q = 0
  rw [← c.sum_repr q, map_sum]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [map_smul]
  change _ • (c j : G → ℂ) (P.splitPartExp H : G) = 0
  rw [hval, smul_zero]

end Langlands.RealReductive.ParabolicPair
