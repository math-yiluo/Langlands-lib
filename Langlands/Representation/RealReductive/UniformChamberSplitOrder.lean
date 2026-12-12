import Langlands.Representation.RealReductive.ChamberSplitOrderReduction

/-! # Uniform reduction of split orders at a common central ideal -/

noncomputable section

set_option autoImplicit false

universe u v w

open MvPolynomial
open scoped ContDiff Manifold TensorProduct
open Langlands.Algebra.UniversalEnveloping Langlands.Algebra.LieEnvelopingSymbol

attribute [local instance] MvPolynomial.gradedAlgebra

private theorem exists_homogeneous_mem_of_finite_quotient {I : Type*}
    (J : Ideal (MvPolynomial I ℂ)) (hJ : J.IsHomogeneous (homogeneousSubmodule I ℂ))
    (hfin : Module.Finite ℂ (MvPolynomial I ℂ ⧸ J)) :
    ∃ B : ℕ, ∀ {d : ℕ} {p : MvPolynomial I ℂ}, B ≤ d → p.IsHomogeneous d → p ∈ J := by
  have : Module.Finite ℂ (MvPolynomial I ℂ ⧸ J) := hfin
  obtain ⟨n, g, hg⟩ := Module.Finite.exists_fin (R := ℂ) (M := MvPolynomial I ℂ ⧸ J)
  let π := Ideal.Quotient.mkₐ ℂ J
  choose G hG using fun i => Ideal.Quotient.mk_surjective (g i)
  let B := (Finset.univ : Finset (Fin n)).sup (fun i => (G i).totalDegree)
  refine ⟨B + 1, fun {d p} hd hp => ?_⟩
  have hspan : π p ∈ Submodule.span ℂ (Set.range g) := hg.symm ▸ Submodule.mem_top
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hspan
  let a := ∑ i, c i • G i
  have hπ : π a = π p := by
    change π.toLinearMap a = π p
    simpa only [a, map_sum, map_smul, AlgHom.toLinearMap_apply, π, Ideal.Quotient.mkₐ_eq_mk, hG]
      using hc
  have hmem : p - a ∈ J := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change π (p - a) = 0
    rw [map_sub, hπ, sub_self]
  have ha : homogeneousComponent d a = 0 := by
    simp only [a, map_sum, map_smul]
    refine Finset.sum_eq_zero fun i _ => ?_
    have hdeg : (G i).totalDegree ≤ B :=
      Finset.le_sup (f := fun i => (G i).totalDegree) (Finset.mem_univ i)
    rw [homogeneousComponent_eq_zero d (G i) (by omega), smul_zero]
  simpa only [map_sub, homogeneousComponent_eq_self hp, ha, sub_zero] using
    homogeneousComponent_mem_of_mem hJ hmem d

private theorem homogeneousComponent_mul_of_homogeneous_right {I : Type*}
    (p : MvPolynomial I ℂ) {q : MvPolynomial I ℂ} {d m : ℕ}
    (hq : q.IsHomogeneous m) (hm : m ≤ d) :
    homogeneousComponent d (p * q) = homogeneousComponent (d - m) p * q := by
  rw [q.as_sum, Finset.mul_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  have hdeg : a.degree = m := by
    simpa only [Finsupp.degree_apply] using (hq.degree_eq_sum_deg_support ha).symm
  have hmon : monomial a (q.coeff a) = C (q.coeff a) * monomial a (1 : ℂ) := by
    rw [C_mul_monomial, mul_one]
  rw [hmon, mul_left_comm p, homogeneousComponent_C_mul,
    Langlands.Algebra.MvPolynomialLeadingFinite.homogeneousComponent_mul_monomial,
    hdeg, ite_eq_left hm, mul_left_comm (homogeneousComponent (d - m) p)]

namespace Langlands.RealReductive

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G}

local instance uniformOrderNormedRing : NormedRing 𝔸 := moduleNormedRing 𝔸
local instance uniformOrderNormedAlgebra : NormedAlgebra ℝ 𝔸 := moduleNormedAlgebra 𝔸
local instance uniformOrderExpCharts : ChartedSpace R.lieAlgebra G := R.expChartedSpace

local notation "𝔤ℂ" => R.complexLieAlgebra
local notation "U" => UniversalEnvelopingAlgebra ℂ 𝔤ℂ
local notation "F" => degreeFiltration ℂ 𝔤ℂ
local notation "D" => R.smoothScalarRightEnveloping

namespace ParabolicPair

variable (P : ParabolicPair R)
  {I : Type w} (b : Module.Basis I ℝ P.splitPart)

local notation "Ω" => Subtype (fun H : P.splitPart => H ∈ P.openPositiveChamber)
local notation "q" => (P.chamberSplitLinearSymbol b)
local notation "lift" => (P.chamberSplitLift b)

/-- A fixed cofinite central annihilator gives a common bound for reducing
split derivatives on every smooth compact-bifinite function it annihilates. -/
def UniformChamberSplitOrderStatement [Fintype I] : Prop :=
  P.IsMinimal → ∀ J : Ideal R.envelopingCenter,
    Module.Finite ℂ (R.envelopingCenter ⧸ J) →
    ∃ N : ℕ, ∀ {f : G → ℂ}
      (hf : ContMDiff 𝓘(ℝ, R.lieAlgebra) 𝓘(ℝ, ℂ) ∞ f)
      [FiniteDimensional ℂ (compactTranslateSpace R f)],
      J ≤ compactTranslateSmoothAnnihilator hf →
      ∀ {d : ℕ} {p : MvPolynomial I ℂ}, N ≤ d → p.IsHomogeneous (d + 1) →
        P.chamberRadialEvaluation hf (fun _ : Ω => lift p) ∈
          P.chamberSplitEvaluationFiltration hf d

set_option maxHeartbeats 650000 in
theorem uniformChamberSplitOrder [Fintype I] : UniformChamberSplitOrderStatement P b := by
  intro hP J hJ
  classical
  let A := P.chamberGradingData hP
  let l := (Finset.univ : Finset A.ι).toList
  have hl : l.Nodup := Finset.nodup_toList _
  have hall (j : A.ι) : j ∈ l := Finset.mem_toList.mpr (Finset.mem_univ _)
  let σ := radialPrincipalSymbol A.basis hl hall q
  obtain ⟨e, z, _, hzJ, hfin⟩ := P.exists_cofinite_chamberCentralRelations b hP J
    hJ hl hall
  let K := P.chamberCentralPowerIdeal b hP e
  obtain ⟨B₀, hB₀⟩ := exists_homogeneous_mem_of_finite_quotient K
    (P.chamberCentralPowerIdeal_isHomogeneous b hP e) hfin
  let m (i : A.LeadIndex) := e i * A.leadDegree i
  let s (i : A.LeadIndex) := P.chamberCentralLeadForm b hP i ^ e i
  refine ⟨max B₀ (Finset.univ.sup m), fun {f} hf _ hann {d p} hd hp => ?_⟩
  have hB : B₀ ≤ d + 1 := by omega
  have hK : p ∈ K := hB₀ hB hp
  obtain ⟨a, ha⟩ := Ideal.mem_span_range_iff_exists_fun.mp (show p ∈ Ideal.span (Set.range s) from hK)
  have hm (i : A.LeadIndex) : m i ≤ d + 1 := by
    have h := Finset.le_sup (f := m) (Finset.mem_univ i)
    omega
  have hs (i : A.LeadIndex) : (s i).IsHomogeneous (m i) := by
    simpa only [s, m, Nat.mul_comm] using (P.chamberCentralLeadForm_isHomogeneous b hP i).pow (e i)
  let r (i : A.LeadIndex) := homogeneousComponent (d + 1 - m i) (a i)
  have hr : ∑ i, r i * s i = p := by
    have hh := congrArg (homogeneousComponent (d + 1)) ha
    simpa only [map_sum, homogeneousComponent_eq_self hp,
      homogeneousComponent_mul_of_homogeneous_right _ (hs _) (hm _), r] using hh
  have hLift (i : A.LeadIndex) :
      lift (r i) ∈ F (d + 1 - m i) ∧ σ (d + 1 - m i) (lift (r i)) = r i :=
    P.chamberSplitLift_isHomogeneous b A.basis hl hall (homogeneousComponent_isHomogeneous _ _)
  let Y := ∑ i, lift (r i) * (z i : U)
  have hY (i : A.LeadIndex) : lift (r i) * (z i : U) ∈ F (d + 1) := by
    rw [← Nat.sub_add_cancel (hm i)]
    exact mul_mem_degreeFiltration ℂ 𝔤ℂ (hLift i).1 (hzJ i).2.1
  have hsymbol (i : A.LeadIndex) : σ (d + 1) (lift (r i) * (z i : U)) = r i * s i := by
    have h := radialPrincipalSymbol_mul A.basis hl hall q (hLift i).1 (hzJ i).2.1
    change σ (d + 1 - m i + m i) (lift (r i) * (z i : U)) =
      σ (d + 1 - m i) (lift (r i)) * σ (m i) (z i : U) at h
    rw [Nat.sub_add_cancel (hm i), (hLift i).2, (hzJ i).2.2] at h
    exact h
  have hSY : σ (d + 1) Y = p := by
    change σ (d + 1) (∑ i, lift (r i) * (z i : U)) = p
    rw [map_sum, ← hr]
    exact Finset.sum_congr rfl fun i _ => hsymbol i
  let B := compactTranslateSmoothInclusion (R := R) (f := f) hf
  have hA : Y ∈ compactTranslateEnvelopingAnnihilator hf :=
    Submodule.sum_mem _ fun i _ => (compactTranslateEnvelopingAnnihilator hf).mul_mem_left _
      (show (z i : U) ∈ compactTranslateEnvelopingAnnihilator hf from hann (hzJ i).1)
  have hzero : P.chamberRadialEvaluation hf (fun _ : Ω => Y) = 0 := by
    funext H
    apply LinearMap.ext
    intro w
    rw [P.chamberRadialEvaluation_apply hf, show D Y (B w) = 0 from hA w]
    rfl
  have hred := P.constant_sub_chamberSplitLift_radialPrincipalSymbol_mem b hP A.basis hl hall
    (Submodule.sum_mem _ fun i _ => hY i : Y ∈ F (d + 1))
  change (fun _ : Ω => Y - lift (σ (d + 1) Y)) ∈ _ at hred
  rw [hSY] at hred
  have hev := P.chamberRadialEvaluation_mem_filtration hf hred
  change P.chamberRadialEvaluation hf ((fun _ : Ω => Y) - (fun _ : Ω => lift p)) ∈ _ at hev
  rw [map_sub, hzero, zero_sub] at hev
  exact (P.chamberSplitEvaluationFiltration hf d).neg_mem_iff.mp hev

end ParabolicPair
end Langlands.RealReductive
