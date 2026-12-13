import Langlands.Representation.RealReductive.FaceRayFamilySampling
import Langlands.Representation.RealReductive.OrbitDirectionalSmooth
import Mathlib.Analysis.Calculus.UniformLimitsDeriv

/-! # Relations among neutral face-ray coefficients -/

noncomputable section

open Filter
open scoped InnerProductSpace Topology

set_option autoImplicit false

namespace Langlands.RealReductive.CoefficientExpansion

universe u v w i

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} (P₀ : ParabolicPair R)

local instance familyRelationsNormedRing : NormedRing 𝔸 := moduleNormedRing 𝔸
local instance familyRelationsNormedAlgebra : NormedAlgebra ℝ 𝔸 := moduleNormedAlgebra 𝔸

/-- Grouped neutral ray coefficients are continuous on the zero Levi.
Finite linear relations between normalized matrix coefficients pass to
the corresponding ray coefficients, as do directional derivative identities
on the zero Levi. -/
def FaceRayFamilyRelationsStatement : Prop :=
  ∀ (hmin : P₀.IsMinimal) {H₀ : P₀.splitPart} (hH₀ : H₀ ∈ P₀.closedPositiveChamber),
    let P := P₀.chamberPointParabolic hmin H₀
    let h := P₀.chamberPointStandardFace hmin hH₀
    ∀ (π : HilbertRepresentation.{v, w} G), π.IsUnitary → IsAdmissibleLC π.action R.maximalCompact →
    ∀ {ι : Type i} [Fintype ι] (x : ι → π.Space) (y : ι → harishChandraSpace R π.toFrechet),
      let f (j : ι) (g : G) := ⟪x j, π.action g (y j).val⟫_ℂ
      (∀ j, IsKBifiniteFunction R (f j)) →
      ∀ (E : ∀ j, CompatibleFaceExpansion h (f j))
        (H : P.splitPart) (hH : H ∈ P.openPositiveChamber),
          ∀ (ζ : ℂ), ζ.re = 0 → ∀ (k : ℕ),
            let a (j : ι) (p : R.maximalCompact × P.zeroLeviSubgroup × R.maximalCompact) (t : ℝ) :=
              normalizedFaceValue (f j) p H t
            let q (j : ι) (p : R.maximalCompact × P.zeroLeviSubgroup × R.maximalCompact) :=
              (E j).neutralRayCoeff hH ζ k p
            (∀ j k₁ k₂, Continuous (fun m => q j (k₁, m, k₂))) ∧
            (∀ (p : ι → R.maximalCompact × P.zeroLeviSubgroup × R.maximalCompact) (c : ι → ℂ),
              (∀ t, ∑ j, c j * a j (p j) t = 0) → ∑ j, c j * q j (p j) = 0) ∧
            ∀ i j k₁ k₂ l₁ l₂ (X : P.zeroLevi.lieAlgebra),
              (∀ t m, HasDerivAt (fun s : ℝ => a i (k₁, m * P.zeroLevi.exp (s • X), k₂) t)
                (a j (l₁, m, l₂) t) 0) →
              ∀ m, HasDerivAt (fun s : ℝ => q i (k₁, m * P.zeroLevi.exp (s • X), k₂))
                (q j (l₁, m, l₂)) 0

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1000000 in
theorem faceRayFamilyRelations : FaceRayFamilyRelationsStatement.{u, v, w, i} P₀ := by
  intro hmin H₀ hH₀ P h π hu ha ι _ x y f hK E H hH ζ hζ k a q
  let _ := moduleNormedRing_completeSpace 𝔸
  let _ := P.zeroLevi.expChartedSpace
  let _ := ChartedSpace.locallyCompactSpace P.zeroLevi.lieAlgebra P.zeroLeviSubgroup
  let B := ⋃ j, (E j).face.neutralExponents H
  let _ := (Set.finite_iUnion fun j => (E j).finite_neutralExponents hH).fintype
  have hre (ν : P.ComplexDual) (hν : ν ∈ B) : (ν H).re = 0 := by
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hν
    exact hj.2
  have hB (j : ι) : (E j).face.neutralExponents H ⊆ B :=
    Set.subset_iUnion (fun j => (E j).face.neutralExponents H) j
  obtain ⟨S, w, hlim⟩ :=
    faceRayFamilySampling (P₀ := P₀) hmin hH₀ π hu ha x y hK E H hH hre hB ζ hζ k
  let A (t : ℝ) (j : ι) (p : R.maximalCompact × P.zeroLeviSubgroup × R.maximalCompact) :=
    ∑ s : S, w t s * a j p (t + s.val)
  have hU (j : ι) (k₁ k₂ : R.maximalCompact) (K : Set P.zeroLeviSubgroup) (hKc : IsCompact K) :
      TendstoUniformlyOn (fun t m => A t j (k₁, m, k₂)) (fun m => q j (k₁, m, k₂)) atTop K := by
    simpa only [q, (E j).neutralRayCoeff_eq_grouped hH hre (hB j)] using hlim j k₁ k₂ K hKc
  refine ⟨?_, ?_, ?_⟩
  · intro j k₁ k₂
    apply (tendstoLocallyUniformly_iff_forall_isCompact.mpr (hU j k₁ k₂)).continuous
    refine Frequently.of_forall fun t => continuous_finsetSum _ fun s _ => ?_
    apply Continuous.const_mul
    apply Continuous.const_mul
    apply continuous_const.inner
    exact π.continuous_action.comp
      ((((continuous_const.mul continuous_subtype_val).mul continuous_const) :
        Continuous fun m : P.zeroLeviSubgroup =>
          ((k₁ : G) * (P.splitPartExp ((t + s.val) • H) : G) * (m : G)) * (k₂ : G)).prodMk
        continuous_const)
  · intro p c hrel
    have hpt (j : ι) : Tendsto (fun t => A t j (p j)) atTop (𝓝 (q j (p j))) :=
      (hU j (p j).1 (p j).2.2 {(p j).2.1} isCompact_singleton).tendsto_at (Set.mem_singleton _)
    have hsum (t : ℝ) : ∑ j, c j * A t j (p j) = 0 := by
      calc
        _ = ∑ j, ∑ s : S, w t s * (c j * a j (p j) (t + s.val)) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          dsimp only [A]
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun s _ => by ring
        _ = ∑ s : S, w t s * ∑ j, c j * a j (p j) (t + s.val) := by
          rw [Finset.sum_comm]
          simp only [Finset.mul_sum]
        _ = 0 := by simp only [hrel, mul_zero, Finset.sum_const_zero]
    have ht := tendsto_finsetSum (Finset.univ : Finset ι) fun j _ => (hpt j).const_mul (c j)
    exact tendsto_nhds_unique ht (by simpa only [hsum] using tendsto_const_nhds (x := (0 : ℂ)))
  · intro i j k₁ k₂ l₁ l₂ X hderiv m
    have hD (t : ℝ) (m' : P.zeroLeviSubgroup) :
        HasDerivAt (fun s : ℝ => A t i (k₁, m' * P.zeroLevi.exp (s • X), k₂))
          (A t j (l₁, m', l₂)) 0 := by
      exact HasDerivAt.fun_sum fun s _ => (hderiv (t + s.val) m').const_mul (w t s)
    let γ (s : ℝ) := m * P.zeroLevi.exp (s • X)
    let I := Set.Ioo (-1 : ℝ) 1
    let J := Set.Icc (-1 : ℝ) 1
    have hγ : Continuous γ := (P.zeroLevi.continuous_mul_exp_smul X).comp
      (continuous_const.prodMk continuous_id)
    have hcomp (a : ι) (b c : R.maximalCompact) :
        TendstoUniformlyOn (fun t s => A t a (b, γ s, c)) (fun s => q a (b, γ s, c)) atTop I :=
      ((hU a b c (γ '' J) (isCompact_Icc.image hγ)).comp γ).mono
        (fun s hs => ⟨s, Set.Ioo_subset_Icc_self hs, rfl⟩)
    have hDlim := hasDerivAt_of_tendstoUniformlyOn isOpen_Ioo (hcomp j l₁ l₂)
      (Eventually.of_forall fun t s _ => P.zeroLevi.hasDerivAt_mul_exp_smul
        (f := fun m' => A t i (k₁, m', k₂)) (f' := fun m' => A t j (l₁, m', l₂))
        (X := X) (hD t) m s)
      (fun s hs => (hcomp i k₁ k₂).tendsto_at hs) (x := 0) (by simp)
    simpa only [γ, zero_smul, P.zeroLevi.exp_zero, mul_one] using hDlim

end Langlands.RealReductive.CoefficientExpansion
