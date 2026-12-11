import Langlands.Representation.RealReductive.FaceRayDirection
import Langlands.Analysis.PolynomialExponentialSeriesCOne
import Langlands.Representation.RealReductive.CoefficientAsymptoticsStatement
import Langlands.Representation.RealReductive.MinimalParabolicRhoPositive

/-! # Continuous differentiability on the open split chamber -/

noncomputable section

set_option autoImplicit false

open Module Set

namespace Langlands.RealReductive

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} {P : ParabolicPair R}

namespace CoefficientExpansion

/-- In each split direction, the active exponents have bounded imaginary parts.
The same bound works for restrictions to a second split component. -/
theorem exists_imaginaryBound_of_restrictExponents {X : Type v} {Y : Type v}
    {G' : Type v} [Group G'] [TopologicalSpace G'] [IsTopologicalGroup G']
    {R' : RealReductiveGroup 𝔸 G'} {Q : ParabolicPair R'}
    {E : CoefficientExpansion P X} {E' : CoefficientExpansion Q Y}
    (hfin : E.HasFiniteLeadingExponents) (L : Q.splitPart →ₗ[ℝ] P.splitPart)
    (hrestrict : ∀ η ∈ E'.exponents, ∃ ν ∈ E.exponents, ∀ U, η U = ν (L U))
    (U : Q.splitPart) : ∃ B : ℝ, 0 ≤ B ∧ ∀ η ∈ E'.exponents, |(η U).im| ≤ B := by
  classical
  let a (ν : P.ComplexDual) := |(ν (L U)).im|
  refine ⟨∑ ν ∈ hfin.1.toFinset, a ν, Finset.sum_nonneg fun ν _ => abs_nonneg _, ?_⟩
  intro η hη
  obtain ⟨ν, hν, hv⟩ := hrestrict η hη
  obtain ⟨μ, hμ, α, _, heq⟩ := hfin.2 ν hν
  have hval : ν (L U) = μ (L U) - (α (L U) : ℂ) :=
    congrArg (fun ξ : P.ComplexDual => ξ (L U)) heq
  rw [hv, hval, Complex.sub_im, Complex.ofReal_im, sub_zero]
  exact Finset.single_le_sum (f := a) (fun _ _ => abs_nonneg _) (hfin.1.mem_toFinset.mpr hμ)

/-- A chamber expansion with bounded imaginary parts of the active exponents is
continuously differentiable in the open split chamber for fixed compact factors. -/
def ChamberExpansionCOneStatement : Prop :=
  letI := moduleNormedRing 𝔸
  letI := moduleNormedAlgebra 𝔸
  ∀ (E : CoefficientExpansion P (R.maximalCompact × R.maximalCompact)) (f : G → ℂ),
    E.IsChamberExpansion f →
    (∀ U : P.splitPart, ∃ B : ℝ, 0 ≤ B ∧ ∀ ν ∈ E.exponents, |(ν U).im| ≤ B) →
    ∀ k : R.maximalCompact × R.maximalCompact,
      ContDiffOn ℝ 1 (fun H => f ((k.1 : G) * (P.splitPartExp H : G) * (k.2 : G)))
        P.openPositiveChamber

theorem chamberExpansionCOne : ChamberExpansionCOneStatement (P := P) := by
  classical
  let _ := moduleNormedRing 𝔸
  let _ := moduleNormedAlgebra 𝔸
  intro E f hch him k
  let σ := Fin (finrank ℝ P.splitPart)
  let b := finBasis ℝ P.splitPart
  let e : P.splitPart ≃L[ℝ] (σ → ℝ) := b.equivFun.toContinuousLinearEquiv
  let s := e.symm ⁻¹' P.openPositiveChamber
  have hs : IsOpen s := P.isOpen_openPositiveChamber.preimage e.symm.continuous
  let p (ν : E.exponents) := E.polynomial ν.val k
  let z (ν : E.exponents) (i : σ) := ν.val (b i) - (P.rho (b i) : ℂ)
  choose B hB hb using fun i : σ => him (b i)
  have hbound (ν : E.exponents) (i : σ) : |(z ν i).im| ≤ ∑ j, B j := by
    simp only [z, Complex.sub_im, Complex.ofReal_im, sub_zero]
    exact (hb i ν.val ν.property).trans <|
      Finset.single_le_sum (f := B) (fun j _ => hB j) (Finset.mem_univ i)
  let F (ν : E.exponents) (x : σ → ℝ) :=
    (p ν).eval (fun i => (x i : ℂ)) * Complex.exp (∑ i, z ν i * (x i : ℂ))
  have hF (ν : E.exponents) (x : σ → ℝ) : F ν x = E.term ν.val k (e.symm x) := by
    have hpoly : (p ν).eval (fun i => (x i : ℂ)) = E.coefficient ν.val k (e.symm x) := by
      change (p ν).eval (fun i => (x i : ℂ)) =
        (p ν).eval (fun i => (b.repr (e.symm x) i : ℂ))
      exact congrArg (fun y : σ → ℝ => (p ν).eval (fun i => (y i : ℂ))) (e.apply_symm_apply x).symm
    have hv : e.symm x = ∑ i, x i • b i := b.equivFun_symm_apply x
    dsimp only [F]
    rw [term, hpoly]
    congr 2
    rw [hv, map_sum, map_sum, Complex.ofReal_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by
      simp only [z, map_smul, smul_eq_mul, Complex.real_smul, Complex.ofReal_mul]
      ring
  have hsum (x : σ → ℝ) (hx : x ∈ s) : Summable fun ν : E.exponents => ‖F ν x‖ := by
    simp only [hF]
    exact (hch (e.symm x) hx k).1.subtype E.exponents
  have hsupp (H : P.splitPart) : Function.support (fun ν => E.term ν k H) ⊆ E.exponents := by
    intro ν hν
    exact ⟨k, H, fun hz => hν (by simp [term, hz])⟩
  have hEq : EqOn
      (fun x => f ((k.1 : G) * (P.splitPartExp (e.symm x) : G) * (k.2 : G)))
      (fun x => ∑' ν : E.exponents, F ν x) s := by
    intro x hx
    simp only [hF]
    exact ((hasSum_subtype_iff_of_support_subset (hsupp (e.symm x))).2
      (hch (e.symm x) hx k).2).tsum_eq.symm
  have hcd := (Langlands.Analysis.polynomialExponentialSeriesCOne σ E.exponents p z
    E.degreeBound (∑ i, B i) (fun ν => E.totalDegree_le ν.val k)
    (Finset.sum_nonneg fun i _ => hB i) hbound s hs hsum).1.congr hEq
  simpa only [Function.comp_def, e.symm_apply_apply] using
    hcd.comp e.contDiff.contDiffOn (fun H hH => by
      change e.symm (e H) ∈ P.openPositiveChamber
      rwa [e.symm_apply_apply])

end CoefficientExpansion

end Langlands.RealReductive
