import Langlands.Endoscopy.LieTrace.TruncatedKernel
import Mathlib.Topology.Algebra.Polynomial

/-! # Coefficients of asymptotic expansions of truncated kernels -/

noncomputable section
namespace Langlands.Endoscopy.LieTrace
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted Weighted.RationalLie
open HarmonicAnalysis LieKernel MeasureTheory QuotientIntegration Filter
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie LieKernel.Instances
  _root_.Topology
universe u v

/-- A finite expansion with a common period for the frequencies and coefficients
polynomial on lattice lines. The remainder tends to zero along every translate
of the ray with direction `d`. Coefficients outside the frequency set are zero. -/
def HasRayExpansion {L : Type v} [AddCommGroup L] (K : L → ℂ) (d : L)
    (p : (Multiplicative L →* ℂ) → L → ℂ) : Prop :=
  ∃ (S : Finset (Multiplicative L →* ℂ)) (N : ℕ), 0 < N ∧
    (∀ χ ∈ S, ∀ x : L, χ (Multiplicative.ofAdd (N • x)) = 1) ∧
    (∀ χ ∉ S, p χ = 0) ∧
    (∀ χ x y, ∃ P : Polynomial ℂ, ∀ n : ℕ, p χ (x + n • y) = P.eval (n : ℂ)) ∧
    ∀ x : L, Tendsto (fun n : ℕ => K (x + n • d) -
        ∑ χ ∈ S, p χ (x + n • d) * χ (Multiplicative.ofAdd (x + n • d))) atTop (𝓝 0)

/-- Uniqueness, including comparison across different periods, and the Fourier
symmetry of the constant coefficient for compactly truncated kernels. -/
def TraceCoefficientStatement : Prop :=
  (∀ {L : Type v} [AddCommGroup L] (K : L → ℂ) (d : L)
      (p q : (Multiplicative L →* ℂ) → L → ℂ),
      HasRayExpansion K d p → HasRayExpansion K d q → p = q) ∧
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F] (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom] {ψ : UnitaryAdditiveCharacter F} (P : Kernel G ψ)
    (f f' : SchwartzBruhat (Space G)) (A : Subgroup (rationalPoints G)),
    IsClosed (A : Set (rationalPoints G)) →
    ∀ (hA : ∀ a : A, ∀ X : Space G, a.val • X = X)
      (ν : Measure (LeftQuotient A)) [IsFiniteMeasureOnCompacts ν]
      {L : Type v} [AddCommGroup L] (U : L → Set (LeftQuotient A)), (∀ T, IsCompact (U T)) →
      ∀ (d : L) (p q : (Multiplicative L →* ℂ) → L → ℂ),
        HasRayExpansion (fun T => truncatedKernel P A hA ν (U T) f (P.hat f')) d p →
        HasRayExpansion (fun T => truncatedKernel P A hA ν (U T) (P.hat f) f') d q →
        p 1 0 = q 1 0

end Langlands.Endoscopy.LieTrace
