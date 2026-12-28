import Langlands.Endoscopy.LieKernel.Comparison

/-! # Truncated kernels for the Lie algebra trace formula -/

noncomputable section
namespace Langlands.Endoscopy.LieTrace
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted Weighted.RationalLie
open HarmonicAnalysis LieKernel MeasureTheory QuotientIntegration
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie LieKernel.Instances
universe u

section
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  [LocallyOfFiniteType G.X.hom] {ψ : UnitaryAdditiveCharacter F} (P : Kernel G ψ)

/-- The bilinear integral at a rational group element, using self-dual measure. -/
def adjointKernel (f f' : SchwartzBruhat (Space G)) (x : rationalPoints G) : ℂ :=
  ∫ X, f.val X * f'.val (x⁻¹ • X) ∂P.dx

/-- Descent to the left quotient by a subgroup acting trivially on the Lie algebra. -/
def quotientKernel (A : Subgroup (rationalPoints G)) (hA : ∀ a : A, ∀ X : Space G, a.val • X = X)
    (f f' : SchwartzBruhat (Space G)) : LeftQuotient A → ℂ :=
  descend A (adjointKernel P f f') (fun a x => by
    unfold adjointKernel
    simp only [mul_inv_rev, mul_smul, show ∀ X : Space G, a.val⁻¹ • X = X from hA a⁻¹])

/-- Integration over the compact region selected by a truncation. -/
def truncatedKernel (A : Subgroup (rationalPoints G)) (hA : ∀ a : A, ∀ X : Space G, a.val • X = X)
    (ν : Measure (LeftQuotient A)) (U : Set (LeftQuotient A))
    (f f' : SchwartzBruhat (Space G)) : ℂ :=
  ∫ q in U, quotientKernel P A hA f f' q ∂ν
end

/-- Absolute convergence and Fourier symmetry before and after compact truncation. -/
def TruncatedKernelStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F] (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom] {ψ : UnitaryAdditiveCharacter F} (P : Kernel G ψ)
    (f f' : SchwartzBruhat (Space G)),
    (∀ x : rationalPoints G, Integrable (fun X => f.val X * f'.val (x⁻¹ • X)) P.dx) ∧
    IsLocallyConstant (adjointKernel P f f') ∧
    adjointKernel P f (P.hat f') = adjointKernel P (P.hat f) f' ∧
    ∀ (A : Subgroup (rationalPoints G)), IsClosed (A : Set (rationalPoints G)) →
      ∀ (hA : ∀ a : A, ∀ X : Space G, a.val • X = X)
        (ν : Measure (LeftQuotient A)) [IsFiniteMeasureOnCompacts ν]
        (U : Set (LeftQuotient A)), IsCompact U →
      IsLocallyConstant (quotientKernel P A hA f f') ∧
      IntegrableOn (quotientKernel P A hA f f') U ν ∧
      truncatedKernel P A hA ν U f (P.hat f') = truncatedKernel P A hA ν U (P.hat f) f'

end Langlands.Endoscopy.LieTrace
