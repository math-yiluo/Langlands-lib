import Langlands.Endoscopy.LieTrace.ExpChart
import Langlands.Endoscopy.LieTrace.TruncatedKernel

/-! # Conjugation kernels via small exponential charts -/

noncomputable section
namespace Langlands.Endoscopy.LieTrace
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted Weighted.RationalLie
open HarmonicAnalysis LieKernel MeasureTheory QuotientIntegration
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie LieKernel.Instances
  _root_.Topology
universe u

section
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  [LocallyOfFiniteType G.X.hom] {ψ : UnitaryAdditiveCharacter F} (P : Kernel G ψ)

/-- The group conjugation kernel for a product of two compactly supported tests. -/
def groupKernel (φ φ' : SchwartzBruhat (rationalPoints G)) (x : rationalPoints G) : ℂ :=
  ∫ y, φ.val y * φ'.val (x⁻¹ * y * x) ∂P.dg.val

/-- Extension from a scaled Lie algebra test with support in a chart. -/
def ChartExtension (e : OpenPartialHomeomorph (Space G) (rationalPoints G)) (s : Fˣ)
    (f : SchwartzBruhat (Space G)) (φ : SchwartzBruhat (rationalPoints G)) : Prop :=
  (∀ X, f.val (s⁻¹ • X) ≠ 0 → X ∈ e.source) ∧
  (∀ X ∈ e.source, φ.val (e X) = f.val (s⁻¹ • X)) ∧ (∀ y ∉ e.target, φ.val y = 0)
end

/-- Simultaneous scaling of the two tests, pointwise in the conjugator and after truncation. -/
def GroupKernelStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F] (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom] {ψ : UnitaryAdditiveCharacter F} (P : Kernel G ψ)
    (N : P.Normalization) (e : OpenPartialHomeomorph (Space G) (rationalPoints G)),
    IsTraceChart N e → ∀ f f' : SchwartzBruhat (Space G), ∃ V ∈ 𝓝 (0 : F), ∀ s : Fˣ, (s : F) ∈ V →
      ∃ φ φ' : SchwartzBruhat (rationalPoints G), ChartExtension e s f φ ∧ ChartExtension e s f' φ' ∧
      let c := (N.a : ℂ) * (LocalField.residueNormalizedAbsoluteValue F (s : F) : ℂ) ^
        Module.finrank F (Space G)
      (∀ x, groupKernel P φ φ' x = c * adjointKernel P f f' x) ∧
      ∀ (A : Subgroup (rationalPoints G)) (hA : ∀ a : A, ∀ X : Space G, a.val • X = X)
        (ν : Measure (LeftQuotient A)) (U : Set (LeftQuotient A))
        (r : LeftQuotient A → rationalPoints G), (∀ q, Quotient.mk _ (r q) = q) →
        ∫ q in U, groupKernel P φ φ' (r q) ∂ν = c * truncatedKernel P A hA ν U f f'

end Langlands.Endoscopy.LieTrace
