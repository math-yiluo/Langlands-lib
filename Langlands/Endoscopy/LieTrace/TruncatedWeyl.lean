import Langlands.Endoscopy.LieTrace.TruncatedKernel
import Langlands.Endoscopy.LieKernel.Analysis

/-! # The orbital expansion before removing the truncation -/

noncomputable section
namespace Langlands.Endoscopy.LieTrace
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted Weighted.RationalLie
open HarmonicAnalysis LieKernel MeasureTheory QuotientIntegration
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie LieKernel.Instances
universe u

section
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  [LocallyOfFiniteType G.X.hom] {ψ : UnitaryAdditiveCharacter F} (P : Kernel G ψ)
  (A : Subgroup (rationalPoints G)) (hA : ∀ a : A, ∀ X : Space G, a.val • X = X)
  (ν : Measure (LeftQuotient A)) (U : Set (LeftQuotient A))
  (f f' : SchwartzBruhat (Space G))

/-- The two tests at `X` and its translate by the inverse of a quotient representative. -/
def kernelPair (p : LeftQuotient A × Space G) : ℂ :=
  descend A (fun x => f.val p.2 * f'.val (x⁻¹ • p.2)) (fun a x => by
    simp only [mul_inv_rev, mul_smul, show ∀ X : Space G, a.val⁻¹ • X = X from hA a⁻¹]) p.1

/-- The pair on the orbit of `X`. At representatives `(x,g)` the two translates
are by `g⁻¹` and `(g*x)⁻¹` respectively. -/
def orbitalPair (X : Space G) (p : LeftQuotient A × LeftQuotient (torus G X)) : ℂ :=
  kernelPair A hA f f' (p.1, ActionOrbital.orbitFunction (rationalPoints G) X id p.2)

/-- The orbital coefficient in the Cartan integral, including the full discriminant
and the measure correction. It vanishes outside the regular semisimple locus. -/
def truncatedOrbital (N : P.Normalization) (X : Space G) : ℂ := by
  classical
  exact if hx : Regular G X then
    (↑(N.b X / N.a * lieDiscriminantFactor F X ^ 2) : ℂ) *
      ∫ p, orbitalPair A hA f f' X p ∂(ν.restrict U).prod (P.measures X hx).ν
    else 0
end

/-- Joint absolute integrability before and after passage to an orbit, and
Weyl integration of the compact truncation with absolutely integrable terms. -/
def TruncatedWeylStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F] (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom], IsConnectedReductive G →
    ∀ {ψ : UnitaryAdditiveCharacter F} (P : Kernel G ψ), CoherentMeasures G P.dg P.measures →
    ∀ (N : P.Normalization) (C : Cartans G) (A : Subgroup (rationalPoints G)),
    IsClosed (A : Set (rationalPoints G)) →
    ∀ (hA : ∀ a : A, ∀ X : Space G, a.val • X = X)
      (ν : Measure (LeftQuotient A)) [IsFiniteMeasureOnCompacts ν] (U : Set (LeftQuotient A)),
    IsCompact U → ∀ (f f' : SchwartzBruhat (Space G)),
      Integrable (kernelPair A hA f f') ((ν.restrict U).prod P.dx) ∧
      (∀ X (hx : Regular G X), Integrable (orbitalPair A hA f f' X)
        ((ν.restrict U).prod (P.measures X hx).ν)) ∧
      P.WeylSum C (truncatedOrbital P A hA ν U f f' N) (truncatedKernel P A hA ν U f f')

end Langlands.Endoscopy.LieTrace
