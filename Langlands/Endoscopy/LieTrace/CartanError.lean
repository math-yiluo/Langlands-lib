import Langlands.Endoscopy.LieTrace.CartanDilation
import Langlands.Endoscopy.LieTrace.CartanTail
import Langlands.Endoscopy.LieKernel.OrbitalBound

/-! # An integrated error bound for the two-test weight on a fixed Cartan -/

noncomputable section
namespace Langlands.Endoscopy.LieTrace
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted Weighted.RationalLie
open HarmonicAnalysis LieKernel MeasureTheory QuotientIntegration SimultaneousTransfer
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie LieKernel.Instances
universe u

/-- An error bounded by a constant plus a logarithmic tail on the joint orbital
support gives an exponentially small tail after Cartan integration. -/
def CartanErrorStatement : Prop :=
  OrbitalBoundStatement.{u} →
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom], IsConnectedReductive G →
    ∀ (x : Space G) (hx : Regular G x), ∃ ε : ℝ, 0 < ε ∧
    ∀ {ψ : UnitaryAdditiveCharacter F} (P : Kernel G ψ),
      CoherentMeasures G P.dg P.measures →
    ∀ (f g : SchwartzBruhat (Space G)) (dZ : Measure (Cartan G x)), dZ.IsAddHaarMeasure →
    ∀ m : ℕ, ∃ B : ℝ, 0 ≤ B ∧
    ∀ R δ C : ℝ, 0 ≤ R → 0 ≤ δ → 0 ≤ C →
    ∀ W : LeftQuotient (torus G x) × LeftQuotient (torus G x) → ℂ, Measurable W →
      (∀ z : Cartan G x, Regular G z.val →
        ∀ p q : rationalPoints G, f (p⁻¹ • z.val) ≠ 0 → g (q⁻¹ • z.val) ≠ 0 →
          ‖W (leftQuotientMap (torus G x) p, leftQuotientMap (torus G x) q)‖ ≤
            C * (δ + logTail m R (LocalField.residueNormalizedAbsoluteValue F
              (lieDiscriminant F z.val)))) →
      let ν := (P.measures x hx).ν
      let J := fixedCartanPair x (torus G x) ν W f.val g.val
      (∀ z : Cartan G x, Regular G z.val →
        Integrable (fixedOrbitPair (torus G x) W f.val g.val z.val) (ν.prod ν)) ∧
      Integrable J dZ ∧ (∫ z, ‖J z‖ ∂dZ) ≤ B * C * (δ + Real.exp (-(ε * R)))

end Langlands.Endoscopy.LieTrace
