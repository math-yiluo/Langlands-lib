import Langlands.Endoscopy.LieTrace.CartanDilation
import Langlands.Endoscopy.LieTrace.ChartDiscriminant
import Langlands.Endoscopy.LieTrace.GroupKernel

/-! # Transporting the two-test term from a Cartan subalgebra to its torus -/

noncomputable section
namespace Langlands.Endoscopy.LieTrace
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted Weighted.RationalLie
open HarmonicAnalysis LieKernel MeasureTheory QuotientIntegration
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie
  LieKernel.Instances _root_.Topology
universe u

/-- The group term on the entire torus, with density `D` and a fixed weight. -/
def fixedTorusPair {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom] (x : Space G)
    (S : Subgroup (rationalPoints G)) (ν : Measure (LeftQuotient S))
    (W : LeftQuotient S × LeftQuotient S → ℂ)
    (D : rationalPoints G → ℂ) (φ χ : SchwartzBruhat (rationalPoints G)) (t : torus G x) : ℂ :=
  D t.val * ∫ p, φ.val (p.1.out⁻¹ * t.val * p.1.out) *
    χ.val (p.2.out⁻¹ * t.val * p.2.out) * W p ∂ν.prod ν

/-- A single smallness bound for the first test suffices for all conjugators,
second tests, weights and quotient measures. -/
def TorusPairStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom], IsConnectedReductive G →
    ∀ {ψ : UnitaryAdditiveCharacter F} (P : Kernel G ψ) (N : P.Normalization)
      (e : OpenPartialHomeomorph (Space G) (rationalPoints G)), IsTraceChart N e →
    ∀ x : Space G, ∀ hx : Regular G x, ∀ U ∈ 𝓝 (0 : Cartan G x),
    ∀ f : SchwartzBruhat (Space G), ∃ V ∈ 𝓝 (0 : F), ∀ s : Fˣ, (s : F) ∈ V →
    ∀ φ : SchwartzBruhat (rationalPoints G), ChartExtension e s f φ →
      (∀ (t : torus G x) (p : rationalPoints G), φ.val (p⁻¹ * t.val * p) ≠ 0 →
        ∃ z ∈ U, z.val ∈ e.source ∧ e z.val = t.val) ∧
      ∀ (g : SchwartzBruhat (Space G)) (χ : SchwartzBruhat (rationalPoints G)),
        ChartExtension e s g χ →
      ∀ S : Subgroup (rationalPoints G), S ≤ torus G x → ∀ (ν : Measure (LeftQuotient S))
        (W : LeftQuotient S × LeftQuotient S → ℂ),
        let J := fixedCartanPair x S ν W f.val g.val
        let H := fixedTorusPair x S ν W
          (fun t => (LocalField.residueNormalizedAbsoluteValue F (groupDiscriminant G t) : ℂ)) φ χ
        (Integrable J (P.dZ x) → Integrable H (P.measures x hx).dh) ∧
        (∫ t, H t ∂(P.measures x hx).dh) = (N.b x : ℂ) *
          (LocalField.residueNormalizedAbsoluteValue F (s : F) : ℂ) ^
            Module.finrank F (Space G) * ∫ z, J z ∂P.dZ x

end Langlands.Endoscopy.LieTrace
