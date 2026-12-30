import Langlands.Endoscopy.LieTrace.CartanDilation
import Langlands.Endoscopy.LieTrace.UnfoldedWeyl

/-! # The compactly truncated trace on fixed Cartan quotients -/

noncomputable section
namespace Langlands.Endoscopy.LieTrace
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted Weighted.RationalLie
open HarmonicAnalysis LieKernel MeasureTheory QuotientIntegration SimultaneousTransfer
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie
  LieKernel.Instances CompactlySupported
universe u

section
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom] {ψ : UnitaryAdditiveCharacter F} (P : Kernel G ψ)

/-- The cutoff averaged over the stabilizer of the chosen Cartan representative. -/
def fixedCutoff (x : Space G) (hx : Regular G x) (b : C_c(rationalPoints G, ℝ))
    (p : LeftQuotient (torus G x) × LeftQuotient (torus G x)) : ℂ :=
  torusWeight (torus G x) (P.measures x hx).dh b p

/-- The regular Cartan density before the toral and ambient measure ratio. -/
def fixedCutoffPair (x : Space G) (hx : Regular G x) (b : C_c(rationalPoints G, ℝ))
    (f g : SchwartzBruhat (Space G)) : Cartan G x → ℂ :=
  fixedCartanPair x (torus G x) (P.measures x hx).ν (fixedCutoff P x hx b) f.val g.val
end

/-- For every compact open truncation, the inner orbital measure, weight and
normalization can be held fixed on each regular Cartan. -/
def FixedCartanTraceStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom], IsConnectedReductive G →
    ∀ {ψ : UnitaryAdditiveCharacter F} (P : Kernel G ψ), CoherentMeasures G P.dg P.measures →
    ∀ (N : P.Normalization) (C : Cartans G) (A : Subgroup (rationalPoints G))
      (hA : ∀ a : A, ∀ X : Space G, a.val • X = X) (m : OrbitMeasure P.dg.val A)
      (U : Set (LeftQuotient A)), IsCompact U → IsOpen U →
      (∃ b : C_c(rationalPoints G, ℝ), IsCutoffLift A m.dh U b ∧ ∀ x, 0 ≤ b x) ∧
      ∀ b : C_c(rationalPoints G, ℝ), IsCutoffLift A m.dh U b →
      ∀ f g : SchwartzBruhat (Space G),
        (∀ (x : Space G) (hx : Regular G x) (z : Cartan G x),
          unfoldedOrbital P b f g N z.val =
            ((N.b x : ℂ) / N.a) * fixedCutoffPair P x hx b f g z ∧
          (Regular G z.val → Integrable
            (fixedOrbitPair (torus G x) (fixedCutoff P x hx b) f.val g.val z.val)
            ((P.measures x hx).ν.prod (P.measures x hx).ν))) ∧
        (∀ i, Integrable (fixedCutoffPair P (C.point i) (C.regular i) b f g)
          (P.dZ (C.point i))) ∧
        truncatedKernel P A hA m.ν U f g =
          ∑ i, ((weylOrder G (C.point i) : ℂ)⁻¹ * ((N.b (C.point i) : ℂ) / N.a)) *
            ∫ z, fixedCutoffPair P (C.point i) (C.regular i) b f g z ∂P.dZ (C.point i)

end Langlands.Endoscopy.LieTrace
