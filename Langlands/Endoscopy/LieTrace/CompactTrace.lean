import Langlands.Endoscopy.LieTrace.TruncatedWeyl

/-! # The Lie algebra trace pairing for a compact quotient -/

noncomputable section
namespace Langlands.Endoscopy.LieTrace
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted Weighted.RationalLie
open HarmonicAnalysis LieKernel MeasureTheory QuotientIntegration SimultaneousTransfer
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie LieKernel.Instances
universe u

section
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  [LocallyOfFiniteType G.X.hom] {ψ : UnitaryAdditiveCharacter F} (P : Kernel G ψ)
  (N : P.Normalization) {A : Subgroup (rationalPoints G)} (m : OrbitMeasure P.dg.val A)

/-- The product of two normalized orbital integrals with the quotient mass and
exponential measure corrections. -/
def compactTracePair (f f' : SchwartzBruhat (Space G)) (X : Space G) : ℂ := by
  classical
  exact if hx : Regular G X then
    (↑(N.b X / N.a * (m.ν.real Set.univ / (P.measures X hx).ν.real Set.univ)) : ℂ) *
      P.J X f * P.J X f'
    else 0

/-- The Cartan sum of the products. -/
def compactTrace (C : Cartans G) (f f' : SchwartzBruhat (Space G)) : ℂ :=
  ∑ i, (weylOrder G (C.point i) : ℂ)⁻¹ *
    ∫ z : Cartan G (C.point i), compactTracePair P N m f f' z.val ∂P.dZ (C.point i)
end

def CompactTraceStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F] (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom], IsConnectedReductive G →
    ∀ {ψ : UnitaryAdditiveCharacter F} (P : Kernel G ψ), CoherentMeasures G P.dg P.measures →
    ∀ (N : P.Normalization) (C : Cartans G) (A : Subgroup (rationalPoints G))
      (hA : ∀ a : A, ∀ X : Space G, a.val • X = X) (m : OrbitMeasure P.dg.val A),
      IsCompact (Set.univ : Set (LeftQuotient A)) →
      0 < m.ν.real Set.univ ∧ (∀ X (hx : Regular G X), 0 < (P.measures X hx).ν.real Set.univ) ∧
      ∀ f f' : SchwartzBruhat (Space G),
        P.WeylSum C (compactTracePair P N m f f') (truncatedKernel P A hA m.ν Set.univ f f') ∧
        compactTrace P N m C f f' = compactTrace P N m C f' f ∧
        compactTrace P N m C f (P.hat f') = compactTrace P N m C (P.hat f) f'

end Langlands.Endoscopy.LieTrace
