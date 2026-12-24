import Langlands.Endoscopy.LieTrace.OrbitalHowe

/-! # Uniform vanishing of orbital integrals away from the null cone -/

namespace Langlands.Endoscopy.LieTrace
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted Weighted.RationalLie
open HarmonicAnalysis LieKernel Filter Set
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie LieKernel.Instances
open scoped _root_.Topology
universe u

/-- Directions indistinguishable from zero by continuous scalar invariants of the
rational adjoint action. -/
def NullDirection {F : Type u} [Field F] [TopologicalSpace F]
    (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom] (z : Space G) : Prop :=
  ∀ p : Space G → F, Continuous p → (∀ (g : rationalPoints G) x, p (g • x) = p x) → p z = p 0

/-- For orbits meeting a common compact set, tests supported in bounded translates
vanish on the orbits when the normalized centers approach a non-null direction. -/
def OrbitalEscapeStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom] {ψ : UnitaryAdditiveCharacter F} (P : Kernel G ψ)
    (C : Set (Space G)), BoundedOrbits G C → ∀ z : Space G, ¬ NullDirection G z →
    ∀ B : Set (Space G), IsCompact B → ∃ U ∈ 𝓝 z, ∀ᶠ a : F in 𝓝 0,
      ∀ x : Space G, a • x ∈ U → ∀ f : SchwartzBruhat (Space G),
        Function.support f.val ⊆ (fun b => x + b) '' B → ∀ y ∈ C, P.J y f = 0

end Langlands.Endoscopy.LieTrace
