import Langlands.Endoscopy.Nonstandard.NgoRealizationSteps

/-! # Extending a characteristic parameter over the Laurent disc -/

noncomputable section
namespace Langlands.Endoscopy.Nonstandard.PrescribedDiagrams.AllMeasures

open Weighted Langlands.Ngo Langlands.Ngo.Nonstandard
open _root_.CategoryTheory _root_.AlgebraicGeometry Opposite
open scoped ValuativeRel
open ToralTwist

attribute [local instance] LocalField.Laurent.valuativeRel laurentAlgebra

/-- A generic characteristic parameter given geometrically by a representative of
an integral regular orbit extends to the disc and has regular generic fibre. -/
def LaurentExtensionStatement : Prop :=
  ∀ {D : BasedDatum.{0,0,0}} {Γ : Type} [Group Γ] [Finite Γ] (σ : Γ →* D.datum.Aut)
    (k : Type) [Field k] [Finite k] (π : UnramifiedQuotient (LaurentSeries k) Γ)
    (P : EtaleRightTorsor (Spec (CommRingCat.of ↥𝒪[LaurentSeries k])) Γ)
    (q : P.F.obj (op (geometricTest (laurentPoint k) (SeparableClosure (LaurentSeries k)))))
    (M : ToralTwist (Spec.algebraMap k ↥𝒪[LaurentSeries k]) P σ)
    (b : IntegralRegularParameter π σ Set.univ)
    (X : ToralPoint D (SeparableClosure (LaurentSeries k))),
    toralOrbit Set.univ X = b.val.val →
    ∀ c : Over.mk (laurentPoint k) ⟶ M.base.bundle,
    M.space.chart q (toralPointMorphism X) ≫ M.cover =
      geometricProjection (laurentPoint k) (SeparableClosure (LaurentSeries k)) ≫ c →
    c.left ⁻¹ᵁ M.regular = ⊤ ∧
      ∃ section₀ : Over.mk (𝟙 (Spec (CommRingCat.of ↥𝒪[LaurentSeries k]))) ⟶ M.base.bundle,
        c.left = laurentPoint k ≫ section₀.left

end Langlands.Endoscopy.Nonstandard.PrescribedDiagrams.AllMeasures
