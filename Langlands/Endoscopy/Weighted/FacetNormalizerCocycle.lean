import Langlands.Endoscopy.Weighted.FacetMaxTorus
import Langlands.Endoscopy.TwistedConjugacy
import Langlands.GroupScheme.SimplyConnected.DerivedCover

/-! # Transfer of simply connected normalizer cocycles -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard Plancherel
open scoped CategoryTheory.MonObj RationalLie

universe i x y r u u'

namespace Chart

variable {D : BasedDatum.{i,x,y}} {S : Set D.I} {k : Type r} [Field k] [Finite k]
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
  (C : Chart S P)

local notation "K" => SeparableClosure F
variable {L : Type u'} [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L] {A' : FieldFrame k L} {B' : TameFrame A'}
  {Q : TameGrading B'} (E : Chart S Q)

local notation "K'" => SeparableClosure L

/-- A common word in lifts of root reflections, with matching graded terms
for the lift parameters and the character values of the torus factors. -/
def PairedNormalizers (z : GeometricLie.Points K C.G) (z' : GeometricLie.Points K' E.G) : Prop :=
  ∃ (t : Lie.AffinePoints C.p.toSplitPinning.torus.toGrp K)
      (t' : Lie.AffinePoints E.p.toSplitPinning.torus.toGrp K') (l : List S)
      (n : S → GeometricLie.Points K C.G) (n' : S → GeometricLie.Points K' E.G),
    z = C.point t * (l.map n).prod ∧
    z' = E.point t' * (l.map n').prod ∧
    (∀ a ∈ l, ∃ (c : Kˣ) (c' : K'ˣ) (x : B.tameField) (y : B'.tameField),
      C.IsRootLift a c (n a) ∧ E.IsRootLift a c' (n' a) ∧
      c.val = x.val ∧ c'.val = y.val ∧ SameGradedTerm P.graded Q.graded x y) ∧
    ∀ χ : D.X, ∃ (x : B.tameField) (y : B'.tameField),
      (Lie.characterValue (C.L.weight χ) t).val = x.val ∧
      (Lie.characterValue (E.L.weight χ) t').val = y.val ∧
      SameGradedTerm P.graded Q.graded x y

end Chart

/-- A tame cocycle on the simply connected derived cover whose projection
twists the Galois action on the chart torus transfers to the other cover.
The projected values and their inverses have separate matching words. -/
def FacetNormalizerCocycleStatement : Prop :=
  ∀ {D : BasedDatum.{i,x,y}} {R : Set D.I} {k : Type r} [Field k] [Finite k]
    {N : ℕ}, WaldspurgerGood N (ringChar k) → Module.finrank ℤ D.X ≤ N →
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {L : Type u'} [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
    {A' : FieldFrame k L} {B' : TameFrame A'} {Q : TameGrading B'}
    {C : Chart R P} {E : Chart R Q}
    {U : Set D.I} (W : Words U) (t : Transport R k),
    C.NormalizedBy W → E.NormalizedBy W → C.Realizes t → E.Realizes t →
  ∀ {H J : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom J.X.hom]
    {H' J' : GroupScheme (Spec (CommRingCat.of L))} [IsAffineHom J'.X.hom]
    (d : H ⟶ C.G) (π : J ⟶ H) (d' : H' ⟶ E.G) (π' : J' ⟶ H'),
    IsSimplyConnectedDerivedCover d π → IsSimplyConnectedDerivedCover d' π' →
  ∀ c : TwistedConjugacy.Cocycle (Gal(SeparableClosure F/F))
      (GeometricLie.Points (SeparableClosure F) J),
    IsLocallyConstant c.val → (∀ σ ∈ B.tameField.fixingSubgroup, c.val σ = 1) →
    (∀ (σ : Gal(SeparableClosure F/F)) a,
      let z := c.val σ ≫ (π ≫ d).hom.hom
      ∃ b, z * (σ • C.point a) * z⁻¹ = C.point b) →
    ∃ c' : TwistedConjugacy.Cocycle (Gal(SeparableClosure L/L))
        (GeometricLie.Points (SeparableClosure L) J'),
      IsLocallyConstant c'.val ∧ (∀ σ' ∈ B'.tameField.fixingSubgroup, c'.val σ' = 1) ∧
      ∀ (τ : TameOperator k) (σ : Gal(SeparableClosure F/F)) (σ' : Gal(SeparableClosure L/L)),
        τ.RealizedBy B σ → τ.RealizedBy B' σ' →
        let z := c.val σ ≫ (π ≫ d).hom.hom
        let z' := c'.val σ' ≫ (π' ≫ d').hom.hom
        C.PairedNormalizers E z z' ∧ C.PairedNormalizers E z⁻¹ z'⁻¹

end Langlands.Endoscopy.Weighted.Facet
