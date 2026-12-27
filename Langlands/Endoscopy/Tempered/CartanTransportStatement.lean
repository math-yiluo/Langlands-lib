import Langlands.Endoscopy.LieTrace.OrdinaryGeometry
import Langlands.BaseChange.CompactCentralizerNormalization

/-! # Transport of Cartan measures under ordinary torus identifications -/

noncomputable section
namespace Langlands.Endoscopy.Tempered

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted.RationalLie
open MeasureTheory HarmonicAnalysis LieKernel LieTrace BaseChange
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie LieKernel.Instances

universe u

/-- A Cartan identification induced by an isomorphism of the representing tori
preserves the exponential measure comparison. With compact volume one, kernel
compatibility at the pair amounts to equality of the restricted forms. -/
def CartanTransportStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    {G H : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
    [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType H.X.hom]
    {x : Space G} {y : Space H} (X : RegularChart x) (Y : RegularChart y)
    (a : X.T ≅ Y.T) (e : Cartan G x ≃ₗ[F] Cartan H y), X.Induces Y a e →
    ∀ (k : HasLargestCompactOpenSubgroup (torus G x)) (l : HasLargestCompactOpenSubgroup (torus H y)),
      (∀ dV : Measure (Cartan G x), CartanExponential G x dV k.haar →
        CartanExponential H y (dV.map e) l.haar) ∧
      ∀ {ψ : UnitaryAdditiveCharacter F} (P : Kernel G ψ) (Q : Kernel H ψ),
        (P.measures x X.regular).dh = k.haar → (Q.measures y Y.regular).dh = l.haar →
        (CompatibleAt P Q x y e ↔
          ∀ v w, Q.pairing.form (e v).val (e w).val = P.pairing.form v.val w.val)

end Langlands.Endoscopy.Tempered
