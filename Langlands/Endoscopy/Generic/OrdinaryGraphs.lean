import Langlands.Endoscopy.LieTrace.OrdinaryGeometry

/-! # Ordinary images between two fixed Cartans -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted Weighted.RationalLie
open HarmonicAnalysis LieKernel LieTrace MeasureTheory
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie LieKernel.Instances
universe u

/-- A finite family of linear graphs on open subsets of a fixed Cartan, with
the self-dual measures on the two Cartans, describes ordinary matching on the rows. -/
def OrdinaryGraphsStatement : Prop :=
  ∀ {F K : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F] [Field K] [Algebra F K] [IsAlgClosure F K]
    {G S H : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [IsAffineHom S.X.hom] [IsAffineHom H.X.hom]
    [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType S.X.hom] [LocallyOfFiniteType H.X.hom]
    (C : OrdinaryContext K G S H) {ψ : UnitaryAdditiveCharacter F}
    (P : Kernel G ψ) (R : Kernel S ψ) (Q : Kernel H ψ), C.Compatible P R Q →
    ∀ {x : Space G} {y : Space H}, Regular G x → Regular H y →
    ∃ (n : ℕ) (e : Fin n → Cartan G x ≃ₗ[F] Cartan H y) (U : Fin n → Set (Cartan G x)),
      (∀ i, IsOpen (U i) ∧ MeasurePreserving (e i) (P.dZ x) (Q.dZ y) ∧
        ∀ v ∈ U i, Regular G v.val ∧ Regular H (e i v).val) ∧
      ∀ D : OrdinaryData G H, OrdinaryGeometry C D → OrdinaryComparison K D P Q →
        ∀ (v : Cartan G x) (w : Cartan H y), w.val ∈ D.rows →
          (D.image w.val v.val ↔ ∃ i, v ∈ U i ∧ e i v = w)

end Langlands.Endoscopy.Generic
