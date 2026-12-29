import Langlands.Endoscopy.LieKernel.OrdinaryRoots

/-! # Stable cutoffs for ordinary transfer -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted Weighted.RationalLie
open LieKernel LieTrace Filter
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie LieKernel.Instances

/-- A sequence of cuts within the ordinary row locus, clopen on each
regular Cartan and constant on the whole reverse fibre of each point. -/
def OrdinaryCutsStatement : Prop :=
  ∀ {F K : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F] [Field K] [Algebra F K] [IsAlgClosure F K]
    {G S H : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [IsAffineHom S.X.hom] [IsAffineHom H.X.hom]
    [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType S.X.hom] [LocallyOfFiniteType H.X.hom]
    (C : OrdinaryContext K G S H) (D : OrdinaryData G H), IsConnectedReductive H →
    C.CarriesRoots → OrdinaryGeometry C D →
    ∃ U : ℕ → Set (Space H),
      (∀ n y, y ∈ U n → y ∈ D.rows ∧ Regular H y) ∧
      (∀ n x, Regular H x → IsClopen {v : Cartan H x | v.val ∈ U n}) ∧
      (∀ n y z, z ∈ stable H K y → (y ∈ U n ↔ z ∈ U n)) ∧
      (∀ n x y z, D.image y x → D.image z x → (y ∈ U n ↔ z ∈ U n)) ∧
      (∀ y ∈ D.rows, ∀ᶠ n in atTop, y ∈ U n) ∧
      ∀ y x, D.image y x → y ∈ D.rows

end Langlands.Endoscopy.Generic

#check Langlands.Endoscopy.Generic.OrdinaryCutsStatement
