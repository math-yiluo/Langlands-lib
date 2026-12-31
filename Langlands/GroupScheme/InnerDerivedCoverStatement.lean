import Langlands.GroupScheme.SimplyConnected.DerivedCover
import Langlands.GroupScheme.GaloisCocycleRefinement
import Langlands.GroupScheme.LocalGroupIso

/-! # Inner identifications on the simply connected covers of derived groups -/

universe u
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.GroupScheme
open GaloisCocycle

/-- A finite Galois identification with inner discrepancies lifts, after a
finite Galois refinement, to the simply connected derived covers. The lift
intertwines the maps to the ambient groups and has inner discrepancies. -/
def InnerDerivedCoverStatement : Prop :=
  ∀ {k L : Type u} [Field k] [CharZero k] [Field L] [Algebra k L]
    [FiniteDimensional k L] [IsGalois k L]
    {G H D D' C C' : GroupScheme (Spec (CommRingCat.of k))}
    {d : D ⟶ G} {p : C ⟶ D} {d' : D' ⟶ H} {p' : C' ⟶ D'},
    IsSimplyConnectedDerivedCover d p → IsSimplyConnectedDerivedCover d' p' →
    ∀ (φ : LocalGroupIso G H (cover k L)),
      (∀ σ : L ≃ₐ[k] L, ∃ g : cover k L ⟶ G.X,
        ∀ {Z : Over (Spec (CommRingCat.of k))} (a : Z ⟶ cover k L) (x : Z ⟶ G.X),
          φ.toFun a ((a ≫ g) * x * (a ≫ g)⁻¹) = φ.toFun (a ≫ arrow k L σ) x) →
      ∃ (E : Type u) (_ : Field E) (_ : Algebra k E) (_ : FiniteDimensional k E) (_ : IsGalois k E)
        (_ : Algebra L E) (_ : IsScalarTower k L E) (ψ : LocalGroupIso C C' (cover k E)),
        (∀ {Z : Over (Spec (CommRingCat.of k))} (a : Z ⟶ cover k E) (x : Z ⟶ C.X),
          ψ.toFun a x ≫ (p' ≫ d').hom.hom = φ.toFun (a ≫ coverMap k L E) (x ≫ (p ≫ d).hom.hom)) ∧
        ∀ σ : E ≃ₐ[k] E, ∃ c : cover k E ⟶ C.X,
          ∀ {Z : Over (Spec (CommRingCat.of k))} (a : Z ⟶ cover k E) (x : Z ⟶ C.X),
            ψ.toFun a ((a ≫ c) * x * (a ≫ c)⁻¹) = ψ.toFun (a ≫ arrow k E σ) x

end Langlands.GroupScheme
