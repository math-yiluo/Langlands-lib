import Langlands.GroupScheme.Reductive.StarAction
import Langlands.GroupScheme.Reductive.QuasiSplit
import Langlands.GroupScheme.Absolute.RegularCocharacterBorelProof

/-! # A finite splitting field and regular cocharacters for a quasi-split group -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry

namespace Langlands.GroupScheme

/-- A quasi-split group admits a maximal torus with a Galois-stable base over a
finite Galois splitting field. Each ground-field cocharacter regular over this
field defines a geometric Borel. -/
def QuasiSplitBasedCellStatement : Prop :=
  ∀ {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom], IsQuasiSplit G →
    ∃ (L : Type u) (_ : Field L) (_ : Algebra k L) (_ : FiniteDimensional k L) (_ : IsGalois k L)
      (d : GaloisPinningData k L G),
      IsMaximalTorus d.inclusion ∧
      (∀ σ : L ≃ₐ[k] L, d.galoisAction σ ∈ d.toSplitPinning.basedRootDatumAut) ∧
      ∀ ν : cocharacterLattice d.torus,
        IsRegularCocharacter (T := (CommGroupScheme.baseChange (algebraBaseMap k L)).obj d.torus)
          ((GroupScheme.baseChange (algebraBaseMap k L)).map d.inclusion)
          (cocharacterLattice.baseChange (algebraBaseMap k L) d.torus ν) →
        ∃ (B : GroupScheme (Spec (CommRingCat.of k))) (j : B ⟶ G),
          (Dynamic.parabolic (CommGroupScheme.groupHom ν ≫ d.inclusion)).IsRepresentedBy j ∧
          IsGeometricBorelSubgroup j

end Langlands.GroupScheme
