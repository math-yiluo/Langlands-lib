import Langlands.Endoscopy.LieKernel.OrdinaryRoots

/-! # Invariant pairings for ordinary endoscopic data -/

namespace Langlands.Endoscopy.LieKernel

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted Weighted.RationalLie
open LieTrace HarmonicAnalysis
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie Instances

universe u

/-- When the pinned map matches roots and coroots, the inner twist and every admissible
torus identification induce isometries for suitable invariant pairings on the Lie algebras. -/
def OrdinaryPairingsStatement : Prop :=
  ∀ {F K : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] [Field K] [CharZero K]
    [Algebra F K] [IsAlgClosure F K] (G S H : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffineHom G.X.hom] [IsAffineHom S.X.hom] [IsAffineHom H.X.hom]
    [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType S.X.hom] [LocallyOfFiniteType H.X.hom],
    IsConnectedReductive G → IsConnectedReductive S → IsConnectedReductive H →
    ∀ C : OrdinaryContext K G S H, C.CarriesRoots →
      Nonempty (Pairing G) ∧ ∀ B : Pairing G, ∃ (D : Pairing S) (E : Pairing H),
        (∀ {x z} (X : RegularChart x) (Z : RegularChart z) (a : X.T ≅ Z.T)
          (h : affinePoints C.sc.cover (CommAlgCat.of F K)),
          C.InnerAt X Z a h → ∃ e, X.Induces Z a e ∧
            ∀ v w, D.form (e v).val (e w).val = B.form v.val w.val) ∧
        ∀ {y z} (Y : C.ImageAt y z), ∃ e, Y.Y.Induces Y.Z Y.a e ∧
          ∀ v w, D.form (e v).val (e w).val = E.form v.val w.val

end Langlands.Endoscopy.LieKernel
