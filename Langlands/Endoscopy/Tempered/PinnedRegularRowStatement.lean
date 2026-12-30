import Langlands.Endoscopy.LieTrace.OrdinaryDualGroups
import Langlands.Endoscopy.LieTrace.ComparisonReduction

/-! # A rational regular row on the pinned endoscopic torus -/

namespace Langlands.Endoscopy.Tempered
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted
open LieKernel LieTrace LieTrace.OrdinaryContext
open scoped _root_.CategoryTheory.MonObj RationalLie

set_option maxRecDepth 12000
set_option maxHeartbeats 2400000 in
/-- The pinned endoscopic torus contains a rational tangent regular in the
ambient group. Compatible pinned dual groups and the identity twist suffice
for a nonempty image fibre at every row. -/
def PinnedRegularRowStatement : Prop :=
  ∀ {F K : Type} [Field F] [CharZero F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [Field K] [CharZero K] [Algebra F K] [IsAlgClosure F K]
    {G H : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
    [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType H.X.hom]
    (C : OrdinaryContext K G G H),
    ∃ v : lieKernel C.pinH.torus.toGrp F,
      let y := Additive.ofMul (Lie.targetMap C.pinH.inclusion F v)
      y ∈ C.Rows ∧ ∀ {E : OrdinaryData G H}, OrdinaryGeometry C E → OrdinaryFinite K E →
        ∃ r : OrdinaryRow K E, r.y = y ∧
          ((∀ g, C.twist g = g) → C.HasPinnedDualGroups →
            Nonempty (Fin r.X.n) ∧ ∀ y' ∈ E.rows, ∃ x, E.image y' x)

end Langlands.Endoscopy.Tempered
