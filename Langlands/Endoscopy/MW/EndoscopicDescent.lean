import Langlands.Endoscopy.MW.MatrixOuter
import Langlands.Endoscopy.MW.WeilDescent
import Langlands.Endoscopy.MW.QuasiSplitDual
import Langlands.Endoscopy.Cover.PinnedDualGroupLSplitting
import Langlands.Endoscopy.Generic.Semisimple

/-! # The quasi-split group of a twisted matrix datum -/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj
open Langlands.Stabilization.Elliptic.QuasiSplitRealization

namespace Langlands.Endoscopy.MW
open Generic Data Parameter Ngo LocalDuality TransferFactor

/-- In the given matrix extension, the canonical complex dual has exactly
the kernel as its image, and every Weil element has a lift acting through
the pinned action on that dual. -/
def RealizesMatrixAction {F K : Type} [Field F] [Field K] [Algebra F K]
    {H : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom H.X.hom]
    [LocallyOfFiniteType H.X.hom] (d : GaloisPinningData F K H)
    {W : Type} [Group W] (q : W → Gal(K/F)) (L : MatrixLGroup W) : Prop :=
  ∃ R : MatrixRepresentation (complexDual (pinningDatum d)) (Fin L.n),
    IsClosedSubgroup R ∧ R.rationalMatrix.range = L.dual ∧
    ∀ w, ∃ g, (g, w) ∈ L.group ∧
      Implements R g (dualPinnedAction (pinningDatum d) (pinningStar d (q w)))

/-- Quasi-split realization at a finite splitting field and on the algebraic
closure, including a rational splitting and comparison for arbitrary
geometric pinning data. -/
def EndoscopicDescentStatement : Prop :=
  ∀ {F : Type} [Field F] [CharZero F] {W : Type} [Group W] [TopologicalSpace W]
    (ρ : W →ₜ* Gal(AlgebraicClosure F/F)), FiniteWeilDescent ρ →
    ∀ (L : TwistedMatrixLGroup W), L.toMatrixLGroup.Algebraic →
    (∀ N : Subgroup L.dual, N.Normal → (∀ g ∈ N, IsNilpotent (g.val.val - 1)) → N = ⊥) →
    ∀ {a : W → ComplexGL L.n} (D : EndoscopicDatum L a),
    D.matrixLGroup.Algebraic ∧
    (∀ N : Subgroup D.dual, N.Normal → (∀ g ∈ N, IsNilpotent (g.val.val - 1)) → N = ⊥) ∧
    ∃ (H : GroupScheme (Spec (CommRingCat.of F))) (_ : IsAffineHom H.X.hom)
      (_ : LocallyOfFiniteType H.X.hom), IsQuasiSplit H ∧
      (∃ (K : FiniteGaloisIntermediateField F (AlgebraicClosure F))
        (d : GaloisPinningData F K H), IsRationalSplitting d ∧
        RealizesMatrixAction d (fun w => (ρ w).restrictNormal K) D.matrixLGroup) ∧
      (∃ d : GaloisPinningData F (AlgebraicClosure F) H, IsRationalSplitting d) ∧
      ∀ d : GaloisPinningData F (AlgebraicClosure F) H,
        RealizesMatrixAction d ρ D.matrixLGroup

end Langlands.Endoscopy.MW
