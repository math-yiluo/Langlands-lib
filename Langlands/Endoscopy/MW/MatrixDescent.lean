import Langlands.Endoscopy.MW.QuasiSplitDual
import Langlands.Endoscopy.MW.MatrixOuter
import Langlands.Endoscopy.MW.WeilDescent
import Langlands.Endoscopy.Generic.Semisimple

/-! # Quasi-split descent from a matrix extension of the Weil group -/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj
open Langlands.Stabilization.Elliptic.QuasiSplitRealization

namespace Langlands.Endoscopy.MW
open Ngo Generic Parameter

/-- The pinned action determined by the whole matrix extension descends to a
finite Galois action and gives the complex dual of a quasi-split group. -/
def PinnedMatrixDescent {F : Type} [Field F] {W : Type} [Group W] [TopologicalSpace W]
    (ρ : W →ₜ* Gal(AlgebraicClosure F/F)) (L : MatrixLGroup W)
    {A : GroupScheme (Spec (CommRingCat.of ℂ))} [IsAffineHom A.X.hom]
    (p : SplitPinning A) (R : MatrixRepresentation A (Fin L.n)) : Prop :=
  ∃ (K : FiniteGaloisIntermediateField F (AlgebraicClosure F))
    (t : Gal(K/F) →* p.basedRootDatumAut),
    (∀ w g, (g, w) ∈ L.group → ∀ a, t ((ρ w).restrictNormal K) = a ↔
      ∃ x : rationalPoints A,
        Implements R (R.rationalMatrix x * g) (p.basedRootDatumAutLift a)) ∧
    ∃ (H : GroupScheme (Spec (CommRingCat.of F))) (_ : IsAffineHom H.X.hom)
      (_ : LocallyOfFiniteType H.X.hom), IsQuasiSplit H ∧
      (∃ d : GaloisPinningData F K H,
        (∀ σ, d.galoisAction σ ∈ d.toSplitPinning.basedRootDatumAut) ∧
        QuasiSplitPinnedRealization.CompatibleVectors d ∧ PinnedDualAction p t d) ∧
      ∀ d : GaloisPinningData F (AlgebraicClosure F) H,
        PinnedDualAction p (fun τ => t (τ.restrictNormal K)) d

/-- Descent for any pinned closed realization of the kernel, and existence
of such a realization for algebraic kernels without normal unipotents. -/
def MatrixDescentStatement : Prop :=
  ∀ {F : Type} [Field F] [CharZero F] {W : Type} [Group W] [TopologicalSpace W]
    (ρ : W →ₜ* Gal(AlgebraicClosure F/F)), FiniteWeilDescent ρ → ∀ L : MatrixLGroup W,
    (∃ c : W →* ComplexGL L.n × W, Continuous c ∧ ∀ w, c w ∈ L.group ∧ (c w).2 = w) →
    (∀ {A : GroupScheme (Spec (CommRingCat.of ℂ))} [IsAffineHom A.X.hom]
      (p : SplitPinning A) (R : MatrixRepresentation A (Fin L.n)), IsClosedSubgroup R →
      R.rationalMatrix.range = L.dual → PinnedMatrixDescent ρ L p R) ∧
    (L.Algebraic → (∀ N : Subgroup L.dual, N.Normal →
      (∀ g ∈ N, IsNilpotent (g.val.val - 1)) → N = ⊥) →
      ∃ (A : GroupScheme (Spec (CommRingCat.of ℂ))) (_ : IsAffineHom A.X.hom)
        (p : SplitPinning A) (R : MatrixRepresentation A (Fin L.n)),
        IsClosedSubgroup R ∧ R.rationalMatrix.range = L.dual ∧ PinnedMatrixDescent ρ L p R)

end Langlands.Endoscopy.MW
