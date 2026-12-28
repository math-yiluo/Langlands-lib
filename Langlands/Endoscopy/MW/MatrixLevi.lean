import Langlands.Endoscopy.MW.EndoscopicDescent
import Langlands.Endoscopy.MW.DualFace
import Langlands.Endoscopy.MW.PinnedLevi
import Langlands.Endoscopy.MW.MatrixPinning

/-! # Realizing a matrix commutant by a rational Levi -/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj
open Langlands.Stabilization.Elliptic.QuasiSplitRealization

namespace Langlands.Endoscopy.MW
open Generic Parameter Ngo LocalDuality Weighted TransferFactor

/-- The same representation realizes the kernel, the pinned lifts and
the dual group data on the canonical dual torus. -/
def PinnedMatrixModel {F K : Type} [Field F] [Field K] [Algebra F K]
    (p : DiagramPinned F K) {W : Type} [Group W] (q : W →* Gal(K/F))
    {n : ℕ} (C : Subgroup (ComplexGL n × W))
    (R : MatrixRepresentation (complexDual p.datum) (Fin n)) : Prop :=
  IsClosedSubgroup R ∧ R.rationalMatrix.range = C.comap (MonoidHom.inl (ComplexGL n) W) ∧
  (∀ w, ∃ g, (g, w) ∈ C ∧ Implements R g (dualPinnedAction p.datum (pinningStar p.pin (q w)))) ∧
  ∃ x, IsDualGroupData C p.pin q (R.rationalMatrix.comp (dualSection p.datum)) x

/-- The commutant of a matrix cocharacter projecting onto the Weil group
is realized by a quasi-split rational Levi, with compatible dual tori. -/
def MatrixLeviStatement : Prop :=
  ∀ {F : Type} [Field F] [CharZero F] (p : DiagramPinned F (AlgebraicClosure F)),
    IsRationalSplitting p.pin →
    ∀ {W : Type} [Group W] (q : W →* Gal(AlgebraicClosure F/F)), DenseRange q →
    ∀ (L : MatrixLGroup W), RealizesMatrixAction p.pin q L →
    ∀ i : MatrixRepresentation (Gm (Spec (CommRingCat.of ℂ))).toGrp (Fin L.n),
    i.rationalMatrix.range ≤ L.dual →
    let C := L.group ⊓ (Subgroup.centralizer (Set.range i.rationalMatrix)).comap
      (MonoidHom.fst (ComplexGL L.n) W)
    (∀ w, ∃ g, (g, w) ∈ C) →
    IsConnected {g | (g, (1 : W)) ∈ C} ∧
    ∃ (R : MatrixRepresentation (complexDual p.datum) (Fin L.n)) (x : p.datum.X) (ν : p.datum.Y),
      PinnedMatrixModel p q L.group R ∧ R.restrict (dualCocharacter p.datum x) = i ∧
      (∀ a ∈ p.datum.simple, 0 ≤ p.datum.datum.coroot' a x) ∧
      (∀ σ, (pinningStar p.pin σ).val.weightEquiv x = x) ∧
      (∀ a ∈ p.datum.simple, 0 ≤ p.datum.datum.root' a ν) ∧
      (∀ σ, (pinningStar p.pin σ).val.coweightEquiv ν = ν) ∧
      (∀ a, p.datum.datum.coroot' a x = 0 ↔ p.datum.datum.root' a ν = 0) ∧
      ∃ A : LeviSpace (Iso.refl p.group), A.origin.z = 1 ∧ IsQuasiSplit A.M ∧
        ∃ (_ : IsAffineHom A.M.X.hom) (_ : LocallyOfFiniteType A.M.X.hom)
          (d : GaloisPinningData F (AlgebraicClosure F) A.M), IsRationalSplitting d ∧
          let r : DiagramPinned F (AlgebraicClosure F) := { group := A.M, pin := d }
          ∃ (f : DiagramStandardFace p r ν) (j : complexDual r.datum ⟶ complexDual p.datum),
            f.incl = A.m ∧
            (Dynamic.parabolic (CommGroupScheme.groupHom f.cochar ≫ p.pin.inclusion)).IsRepresentedBy A.i ∧
            IsClosedSubgroup j ∧
            (Dynamic.centralizer (dualCocharacter p.datum x)).IsRepresentedBy j ∧
            PinnedMatrixModel r q C (R.restrict j) ∧
            ∀ t : DualTorus r.datum, dualSection r.datum t ≫ j.hom.hom =
              dualSection p.datum (t.comp f.push.symm.toAddEquiv.toAddMonoidHom.toMultiplicative)

end Langlands.Endoscopy.MW
