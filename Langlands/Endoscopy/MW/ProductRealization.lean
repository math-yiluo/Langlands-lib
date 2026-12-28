import Langlands.Endoscopy.MW.MatrixLevi
import Langlands.Endoscopy.MW.EllipticExtension
import Langlands.Endoscopy.MW.TwistedCentralizer

/-! # Rational realization of the Levi of a product datum -/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj
open Langlands.Stabilization.Elliptic.QuasiSplitRealization

namespace Langlands.Endoscopy.MW
open Generic Parameter Data Ngo LocalDuality Weighted TransferFactor

/-- A defining cocharacter of the twisted dual Levi in matrix coordinates.
It is central in the Levi, fixed by the Weil group and by the twist. -/
def DualSubgroup.DefiningCocharacter {W : Type} [Group W] {L : TwistedMatrixLGroup W}
    (M : DualSubgroup L)
    (i : MatrixRepresentation (Gm (Spec (CommRingCat.of ℂ))).toGrp (Fin L.n)) : Prop :=
  i.rationalMatrix.range ≤ M.jointCenter ∧
  M.model.dual = L.dual ⊓ Subgroup.centralizer (Set.range i.rationalMatrix)

/-- A simultaneous realization of two given matrix extensions on a rational
standard Levi and its ambient group, with the specified dual cocharacter. -/
def RealizesLeviInclusion {F : Type} [Field F] {W : Type} [Group W]
    (q : W →* Gal(AlgebraicClosure F/F)) {n : ℕ}
    (B C : Subgroup (ComplexGL n × W))
    (i : MatrixRepresentation (Gm (Spec (CommRingCat.of ℂ))).toGrp (Fin n)) : Prop :=
  ∃ p : DiagramPinned F (AlgebraicClosure F), IsQuasiSplit p.group ∧ IsRationalSplitting p.pin ∧
    ∃ (R : MatrixRepresentation (complexDual p.datum) (Fin n)) (x : p.datum.X) (ν : p.datum.Y),
      PinnedMatrixModel p q B R ∧ R.restrict (dualCocharacter p.datum x) = i ∧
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

/-- MW I.3.3 (1) and the rational Levi in the product construction. -/
def ProductRealizationStatement : Prop :=
  ∀ {W : Type} [Group W] {L : TwistedMatrixLGroup W} (M : DualSubgroup L)
    (i : MatrixRepresentation (Gm (Spec (CommRingCat.of ℂ))).toGrp (Fin L.n)),
    M.DefiningCocharacter i → M.IsJointLevi ∧
    ∀ {F : Type} [Field F] [CharZero F] [TopologicalSpace W]
      (q : W →ₜ* Gal(AlgebraicClosure F/F)), FiniteWeilDescent q → DenseRange q →
      L.toMatrixLGroup.Algebraic → NoNormalUnipotents L.dual →
    ∀ {a : W → ComplexGL L.n} (D : EndoscopicDatum M.model a) (E : EndoscopicDatum L a),
    E.s * D.s⁻¹ ∈ center M.model.toMatrixLGroup → (E.group : Set _) = dualProduct L E.s D.group →
    i.rationalMatrix.range ≤ D.dual ∧ D.dual = E.dual ⊓ M.model.dual ∧
    D.group = E.group ⊓ M.group ∧
    D.group = E.group ⊓ (Subgroup.centralizer (Set.range i.rationalMatrix)).comap
      (MonoidHom.fst (ComplexGL L.n) W) ∧
    RealizesLeviInclusion q.toMonoidHom E.group D.group i

end Langlands.Endoscopy.MW
