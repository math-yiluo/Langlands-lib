import Langlands.Endoscopy.MW.ChartLevi
import Langlands.Endoscopy.MW.ChartCenter

/-! # The rational product family in a triplet chart -/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.MW
open Weighted Nonstandard Ngo LocalDuality SimultaneousTransfer Parameter Generic Data

attribute [local instance] geometricAffine

variable {F : Type} [Field F] {W : Type} [Group W] [TopologicalSpace W]
  {L : TwistedMatrixLGroup W} {M : DualSubgroup L} {a : W → ComplexGL L.n}

/-- Product at a given left translate of the smaller parameter, with the
specified representative of the cocycle on the larger datum. -/
def ProductAt (D : EndoscopicDatum M.model a) (c : ComplexGL L.n)
    (E : EndoscopicDatum L a) : Prop :=
  E.s = c * D.s ∧ E.cocycle = a ∧ (E.group : Set _) = dualProduct L E.s D.group

/-- The normalized parameters, the rational Levi inclusion for every product
and the elliptic extensions all use one central translate of the smaller datum. -/
def RationalProducts (q : W →* Gal(AlgebraicClosure F/F))
    (i : MatrixRepresentation (Gm (Spec (CommRingCat.of ℂ))).toGrp (Fin L.n))
    (D : EndoscopicDatum M.model a) : Prop :=
  ∃ z ∈ center M.model.toMatrixLGroup,
    (∀ v ∈ center M.model.toMatrixLGroup,
      (∃ E : EndoscopicDatum L a, ProductAt D (v * z) E) ↔ v ∈ M.fixedCenter) ∧
    (∀ v ∈ M.fixedCenter, ∀ E : EndoscopicDatum L a, ProductAt D (v * z) E →
      i.rationalMatrix.range ≤ D.dual ∧ D.dual = E.dual ⊓ M.model.dual ∧
      D.group = E.group ⊓ M.group ∧ RealizesLeviInclusion q E.group D.group i) ∧
    ∀ w ∈ M.fixedCenter, (M.ellipticClasses D (w * z)).Finite ∧
      (D.IsElliptic → ∃ v ∈ M.jointCenter, ∃ E : EndoscopicDatum L a,
        ProductAt D (v * w * z) E ∧ E.IsElliptic)

/-- Rational product data for all invariant dominant faces in one chart.
The restriction of the central cohomology class distinguishes representatives
of the original class even after passage to the dual Levi. -/
def RationalProductsStatement : Prop :=
  ∀ {F : Type} [Field F] [CharZero F] {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
    (d : GaloisPinningData F (AlgebraicClosure F) G) {W : Type} [Group W] [TopologicalSpace W]
    [IsTopologicalGroup W] (ρ : W →ₜ* Gal(AlgebraicClosure F/F)), FiniteWeilDescent ρ →
    DenseRange ρ → ∀ T : Triplet d ρ, ∃ C : MatrixChart d ρ T.θ,
      IsClosed (C.L.group : Set (ComplexGL C.L.n × W)) ∧ C.L.toMatrixLGroup.IsReductiveModel ∧
      ∀ x : (pinningDatum d).X,
        (∀ r ∈ (pinningDatum d).simple, 0 ≤ (pinningDatum d).datum.coroot' r x) →
        (∀ w, (pinningStar d (ρ w)).val.weightEquiv x = x) →
        ((pinnedTwist d T.θ)⁻¹).val.weightEquiv x = x →
        let i := C.R.restrict (dualCocharacter (pinningDatum d) x)
        ∃ M : DualSubgroup C.L,
          M.group = C.L.group ⊓ (Subgroup.centralizer (Set.range i.rationalMatrix)).comap
            (MonoidHom.fst (ComplexGL C.L.n) W) ∧
          IsClosed (M.group : Set (ComplexGL C.L.n × W)) ∧ (∀ w, (C.σ w, w) ∈ M.group) ∧
          M.model.toMatrixLGroup.IsReductiveModel ∧ M.DefiningCocharacter i ∧ M.IsJointLevi ∧
          ∀ a : WeilCocycles d ρ, T.Represents a →
            IsCocycle M.model.toMatrixLGroup (C.matrixCocycle a) ∧
            (∀ b : WeilCocycles d ρ, T.Represents b ↔ Cohomologous M.model.toMatrixLGroup
              (C.matrixCocycle b) (C.matrixCocycle a)) ∧
            ∀ D : EndoscopicDatum M.model (C.matrixCocycle a), RationalProducts ρ.toMonoidHom i D

end Langlands.Endoscopy.MW
