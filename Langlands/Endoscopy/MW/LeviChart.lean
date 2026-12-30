import Langlands.Endoscopy.MW.ChartLevi
import Langlands.Endoscopy.MW.EquivariantDual

/-! # Simultaneous matrix coordinates for rational Levi spaces -/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.MW
open Weighted Nonstandard Ngo LocalDuality SimultaneousTransfer Parameter

attribute [local instance] geometricAffine

section
variable {F : Type} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
  {d : GaloisPinningData F (AlgebraicClosure F) G} {W : Type} [Group W] [TopologicalSpace W]
  {ρ : W →ₜ* Gal(AlgebraicClosure F/F)} {θ : G ≅ G}

/-- Coordinates of the dual Levi in the ambient chart, with the same Weil
section and twist. The cocharacter cuts out both the original face in dual
coordinates and the full dual commutant. -/
structure LeviChart (C : MatrixChart d ρ θ) (A : LeviSpace θ)
    [IsAffineHom A.M.X.hom] [LocallyOfFiniteType A.M.X.hom]
    (p : AdaptedPinning (AlgebraicClosure F) A.toParabolicPair)
    (q : GaloisPinningData F (AlgebraicClosure F) A.M) where
  x : (pinningDatum d).X
  dominant : ∀ r ∈ (pinningDatum d).simple, 0 ≤ (pinningDatum d).datum.coroot' r x
  face : ∀ r, (pinningDatum d).datum.coroot' ((p.transport d).indexEquiv r) x = 0 ↔
    p.pin.rootDatum.root' r p.ν = 0
  star : ∀ σ, (pinningStar d σ).val.weightEquiv x = x
  invTwist : ((pinnedTwist d θ)⁻¹).val.weightEquiv x = x
  j : DualGroup q ⟶ DualGroup d
  embedding : IsClosedSubgroup j
  centralizer : (Dynamic.centralizer (dualCocharacter (pinningDatum d) x)).IsRepresentedBy j
  torus : ∀ t : DualTorus (pinningDatum q), dualSection (pinningDatum q) t ≫ j.hom.hom =
    dualSection (pinningDatum d) (t.comp (p.push d q).symm.toAddEquiv.toAddMonoidHom.toMultiplicative)
  M : DualSubgroup C.L
  group : M.group = C.L.group ⊓ (Subgroup.centralizer (Set.range
    (C.R.restrict (dualCocharacter (pinningDatum d) x)).rationalMatrix)).comap
      (MonoidHom.fst (ComplexGL C.L.n) W)
  closed : IsClosed (M.group : Set (ComplexGL C.L.n × W))
  section_mem : ∀ w, (C.σ w, w) ∈ M.group
  model : M.model.toMatrixLGroup.IsReductiveModel
  defining : M.DefiningCocharacter (C.R.restrict (dualCocharacter (pinningDatum d) x))
  joint : M.IsJointLevi
  faithful : Function.Injective (C.R.restrict j).rationalMatrix
  mem : ∀ g w, (g, w) ∈ M.group ↔ g * (C.σ w)⁻¹ ∈ (C.R.restrict j).rationalMatrix.range
  weil : ∀ w t, C.σ w * (C.R.restrict j).rationalMatrix t * (C.σ w)⁻¹ =
    (C.R.restrict j).rationalMatrix (dualWeilAction q ρ.toMonoidHom w t)
  twist : ∀ t, C.L.twist * (C.R.restrict j).rationalMatrix t * C.L.twist⁻¹ =
    (C.R.restrict j).rationalMatrix (dualPointTwist q A.origin.actM t)

/-- The chart for the induced Levi automorphism. -/
def LeviChart.chart {C : MatrixChart d ρ θ} {A : LeviSpace θ}
    [IsAffineHom A.M.X.hom] [LocallyOfFiniteType A.M.X.hom]
    {p : AdaptedPinning (AlgebraicClosure F) A.toParabolicPair}
    {q : GaloisPinningData F (AlgebraicClosure F) A.M} (B : LeviChart C A p q) :
    MatrixChart q ρ A.origin.actM where
  L := B.M.model
  R := C.R.restrict B.j
  closed := B.embedding.comp C.closed
  faithful := B.faithful
  σ := C.σ
  continuous := C.continuous
  mem := B.mem
  weil := B.weil
  twist := B.twist
  commute := C.commute
  finite := C.finite

end

/-- One ambient model works for every rational Levi space and every Levi
pinning whose maximal torus and its inclusion descend to the ground field. -/
def LeviChartStatement : Prop :=
  ∀ {F : Type} [Field F] [CharZero F] {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
    (d : GaloisPinningData F (AlgebraicClosure F) G) {W : Type} [Group W] [TopologicalSpace W]
    [IsTopologicalGroup W] (ρ : W →ₜ* Gal(AlgebraicClosure F/F)) (T : Triplet d ρ),
    ∃ C : MatrixChart d ρ T.θ, IsClosed (C.L.group : Set (ComplexGL C.L.n × W)) ∧
      C.L.toMatrixLGroup.IsReductiveModel ∧ NoNormalUnipotents C.L.dual ∧
      ∀ A : LeviSpace T.θ,
        letI := A.levi.isConnectedReductive.isAffineHom
        letI := A.levi.isConnectedReductive.smooth
        ∃ p : AdaptedPinning (AlgebraicClosure F) A.toParabolicPair,
          ∀ q : GaloisPinningData F (AlgebraicClosure F) A.M, Nonempty (LeviChart C A p q)

end Langlands.Endoscopy.MW
