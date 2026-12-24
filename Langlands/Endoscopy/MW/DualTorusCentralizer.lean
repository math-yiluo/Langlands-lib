import Langlands.Endoscopy.MW.ReverseLevi
import Langlands.GroupScheme.Rational.SplitTorus
import Langlands.GroupScheme.Rational.TorusCentralizer
import Langlands.GroupScheme.MatrixRepresentationRationalPoints

/-! # Dual centralizers in complex torus coordinates -/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.MW
open Parameter Generic Data

universe u

/-- Compare the algebraic and matrix centralizers and apply the comparison
in the two directions of the Levi construction. -/
def DualTorusCentralizerStatement : Prop :=
  ∀ {W : Type u} [Group W] {L : TwistedMatrixLGroup W}
    {G : GroupScheme (Spec (CommRingCat.of ℂ))} [IsAffineHom G.X.hom]
    [Smooth G.X.hom] [ConnectedSpace G.X.left]
    (ρ : MatrixRepresentation G (Fin L.n)) [Mono ρ.hom.hom],
    ρ.rationalMatrix.range = L.dual →
    ∀ {T : CommGroupScheme (Spec (CommRingCat.of ℂ))} (i : T.toGrp ⟶ G),
    IsSplitSubtorus i →
    let A : Set (ComplexGL L.n) := Set.range (ρ.restrict i).rationalMatrix
    IsConnected {g | g ∈ L.dual ∧ g ∈ Subgroup.centralizer A} ∧
    (∀ {Z : GroupScheme (Spec (CommRingCat.of ℂ))} (j : Z ⟶ G),
      (torusCentralizer i).IsRepresentedBy j →
      (ρ.restrict j).rationalMatrix.range = L.dual ⊓ Subgroup.centralizer A ∧
      ∀ M : DualSubgroup L, (ρ.restrict j).rationalMatrix.range = M.model.dual →
        (∀ x ∈ M.group, x.1 ∈ Subgroup.centralizer A) →
        L.twist ∈ Subgroup.centralizer A → M.IsJointLevi) ∧
    (∀ [TopologicalSpace W] {a : W → ComplexGL L.n} {E : EndoscopicDatum L a}
      (C : DatumLevi E), fixedCenterComponent C.group = A →
        IsConnected {g | (g, (1 : W)) ∈ C.reverseGroup})

end Langlands.Endoscopy.MW
