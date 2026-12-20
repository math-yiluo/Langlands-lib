import Langlands.Endoscopy.Weighted.DiagramToralTransport
import Langlands.Endoscopy.Weighted.LeviLieClasses
import Langlands.Endoscopy.Weighted.RegularToralStabilizer

/-! # Restricting representatives of the transported class to a Levi -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme GaloisPointComparison
open RationalLie GeometricLie MulAction LocalDuality
open scoped _root_.CategoryTheory.MonObj TensorProduct

variable {F K : Type} [Field F] [Field K] [Algebra F K]

/-- The rational toral class for the full transported coordinate. -/
def transportedDiagramClass (g n : DiagramPinned F K)
    (e : g.datum.Y ≃ₗ[ℤ] n.datum.Y) (z : K ⊗[ℤ] g.datum.Y) : Set n.lie :=
  stableToralClass n.pin (diagramToralPoint n.datum K (e.toLinearMap.baseChange K z))

/-- The ambient class depends only on the transported geometric orbit.
The smaller class for the same coordinate supplies representatives of
the ambient class whenever a base point exists in the smaller one. -/
def DiagramLeviClassesStatement : Prop :=
  ∀ {F K : Type} [Field F] [CharZero F] [Field K] [Algebra F K] [IsAlgClosure F K]
    {M : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom M.X.hom]
    (g n : DiagramPinned F K) (i₀ : g.pin.toSplitPinning.torus.toGrp ⟶ baseChanged F K M)
    (f : n.group ⟶ M), IsConnectedReductive n.group → IsClosedSubgroup f →
    ∀ e N y, IsDiagramTorusTransport g n (M := M) i₀ f e N y →
    (n.group.affinePointsTarget f (CommAlgCat.of F K)).range =
      N.map (MulAut.conj y).toMonoidHom →
    ∀ z : K ⊗[ℤ] g.datum.Y,
      let W := transportedDiagramClass g n e z
      (∀ e', IsDiagramTorusTransport g n (M := M) i₀ f e' N y →
        transportedDiagramClass g n e' z = W) ∧
      (ToralRegular (diagramToralPoint n.datum K (e.toLinearMap.baseChange K z)) →
        ∀ {A : CommGroupScheme (Spec (CommRingCat.of F))} (a : A.toGrp ⟶ n.group),
        IsSplitSubtorus a →
        ∀ (r : DiagramPinned F K) (i : r.group ⟶ n.group),
        (torusCentralizer a).IsRepresentedBy i →
        ∀ d, IsDiagramTorusTransport g r (M := M) i₀ (i ≫ f) d N y →
          let V := transportedDiagramClass g r d z
          let j := Lie.targetMapLinear i F
          let b := rationalPoints.map i
          Set.MapsTo j V W ∧
          ∀ x ∈ V,
            let T := stabilizer (rationalPoints n.group) (j x)
            T ≤ b.range ∧ T.comap b = stabilizer (rationalPoints r.group) x ∧
            (∃ χ, Dynamic.centralizer χ = torusCentralizer a ∧
              Function.Bijective (leviClassMap K χ (extend K n.group (j x)))) ∧
            ∀ (J : Type) (X : J → r.lie),
              LieOrbitRepresentatives (rationalPoints r.group) V X →
              LieOrbitRepresentatives (rationalPoints n.group) W (fun k => j (X k)))

end Langlands.Endoscopy.Weighted
