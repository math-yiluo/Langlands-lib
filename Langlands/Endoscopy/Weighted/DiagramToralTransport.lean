import Langlands.Endoscopy.Weighted.DiagramLieParameter
import Langlands.GroupScheme.GaloisPointRational
import Langlands.GroupScheme.InnerAutomorphism

/-! # Transport of geometric toral Lie vectors along a twisted diagram -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme GaloisPointComparison
open scoped _root_.CategoryTheory.MonObj TensorProduct

variable {F K : Type} [Field F] [Field K] [Algebra F K]
  {M : GroupScheme (Spec (CommRingCat.of F))}

/-- Images of toral tangent vectors with prescribed character values
under a specified geometric torus map. -/
def diagramTorusImages (g : DiagramPinned F K)
    (i : g.pin.toSplitPinning.torus.toGrp ⟶ baseChanged F K M)
    (X : ToralPoint g.datum K) : Set (Additive (lieKernel M K)) :=
  {Z | ∃ t : lieKernel g.pin.toSplitPinning.torus.toGrp K,
    (∀ χ, (Lie.characterValue χ t.val : DualNumber K).snd = X χ) ∧
    Additive.ofMul (Lie.kernelBaseChangeEquiv F K M K (Lie.targetMap i K t)) = Z}

/-- Comparison at the level of tori. The change of cocharacters is
realized by the torus isomorphism, and the two maps into `M` agree
after conjugation by `y a` for some `a ∈ N`. -/
def IsDiagramTorusTransport (g n : DiagramPinned F K)
    (i : g.pin.toSplitPinning.torus.toGrp ⟶ baseChanged F K M)
    (f : n.group ⟶ M) (e : g.datum.Y ≃ₗ[ℤ] n.datum.Y)
    (N : Subgroup (M.affinePoints (CommAlgCat.of F K))) (y : M.affinePoints (CommAlgCat.of F K)) :
    Prop :=
  ∃ d : g.pin.toSplitPinning.torus ≅ n.pin.toSplitPinning.torus,
    (∀ l : g.datum.Y, l ≫ d.hom = e l) ∧
    ∃ a ∈ N, CommGroupScheme.groupHom d.hom ≫ n.pin.toSplitPinning.inclusion ≫
      (GroupScheme.baseChange (algebraBaseMap F K)).map f =
        i ≫ ((baseChanged F K M).innerIso ((baseChangeCoeffEquiv F K M).symm (y * a))).hom

/-- A single geometric vector controls all rational loci of the
transported toral class, including an empty locus. -/
def DiagramToralTransportStatement : Prop :=
  ∀ {F K : Type} [Field F] [CharZero F] [Field K] [Algebra F K] [IsAlgClosure F K]
    {M : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom M.X.hom]
    (g : DiagramPinned F K) (i : g.pin.toSplitPinning.torus.toGrp ⟶ baseChanged F K M)
    (x : K ⊗[ℤ] g.datum.Y),
    ∃ Z₀, diagramTorusImages g i (diagramToralPoint g.datum K x) = {Z₀} ∧
      ∀ (n : DiagramPinned F K) (f : n.group ⟶ M) (e : g.datum.Y ≃ₗ[ℤ] n.datum.Y) N y,
        IsDiagramTorusTransport g n i f e N y →
        let X := diagramToralPoint n.datum K (e.toLinearMap.baseChange K x)
        let W := diagramTorusImages (M := n.group) n n.pin.toSplitPinning.inclusion X
        W.Nonempty ∧
        (∀ Y, Y ∈ stableToralClass n.pin X ↔ ∃ w ∈ W, ∃ r : Lie.AffinePoints n.group K,
          adjoint n.group K r (lieKernelMapLinear n.group (Algebra.ofId F K) Y) = w) ∧
        ∀ w ∈ W, ∃ a ∈ N, adjoint M K a Z₀ = adjoint M K y⁻¹ (Lie.targetMapLinear f K w)

end Langlands.Endoscopy.Weighted
