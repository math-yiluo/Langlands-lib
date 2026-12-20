import Langlands.Endoscopy.Weighted.DescentLeviTransport
import Langlands.Endoscopy.Weighted.DiagramToralTransport

/-! # Rational classes of a diagram's toral class, transported into the Levi

Waldspurger, *À propos du lemme fondamental pondéré tordu*, §5.4, p. 152,
with §§5.2–5.3: the stable Lie class attached to a diagram at the centralizer
`n` (for `n` the connected centralizer `M_{yηy⁻¹}`) is carried by the
differential of `f : n ⟶ M` bijectively onto the rational class
`transportedClass (N · Z₀) y`, where `Z₀` is the toral Lie vector of the
diagram's torus map into `M`. -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme GaloisPointComparison
open scoped GeometricLie CategoryTheory.MonObj TensorProduct

/-- W4 §5.4, p. 152. `K` is an algebraic closure of the characteristic-zero
field `F` and `M` an affine group scheme of finite type over `F`. The diagram
`g` with torus map `i` into `M` and toral coordinates `x` determines the
geometric Lie vector `Z₀` of `M`. A diagram `n` with closed subgroup
`f : n.group ⟶ M` whose geometric points are `y N y⁻¹` is related to `g` by a
torus transport `e` (`IsDiagramTorusTransport`). `S` represents the
`n.group(F)`-classes in the stable toral class `V` of `n` at the transported
coordinates; `V` may be empty.

Then the transport is a bijection from `V` onto the rational class
`transportedClass (N · Z₀) y`, it intertwines the adjoint action of
`n.group(F)` with conjugation by its image in `M(F)`, this image is the group
`rationalConjugate j N y`, and the image of `S` represents the classes of that
group in `transportedClass (N · Z₀) y`. -/
def DiagramDescentTransportStatement : Prop :=
  ∀ {F K : Type} [Field F] [CharZero F] [Field K] [Algebra F K] [IsAlgClosure F K]
    {M : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom M.X.hom] [LocallyOfFiniteType M.X.hom]
    (g : DiagramPinned F K) (i : g.pin.toSplitPinning.torus.toGrp ⟶ baseChanged F K M)
    (x : K ⊗[ℤ] g.datum.Y) (Z₀ : Additive (lieKernel M K))
    (n : DiagramPinned F K)
    (f : n.group ⟶ M) (e : g.datum.Y ≃ₗ[ℤ] n.datum.Y)
    (N : Subgroup (GeometricLie.Points K M)) (y : GeometricLie.Points K M)
    (S : Set (Additive (lieKernel n.group F))),
    Z₀ ∈ diagramTorusImages g i (diagramToralPoint g.datum K x) →
    IsDiagramTorusTransport g n i f e N y →
    IsClosedSubgroup f →
    (n.group.affinePointsTarget f (CommAlgCat.of F K)).range =
      N.map (MulAut.conj y).toMonoidHom →
    let V := stableToralClass n.pin (diagramToralPoint n.datum K (e.toLinearMap.baseChange K x))
    S ⊆ V →
    (∀ Y ∈ V, ∃ Y' ∈ S, ∃ r : Lie.AffinePoints n.group F, adjoint n.group F r Y' = Y) →
    (∀ Y ∈ S, ∀ Y' ∈ S, ∀ r : Lie.AffinePoints n.group F, adjoint n.group F r Y = Y' →
      Y = Y') →
    let j := GaloisPoint.extend F K M
    let C := transportedClass (K ≃ₐ[F] K) {Z | ∃ a ∈ N, a • Z₀ = Z} y
    let T := leviLieTransport K f '' S
    Set.BijOn (leviLieTransport K f) V C ∧
      (∀ (r : Lie.AffinePoints n.group F) (Y : Additive (lieKernel n.group F)),
        leviLieTransport K f (adjoint n.group F r Y) =
          j (n.group.affinePointsTarget f (CommAlgCat.of F F) r) • leviLieTransport K f Y) ∧
      rationalConjugate j N y = (n.group.affinePointsTarget f (CommAlgCat.of F F)).range.map j ∧
      T ⊆ C ∧
      (∀ Z ∈ C, ∃ Z' ∈ T, ∃ a ∈ rationalConjugate j N y, a • Z' = Z) ∧
      ∀ Z ∈ T, ∀ Z' ∈ T, ∀ a ∈ rationalConjugate j N y, a • Z = Z' → Z = Z'

end Langlands.Endoscopy.Weighted
