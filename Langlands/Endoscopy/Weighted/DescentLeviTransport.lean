import Langlands.Endoscopy.Weighted.DescentParametrization
import Langlands.Endoscopy.Weighted.GeometricLie
import Langlands.Endoscopy.Weighted.StableToralClass
import Langlands.GroupScheme.ClosedSubgroupMonomorphism

/-! # Transport of a stable Lie class of a centralizer into the Levi

Waldspurger, *À propos du lemme fondamental pondéré tordu*, §5.4, p. 152:
for `y ∈ Y_η` the connected centralizer `M_{yηy⁻¹}` is a closed subgroup
of `M` whose geometric points are `y M_η y⁻¹`, and the set `Ξ[y]` represents
the `M_{yηy⁻¹}(F)`-conjugacy classes in the rational points of the geometric
class `y · O`. This file compares the two descriptions of that set of rational
points: the rational points of a geometric class in the Lie algebra of the
closed subgroup `H`, and the rational vectors `Z` of the Lie algebra of `M`
with `y⁻¹ · Z ∈ N · Z₀`. -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme
open scoped GeometricLie CategoryTheory.MonObj

/-- A rational Lie vector of `H`, sent by the differential of `f : H ⟶ M`
to the rational Lie algebra of `M` and then into its geometric Lie algebra. -/
def leviLieTransport {F : Type} [Field F] (K : Type) [Field K] [Algebra F K]
    {H M : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom H.X.hom] [IsAffineHom M.X.hom]
    (f : H ⟶ M) (Y : Additive (lieKernel H F)) : Additive (lieKernel M K) :=
  lieKernelMapLinear M (Algebra.ofId F K) (Lie.targetMapLinear f F Y)

/-- W4 §5.4, p. 152. `K` is an algebraic closure of the characteristic-zero
field `F`, `M` an affine group scheme of finite type over `F`, and
`f : H ⟶ M` a closed subgroup whose geometric points are `y N y⁻¹` (for `H`
the connected centralizer `M_{yηy⁻¹}`, `N` its conjugate `M_η(K)`). `W` is a
nonempty set of geometric Lie vectors of `H` whose images in the Lie algebra
of `M` lie in the class `y · (N · Z₀)`, for instance the toral vectors with
prescribed character values. `V` is the set of rational Lie vectors of `H` that
are conjugate under `H(K)` to a member of `W`; it may be empty. `S ⊆ V`
represents the `H(F)`-classes in `V`.

Then the transport is a bijection from `V` onto the rational class
`transportedClass (N · Z₀) y`, it intertwines the adjoint action of `H(F)`
with conjugation by the image of `H(F)` in `M(F)`, this image is the group
`rationalConjugate j N y` of rational points of `y N y⁻¹`, and the image of
`S` represents the classes of that group in `transportedClass (N · Z₀) y`. -/
def DescentLeviTransportStatement : Prop :=
  ∀ {F K : Type} [Field F] [CharZero F] [Field K] [Algebra F K] [IsAlgClosure F K]
    {H M : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom H.X.hom] [IsAffine H.X.left] [LocallyOfFiniteType H.X.hom]
    [IsAffineHom M.X.hom] [IsAffine M.X.left] [LocallyOfFiniteType M.X.hom]
    (f : H ⟶ M) (N : Subgroup (GeometricLie.Points K M)) (y : GeometricLie.Points K M)
    (Z₀ : Additive (lieKernel M K)) (W : Set (Additive (lieKernel H K)))
    (V S : Set (Additive (lieKernel H F))),
    IsClosedSubgroup f →
    (H.affinePointsTarget f (CommAlgCat.of F K)).range = N.map (MulAut.conj y).toMonoidHom →
    (∀ Y, Y ∈ V ↔ ∃ w ∈ W, ∃ g : Lie.AffinePoints H K,
      adjoint H K g (lieKernelMapLinear H (Algebra.ofId F K) Y) = w) →
    W.Nonempty →
    (∀ w ∈ W, ∃ n ∈ N, n • Z₀ = y⁻¹ • Lie.targetMapLinear f K w) →
    S ⊆ V →
    (∀ Y ∈ V, ∃ Y' ∈ S, ∃ r : Lie.AffinePoints H F, adjoint H F r Y' = Y) →
    (∀ Y ∈ S, ∀ Y' ∈ S, ∀ r : Lie.AffinePoints H F, adjoint H F r Y = Y' → Y = Y') →
    let j := GaloisPoint.extend F K M
    let C := transportedClass (K ≃ₐ[F] K) {Z | ∃ n ∈ N, n • Z₀ = Z} y
    let T := leviLieTransport K f '' S
    Set.BijOn (leviLieTransport K f) V C ∧
      (∀ (r : Lie.AffinePoints H F) (Y : Additive (lieKernel H F)),
        leviLieTransport K f (adjoint H F r Y) =
          j (H.affinePointsTarget f (CommAlgCat.of F F) r) • leviLieTransport K f Y) ∧
      rationalConjugate j N y = (H.affinePointsTarget f (CommAlgCat.of F F)).range.map j ∧
      T ⊆ C ∧
      (∀ Z ∈ C, ∃ Z' ∈ T, ∃ n ∈ rationalConjugate j N y, n • Z' = Z) ∧
      ∀ Z ∈ T, ∀ Z' ∈ T, ∀ n ∈ rationalConjugate j N y, n • Z = Z' → Z = Z'

end Langlands.Endoscopy.Weighted
