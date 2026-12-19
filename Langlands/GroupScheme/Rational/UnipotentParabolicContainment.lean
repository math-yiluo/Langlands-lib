import Langlands.GroupScheme.Rational.RootSignParabolicLie
import Langlands.GroupScheme.Dynamic.ConnectedProof

/-! # Containment of a dynamic unipotent subgroup in a dynamic parabolic, by root signs

For cocharacters `τ` and `ν` of a split torus in a smooth connected affine group, `U(τ)` lies in
`P(ν)` as soon as every relative root that is nonnegative on `τ` is nonnegative on `ν`. -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.GroupScheme.RelativeRoot

/-- **`U(τ) ≤ P(ν)` from root signs.** Let `G` be a smooth connected affine group scheme over a
field `k`, `i : S ⟶ G` a homomorphism from a split torus and `τ`, `ν` cocharacters of `S`. If
every relative root `α` of `i` with `⟨α, τ⟩ ≥ 0` satisfies `⟨α, ν⟩ ≥ 0`, then the dynamic
unipotent subgroup of `τ` is contained in the dynamic parabolic of `ν`. -/
theorem unipotent_le_parabolic_of_nonnegative_rootSupport {k : Type u} [Field k]
    {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom] [Smooth G.X.hom] [ConnectedSpace G.X.left]
    {S : CommGroupScheme (Spec (CommRingCat.of k))} (hS : IsSplitTorus S.toGrp)
    (i : S.toGrp ⟶ G) (τ ν : cocharacterLattice S)
    (h : ∀ α ∈ relativeRoots i, 0 ≤ latticePairing S α τ → 0 ≤ latticePairing S α ν) :
    Dynamic.unipotent (CommGroupScheme.groupHom τ ≫ i) ≤
      Dynamic.parabolic (CommGroupScheme.groupHom ν ≫ i) :=
  le_trans (Dynamic.unipotent_le_parabolic (CommGroupScheme.groupHom τ ≫ i))
    ((parabolic_le_iff_nonnegative_rootSupport dynamicConnected hS i τ ν).mpr h)

end Langlands.GroupScheme.RelativeRoot
