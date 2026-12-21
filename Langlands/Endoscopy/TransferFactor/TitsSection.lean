import Langlands.GroupScheme.MatrixRepresentation.TorusEquivariantAdditive
import Langlands.GroupScheme.Rational.PolynomialNormTangent
import Langlands.GroupScheme.Reductive.Pinning
import Langlands.GroupScheme.Torus.Maximal

/-! # Root homomorphisms and the Tits section of a pinning

For a split pinning `(T, B, {X_α})` of a connected reductive group `G` over a field `k`, the root
homomorphisms `x_α : G_a → G` normalized by the simple root vectors `X_α`, the Tits elements
`n(s_α) = x_α(1) x_{-α}(-1) x_α(1)`, and the Tits section `n(w)` of the Weyl group
(Langlands–Shelstad §2.1).
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.TransferFactor

universe u

variable {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]

/-- The additive group `G_a` over `k`. -/
abbrev AdditiveGroup (k : Type u) [Field k] : GroupScheme (Spec (CommRingCat.of k)) :=
  VectorGroup.groupScheme (CommRingCat.of k) 1

/-- The `k`-point `x(c)` of `G` for a homomorphism `x : G_a → G` and `c ∈ k`. -/
def rootPoint (x : AdditiveGroup k ⟶ G) (c : k) : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ G.X :=
  VectorGroup.scalarPoint (CommRingCat.of k) (Over.mk (𝟙 _))
      ((Scheme.ΓSpecIso (CommRingCat.of k)).inv c) ≫ x.hom.hom

/-- `x : G_a → G` is the root homomorphism normalized by `X ∈ Lie(G)`: it is equivariant for the
torus `T` through the character `α` (`t x(c) t⁻¹ = x(α(t) c)`), and its differential sends the
unit tangent vector of `G_a` to `X`. -/
def IsNormalizedRootHom {T : CommGroupScheme (Spec (CommRingCat.of k))} (i : T.toGrp ⟶ G)
    (α : characterLattice T) (X : G.lieKernel k) (x : AdditiveGroup k ⟶ G) : Prop :=
  VectorGroup.IsTorusEquivariant i x α ∧
    (PolynomialPoint.vectorTangent (k := k) (A := k) (fun _ => 1)).val ≫ x.hom.hom = X.val

/-- The simple root vector `X_a` of a split pinning, as a point of the Lie algebra. -/
def pinnedRootVector (p : SplitPinning G) (a : p.base.support) : G.lieKernel k :=
  Additive.toMul (p.pinning.trivialization a 1).val

/-- `n` is the Tits element `n(s_a) = x_a(1) x_{-a}(-1) x_a(1)` of a simple root `a` of a split
pinning (Langlands–Shelstad §2.1). Here `x_a` is the root homomorphism normalized by `X_a`, and
`x_{-a}` is a `T`-equivariant homomorphism for `-a` such that the product normalizes `T`. This
last condition fixes the normalization of `x_{-a}`; for `SL₂` it says
`x_{-a}(c) = [[1, 0], [c, 1]]` when `x_a(c) = [[1, c], [0, 1]]`. -/
def IsSimpleTitsElement (p : SplitPinning G) (a : p.base.support)
    (n : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ G.X) : Prop :=
  ∃ x y : AdditiveGroup k ⟶ G,
    IsNormalizedRootHom p.inclusion (p.rootDatum.root a) (pinnedRootVector p a) x ∧
    VectorGroup.IsTorusEquivariant p.inclusion y (-p.rootDatum.root a) ∧
    n = rootPoint x 1 * rootPoint y (-1) * rootPoint x 1 ∧
    ∃ σ : p.torus ≅ p.torus, IsNormalizingPoint p.inclusion n σ

/-- The simple reflection of a simple root, as an element of the Weyl group. -/
def simpleReflection (p : SplitPinning G) (a : p.base.support) :
    p.rootDatum.weylGroup :=
  ⟨RootPairing.Equiv.reflection p.rootDatum a, RootPairing.reflection_mem_weylGroup _ _⟩

/-- `n` is the Tits representative `n(w)` of `w` in the Weyl group: the product
`n(s_{a_1}) ⋯ n(s_{a_r})` of simple Tits elements over a reduced word `w = s_{a_1} ⋯ s_{a_r}`
(Langlands–Shelstad §2.1; by a theorem of Tits it does not depend on the reduced word, and
this file does not prove that). -/
def IsTitsElement (p : SplitPinning G) (w : p.rootDatum.weylGroup)
    (n : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ G.X) : Prop :=
  ∃ (l : List p.base.support) (ns : List (Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ G.X)),
    (l.map (simpleReflection p)).prod = w ∧
    (∀ l' : List p.base.support, (l'.map (simpleReflection p)).prod = w → l.length ≤ l'.length) ∧
    List.Forall₂ (IsSimpleTitsElement p) l ns ∧ n = ns.prod

end Langlands.Endoscopy.TransferFactor
