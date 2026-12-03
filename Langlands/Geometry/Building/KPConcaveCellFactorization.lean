import Langlands.Geometry.Building.TameDescent.MoyPrasadDescent
import Langlands.Geometry.Building.FilteredRootProducts
import Langlands.GroupScheme.Rational.RootProductStatement

/-!
# Concave Moy–Prasad groups meet the depth-zero open cell in factors

For a nonnegative real concave function `g` and a point `x`, an element of `G(K)_{x,g}` that
is an ordered product of depth-zero factors (negative root groups, the depth-zero torus
image, positive root groups) has all its factors at depth `g`. This is the point form of the
statement, in the proof of Kaletha–Prasad Theorem 8.5.2, that the open cell of the model of
`G(K)_{x,g}` is the preimage of the open cell of the depth-zero model.
-/

universe u

open AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel
open Langlands.GroupScheme Langlands.LocalGalois.Separable

namespace Langlands.Geometry.Building

/-- Let `g` be a real function, concave on `Φ ∪ {0}` and nonnegative on the relative roots,
let `ν` be a generic cocharacter, and let `aneg`, `apos` enumerate without repetition the
indivisible roots positive on `-ν`, respectively on `ν`. If the ordered product
`(∏ⱼ uⱼ) t (∏ₖ vₖ)` of elements `uⱼ ∈ U_{aneg j,x,0}`, `t` in the image of `T(K)_0` and
`vₖ ∈ U_{apos k,x,0}` lies in `G(K)_{x,g}`, then every `uⱼ` lies in the block
`U_{aneg j,x,g(aneg j)} U_{2 aneg j,x,g(2 aneg j)}`, `t` lies in the image of `T(K)_{g(0)}`, and
every `vₖ` lies in the block `U_{apos k,x,g(apos k)} U_{2 apos k,x,g(2 apos k)}`. The torus
filtration is the minimal congruent one. -/
def DepthMoyPrasadCellFactorizationStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    (G : GroupScheme (Spec (CommRingCat.of (UnramifiedClosure F))))
    [IsAffineHom G.X.hom]
    (B : MaximalUnramified.BuildingData F G) (hT : IsTorus B.centralizer.Z)
    (x : B.Apartment) (g : characterLattice B.S → ℝ),
    KPApartmentData.IsDepthConcave (i := B.i) (fun b => DepthIndex.ord (g b)) →
    (∀ a ∈ relativeRoots B.i, 0 ≤ g a) →
    ∀ (ν : cocharacterLattice B.S), IsGenericCocharacter B.i ν →
    ∀ (nneg npos : ℕ) (aneg : Fin nneg → relativeRoots B.i)
      (apos : Fin npos → relativeRoots B.i),
      Function.Injective aneg →
      Set.range (fun j => (aneg j : characterLattice B.S)) =
        RelativeRoot.indivisiblePositiveRoots B.i (-ν) →
      Function.Injective apos →
      Set.range (fun j => (apos j : characterLattice B.S)) =
        RelativeRoot.indivisiblePositiveRoots B.i ν →
    ∀ (u : Fin nneg → rationalPoints G) (t : rationalPoints G)
      (v : Fin npos → rationalPoints G),
      (∀ j, u j ∈ B.apartment.filtration x (aneg j) 0) →
      t ∈ (B.depthTorusFiltration hT (DepthIndex.ord 0)).map
        (rationalPoints.map B.centralizer.j) →
      (∀ k, v k ∈ B.apartment.filtration x (apos k) 0) →
      (List.ofFn u).prod * t * (List.ofFn v).prod ∈
        B.depthMoyPrasad hT x (fun b => DepthIndex.ord (g b)) →
      (∀ j, u j ∈ B.apartment.filtrationBlock x g (aneg j)) ∧
        t ∈ (B.depthTorusFiltration hT (DepthIndex.ord (g 0))).map
          (rationalPoints.map B.centralizer.j) ∧
        ∀ k, v k ∈ B.apartment.filtrationBlock x g (apos k)

end Langlands.Geometry.Building
