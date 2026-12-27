import Langlands.GroupScheme.AffineWeilRestrictionTopology
import Langlands.GroupScheme.AffineWeilRestrictionMaps
import Langlands.GroupScheme.Torus.BaseChange

/-! # Restriction of a geometrically split torus projection -/

noncomputable section

namespace Langlands.Stabilization.Local.Weighted.Expansions

open CategoryTheory _root_.AlgebraicGeometry GroupScheme
open scoped CategoryTheory.MonObj

universe u

/-- Restriction preserves the two tori, the torus kernel, and geometric
splitting. At the ground field the restricted map is the original map
under the canonical tensor-unit comparison. -/
def WeilProjectionStatement : Prop :=
  ∀ (k K : Type u) [Field k] [Field K] [Algebra k K] [FiniteDimensional k K]
    [Algebra.IsSeparable k K] {G H : GroupScheme (Spec (CommRingCat.of K))}
    [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    [IsAffine H.X.left] [LocallyOfFiniteType H.X.hom] (q : G ⟶ H),
    IsTorus G → IsTorus H → IsTorus (GroupScheme.kernel q) →
    let b := Spec.map (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K)))
    (∀ U : Over (Spec (CommRingCat.of (AlgebraicClosure K))), Function.Surjective
      (fun x : U ⟶ ((GroupScheme.baseChange b).obj G).X =>
        x ≫ ((GroupScheme.baseChange b).map q).hom.hom)) →
    let X := AffineWeil.groupScheme k K G
    let Y := AffineWeil.groupScheme k K H
    let π := AffineWeil.map k K q
    let c := Spec.map (CommRingCat.ofHom (algebraMap k (AlgebraicClosure k)))
    IsTorus X ∧ IsTorus Y ∧ IsTorus (GroupScheme.kernel π) ∧
      (∃ s : (GroupScheme.baseChange c).obj Y ⟶ (GroupScheme.baseChange c).obj X,
        s ≫ (GroupScheme.baseChange c).map π = 𝟙 _) ∧
      ∀ x : X.affinePoints (CommAlgCat.of (CommRingCat.of k) k),
        AffineWeil.basePointsEquiv k K H (x ≫ π.hom.hom) =
          AffineWeil.basePointsEquiv k K G x ≫ q.hom.hom

end Langlands.Stabilization.Local.Weighted.Expansions

#check Langlands.Stabilization.Local.Weighted.Expansions.WeilProjectionStatement
