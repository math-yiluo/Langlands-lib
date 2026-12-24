import Langlands.Ngo.Local.SpringerSchemeQuotient
import Langlands.Ngo.Counting.LatticeOrbit

/-! # Comparing the finite-field and geometric Springer orbits -/

universe u v

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open Langlands.GroupScheme Langlands.GroupScheme.Loop Langlands.Ngo.Counting

namespace Langlands.Ngo.Local

set_option maxHeartbeats 2000000 in
/-- A finite-field model of the reduced Springer fibre with the same geometric
lattice orbits admits a proper scheme quotient. Orbit comparison is required
only on points over the algebraic closure. -/
def SpringerLatticeDescentStatement : Prop :=
  ∀ {k K : Type u} [Field k] [Finite k] [Field K] [Algebra k K]
    [Algebra.IsAlgebraic k K] [IsAlgClosed K]
    {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
    {p : SplitPinning G} {b : SchemeAction G (Lie.vectorScheme G)}
    {χ : Lie.vectorScheme G ⟶ toralBase k p.rootDatum}
    {ε : toralBase k p.rootDatum ⟶ Lie.vectorScheme G}
    (c : SpringerComparison p b χ ε), GoodCharacteristic k p.base →
    ∀ a : DiscParameter K p, GenericRegular p a →
    let A := CommAlgCat.of K K
    let T := (algSpec (CommRingCat.of K)).obj (op A)
    let f := Spec.algebraMap k K
    let H := c.picard a ⋙ forget CommGrpCat
    ∀ (P : IndSchemePresentation H) (M : IndSchemePresentation (affineSpringer p b ε a).toFunctor),
      P.FiniteType → M.Projective →
      ∀ (Λ : Type u) [CommGroup Λ] [Group.FG Λ] [IsMulTorsionFree Λ]
        (l : Λ →* (c.picard a).obj A), c.IsComponentLift a l P →
        ∀ (R : M.Reduction) {F : CommAlgCat.{u} k ⥤ Type v}
          (N : IndSchemePresentation (k := CommRingCat.of k) F), N.Projective →
          ∀ (U : N.Reduction) (J : CommGroupScheme (Spec (CommRingCat.of k)))
            [LocallyOfFiniteType J.X.hom] (L : DiscreteSubgroup k J)
            (α : SchemeAction J.toGrp U.X), HasQuasiCompactGeometricStabilizers k J α →
            ∀ e : (Over.pullback f).obj U.X ≅ R.X,
              let z := fun x : (Over.map f).obj T ⟶ U.X =>
                R.points A ((Over.mapPullbackAdj f).homEquiv T U.X x ≫ e.hom)
              (∀ x y : (Over.map f).obj T ⟶ U.X,
                (∃ d, (α.restrict L.incl).act d x = y) ↔
                ∃ i : Λ, ((c.action a).action A).smul (l i) (z x) = z y) →
              ∃ (Q : Over (Spec (CommRingCat.of k))) (ρ : U.X ⟶ Q),
                IsReduced Q.left ∧ IsProper Q.hom ∧
                Langlands.AlgebraicGeometry.PointTopology.HasFiniteAffineNeighborhoods Q.left ∧
                IsOrbitQuotient L α ρ ∧ Etale ρ.left ∧ Surjective ρ.left ∧
                ∃ (Z : Over (Spec (CommRingCat.of k))) (j : Z ⟶ U.X),
                  IsReduced Z.left ∧ IsProjectiveMorphism Z.hom ∧ IsClosedImmersion j.left ∧
                  IsFinite (j ≫ ρ).left ∧ Surjective (j ≫ ρ).left

end Langlands.Ngo.Local
