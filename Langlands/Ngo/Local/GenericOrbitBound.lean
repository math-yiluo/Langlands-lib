import Langlands.Ngo.Local.SpringerTruncationCriterion
import Langlands.GroupScheme.Torus.LatticeGalois

/-! # Bounded Springer translates from the orbit on the generic fibre -/

universe u

open CategoryTheory AlgebraicGeometry
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Langlands.GroupScheme.Loop

/-- On the puncture, every point in the invariant fibre of the reference
section is a translate of it locally for the smooth topology. -/
def SpringerDatum.GenericLocalOrbit {K : Type u} [Field K]
    {G : GroupScheme (Spec (CommRingCat.of (PowerSeries K)))}
    (D : SpringerDatum (k := CommRingCat.of K) G)
    {C : Over (Spec (CommRingCat.of (PowerSeries K)))} (χ : D.V ⟶ C) : Prop :=
  letI : ModObj G.X D.V := D.action
  ∀ (W : Over (Spec (CommRingCat.of (PowerSeries K))))
    (u : W.left ⟶ Spec (CommRingCat.of (LaurentSeries K))),
    u ≫ algebraBaseMap (PowerSeries K) (LaurentSeries K) = W.hom →
    ∀ z : W ⟶ D.V, z ≫ χ = toUnit W ≫ D.gamma ≫ χ →
    ∃ (U : Over (Spec (CommRingCat.of (PowerSeries K)))) (p : U ⟶ W),
      Smooth p.left ∧ Surjective p.left ∧ ∃ g : U ⟶ G.X, g • (toUnit U ≫ D.gamma) = p ≫ z

/-- A torus stabilizer on the puncture and smooth local transitivity there
suffice for bounded translates of integral inverse orbits. -/
def GenericOrbitBoundStatement : Prop :=
  ∀ {K : Type u} [Field K] {G J : GroupScheme (Spec (CommRingCat.of (PowerSeries K)))}
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom] [IsAffineHom J.X.hom]
    {D : SpringerDatum (k := CommRingCat.of K) G} [IsAffine D.V.left]
    {C : Over (Spec (CommRingCat.of (PowerSeries K)))} [IsAffine C.left]
    {χ : D.V ⟶ C} (s : D.CentralizerFamily J χ),
    @FppfTorsor.IsOrbitStabilizer _ _ _ _ D.action s.hom D.gamma →
    IsTorus ((baseChange (algebraBaseMap (PowerSeries K) (LaurentSeries K))).obj J) →
    D.GenericLocalOrbit χ → s.HasBoundedTranslates

end Langlands.GroupScheme.Loop
