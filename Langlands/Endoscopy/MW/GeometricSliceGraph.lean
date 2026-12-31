import Langlands.Endoscopy.MW.RegularTorusGraph

/-! # The torus graph on small semisimple slices -/

noncomputable section
open CategoryTheory AlgebraicGeometry Filter Topology Langlands.GroupScheme
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.MW
open SimultaneousTransfer SpaceNorm Langlands.AlgebraicGeometry.PointTopology
universe u

/-- At fixed base points, sufficiently small centralizer multipliers producing
regular related elements belong to the torus graph of every such realization. -/
def GeometricSliceGraphStatement : Prop :=
  ∀ {k : Type u} [NormedField k] [CharZero k] [IsAlgClosed k]
    {G H : GroupScheme (Spec (CommRingCat.of k))}
    [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    [IsAffineHom H.X.hom] [IsAffine H.X.left] [LocallyOfFiniteType H.X.hom]
    {α : G ≅ G} {β : H ≅ H} (N : NormChart α β), N.WeylCompatibility →
    (∃ n : ℕ, 0 < n ∧ ∃ r : rationalPoints G,
      (fun a : G ≅ G => a ≪≫ α)^[n] (Iso.refl G) = G.innerIso r) →
    ∀ (p : rationalPoints G) (b : rationalPoints H),
    let : TopologicalSpace (rationalPoints G) := rationalPointTopology k G.X
    let : TopologicalSpace (rationalPoints H) := rationalPointTopology k H.X
    ∃ U ∈ 𝓝 (1 : rationalPoints G), ∃ V ∈ 𝓝 (1 : rationalPoints H), ∀ z ∈ U, ∀ v ∈ V,
      z ∈ (rationalTwist α).centralizer (z * p) → v ∈ (rationalTwist β).centralizer (v * b) →
      Nonempty (RegularModel α (z * p)) →
      ∀ t x y, (rationalTwist α).conj x (N.sourceT t * N.e) = z * p →
        (rationalTwist β).conj y (N.targetT (N.ξPoints t) * N.e') = v * b →
        TorusGraph N x y z v

end Langlands.Endoscopy.MW
