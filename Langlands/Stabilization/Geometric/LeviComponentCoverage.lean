import Langlands.Stabilization.Geometric.LeviRegularCoverage
import Langlands.Stabilization.Geometric.LeviOrbitFactors
import Langlands.Stabilization.Geometric.StableProjectionSpace

/-! # Component criterion for the image of regular Levi induction -/

noncomputable section
open Langlands.Global
open scoped Classical
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u
namespace Langlands.Stabilization.Geometric
open RegularOrbit

/-- Coverage depends only on which local components occur in the two stable
classes. At each place separately this also detects equality of counts. -/
def LeviComponentCoverageStatement : Prop :=
  LeviCosetDescentStatement.{u} → LeviRegularConjugacyStatement.{u} →
  LeviRegularCoverageStatement.{u} → LeviOrbitFactorsStatement.{u} →
  ∀ {F : Type u} [Field F] [NumberField F] {M G : GlobalKGroup F}
    (m : GlobalLeviEmbedding M G) {W : GlobalCentralTorus M} {Z : GlobalCentralTorus G}
    {V : Finset (Place F)}, (∀ w : InfinitePlace F, Sum.inl w ∈ V) →
    ∀ {χ : W.Character} {ζ : Z.Character} (δ : χ.RegularStableClass V) (ε : ζ.RegularStableClass V)
      (φ : ↥δ.orbits ↪ ↥ε.orbits),
      (∀ (b : ↥δ.orbits) (x : M.Points V), x ∈ b.val.val → m.pointImage x ∈ (φ b).val.val) →
      (∀ (d : ↥ε.orbits) (y : G.Points V), y ∈ d.val.val →
        (d ∈ Set.range φ ↔ ∀ v : V, ∃ p : (M.localGroup v.val).toMultipleGroup.points,
          Occurs δ v p ∧ (m.localLevi v.val).index p.1 = y.1 v)) ∧
      (∀ v : V, (factors δ v).card = (factors ε v).card ↔
        ∀ q : (G.localGroup v.val).toMultipleGroup.points, Occurs ε v q →
          ∃ p : (M.localGroup v.val).toMultipleGroup.points,
            Occurs δ v p ∧ (m.localLevi v.val).index p.1 = q.1)

end Langlands.Stabilization.Geometric
