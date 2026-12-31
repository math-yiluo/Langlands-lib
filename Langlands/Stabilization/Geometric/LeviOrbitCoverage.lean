import Langlands.Stabilization.Geometric.LeviIndexCoverage
import Langlands.Stabilization.Geometric.LeviFrameCoverage
import Langlands.Stabilization.Geometric.LeviOrbitFactors
import Langlands.Stabilization.Geometric.RegularProjectionFibre

/-! # Surjectivity on ordinary orbits in a regular stable class -/

noncomputable section
open Langlands.Global
open scoped Classical
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u
namespace Langlands.Stabilization.Geometric
open RegularOrbit

/-- Every ordinary target orbit can be reached from a lift geometrically
conjugate at all places to any given source lift, before central shifts. -/
def LeviOrbitCoverageStatement : Prop :=
  LeviCosetDescentStatement.{u} → LeviGaloisCosetStatement.{u} →
  LeviRegularConjugacyStatement.{u} → FrameInnerChangeStatement.{u} →
  LeviIndexCoverageStatement.{u} → LeviFrameCoverageStatement.{u} →
  LeviOrbitFactorsStatement.{u} →
  ∀ {F : Type u} [Field F] [NumberField F] {M G : GlobalKGroup F}
    (m : GlobalLeviEmbedding M G) {W : GlobalCentralTorus M} {Z : GlobalCentralTorus G}
    {V : Finset (Place F)}, (∀ w : InfinitePlace F, Sum.inl w ∈ V) →
    ∀ {χ : W.Character} {ζ : Z.Character} (δ : χ.RegularStableClass V) (ε : ζ.RegularStableClass V)
      (φ : ↥δ.orbits ↪ ↥ε.orbits),
      (∀ (b : ↥δ.orbits) (x : M.Points V), x ∈ b.val.val → m.pointImage x ∈ (φ b).val.val) →
      (∀ (a : ↥δ.orbits) (X : M.Points V), X ∈ a.val.val → ∀ d : ↥ε.orbits,
        ∃ (b : ↥δ.orbits) (z : M.Points V), z ∈ b.val.val ∧ φ b = d ∧
          ∀ v : V, GeometricAt (M := M) v (atPlace v X) (atPlace v z)) ∧
      Function.Surjective φ ∧ ∀ v : V, (factors δ v).card = (factors ε v).card

end Langlands.Stabilization.Geometric
