import Langlands.Stabilization.Geometric.LeviStableImage
import Langlands.Stabilization.Geometric.FrameHeights

/-! # Local factors of the injection of ordinary Levi orbits -/

noncomputable section
open Langlands.Global
open scoped Classical
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u
namespace Langlands.Stabilization.Geometric
open RegularOrbit

/-- The injection determined by the images of all lifts is the product of
local injections. Surjectivity can be checked by counting the distinct
ordinary projections at each place. -/
def LeviOrbitFactorsStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] {M G : GlobalKGroup F}
    (m : GlobalLeviEmbedding M G) {W : GlobalCentralTorus M} {Z : GlobalCentralTorus G}
    {V : Finset (Place F)}, (∀ w : InfinitePlace F, Sum.inl w ∈ V) →
    ∀ {χ : W.Character} {ζ : Z.Character} (δ : χ.RegularStableClass V) (ε : ζ.RegularStableClass V)
      (φ : ↥δ.orbits ↪ ↥ε.orbits),
      (∀ (b : ↥δ.orbits) (x : M.Points V), x ∈ b.val.val → m.pointImage x ∈ (φ b).val.val) →
      (∃! ψ : ∀ w : V, ↥(factors δ w) ↪ ↥(factors ε w),
        ∀ b w, project ε (φ b) w = ψ w (project δ b w)) ∧
      (∀ w : V, (factors δ w).card ≤ (factors ε w).card) ∧
      (Function.Surjective φ ↔ ∀ w : V, (factors δ w).card = (factors ε w).card)

end Langlands.Stabilization.Geometric
