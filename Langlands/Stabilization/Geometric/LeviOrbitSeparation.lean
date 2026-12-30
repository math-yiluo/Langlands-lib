import Langlands.Stabilization.Geometric.LeviRegularConjugacy
import Langlands.Stabilization.Geometric.LeviStableImage

/-! # Separation of ordinary orbits in a regular stable Levi class -/

noncomputable section
open Langlands.Global
open scoped Classical
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u
namespace Langlands.Stabilization.Geometric

/-- Ordinary orbits do not merge in the image of one stable class when the
ambient image is strongly regular modulo the central torus. -/
def LeviOrbitSeparationStatement : Prop :=
  LeviRegularConjugacyStatement.{u} → LeviStableImageStatement.{u} →
  ∀ {F : Type u} [Field F] [NumberField F] {M G : GlobalKGroup F}
    (m : GlobalLeviEmbedding M G) {Z : GlobalCentralTorus G} {W : GlobalCentralTorus M}
    (_ : m.Center Z W) {V : Finset (Place F)},
    (∀ x y : M.Points V, W.StableRelated x y → Z.RegularModTorus (m.pointImage x) →
      m.pointImage x ∈ Z.fullOrbit (m.pointImage y) → x ∈ W.fullOrbit y) ∧
    ((∀ w : InfinitePlace F, Sum.inl w ∈ V) →
    ∀ {χ : W.Character} {ζ : Z.Character} (δ : χ.RegularStableClass V) (ε : ζ.RegularStableClass V),
      (∃ (b : ↥δ.orbits) (x : M.Points V), x ∈ b.val.val ∧
        ∃ d : ↥ε.orbits, m.pointImage x ∈ d.val.val) →
      ∃! φ : ↥δ.orbits ↪ ↥ε.orbits, ∀ (b : ↥δ.orbits) (x : M.Points V),
        x ∈ b.val.val → m.pointImage x ∈ (φ b).val.val)

end Langlands.Stabilization.Geometric
