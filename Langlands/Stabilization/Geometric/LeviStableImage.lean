import Langlands.Stabilization.Geometric.LeviComponentEmbedding
import Langlands.Stabilization.Geometric.RegularCentralShifts

/-! # Images of regular stable classes under a Levi embedding -/

noncomputable section
open Langlands.Global Langlands.GroupScheme
open scoped Classical CategoryTheory.MonObj
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u
namespace Langlands.Stabilization.Geometric

/-- Apply the local embeddings on the components selected by a lift. -/
def GlobalLeviEmbedding.pointImage {F : Type u} [Field F] [NumberField F]
    {M G : GlobalKGroup F} (m : GlobalLeviEmbedding M G) {V : Finset (Place F)}
    (x : M.Points V) : G.Points V :=
  ⟨fun v => (m.localLevi v.val).index (x.1 v),
    fun v => rationalPoints.map ((m.localLevi v.val).map (x.1 v)) (x.2 v)⟩

/-- If one lift maps into a given regular stable class, all lifts map into it
and the induced map on ordinary classes is well defined and unique. -/
def LeviStableImageStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] {M G : GlobalKGroup F}
    (m : GlobalLeviEmbedding M G) {Z : GlobalCentralTorus G} {W : GlobalCentralTorus M}
    (_ : m.Center Z W) {V : Finset (Place F)} (_ : ∀ w : InfinitePlace F, Sum.inl w ∈ V),
    (∀ (i : M.Index) (x : M.ComponentPoints V (M.indices V i)),
      m.pointImage (⟨M.indices V i, x⟩ : M.Points V) =
        ⟨G.indices V (m.index i), m.componentMap V i x⟩) ∧
    (∀ x y : M.Points V, W.StableRelated x y → Z.StableRelated (m.pointImage x) (m.pointImage y)) ∧
    ∀ {χ : W.Character} {ζ : Z.Character} (δ : χ.RegularStableClass V) (ε : ζ.RegularStableClass V),
      (∃ (b : ↥δ.orbits) (x : M.Points V), x ∈ b.val.val ∧
        ∃ d : ↥ε.orbits, m.pointImage x ∈ d.val.val) →
      ∃! φ : ↥δ.orbits → ↥ε.orbits, ∀ (b : ↥δ.orbits) (x : M.Points V),
        x ∈ b.val.val → m.pointImage x ∈ (φ b).val.val

end Langlands.Stabilization.Geometric
