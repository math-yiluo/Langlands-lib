import Langlands.Stabilization.Geometric.Descent.CentralTranslation
import Langlands.Stabilization.Geometric.Descent.UnipotentBlocks

/-! # The rational fibre over the identity semisimple class -/

noncomputable section

open Langlands.GroupScheme Langlands.Global

set_option autoImplicit false

universe u

namespace Langlands.Stabilization.Geometric

/-- Detect the common central torus on a rational representative using a nonempty
set of places. All local lifts of the representative come from the unique rational
lift. The rational translation stabilizer of its conjugacy class is trivial. -/
def RationalTorusFibreStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] {G : GlobalKGroup F}
    {Z : GlobalCentralTorus G} {ζ : Z.Character} {S : Finset (Place F)},
    S.Nonempty → ∀ (i : G.Index) (s : (G.component i).points) (c : ζ.SS S),
    (⟨G.indices S i, G.rationalAt S i s⟩ : G.Points S) ∈ c.val →
    (Z.IsIdentityClass (Z.domain S) c.val ↔
      ∃! z, rationalPoints.map (Z.embed i) z = s) ∧
    (∀ t, Z.embedAt S (G.indices S i) t = G.rationalAt S i s →
      ∃ z, rationalPoints.map (Z.embed i) z = s ∧ Z.rationalAt S z = t) ∧
    (Z.IsIdentityClass (Z.domain S) c.val → Descent.classStabilizer (Z.central i) s = ⊥)

end Langlands.Stabilization.Geometric
