import Langlands.Stabilization.Geometric.HeightInsertion

/-! # Conjugators in the central height domain -/

noncomputable section

open Langlands.Global Langlands.Global.AdelicGroupPoints
open scoped CategoryTheory.MonObj

set_option autoImplicit false

universe u

namespace Langlands.Stabilization.Geometric

/-- Insertion realizes exactly the adeles supported on the specified places.
With all archimedean places present, central translation puts any conjugator
in the kernel of the height, hence in every central height domain. -/
def HeightConjugacyStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] (G : GlobalKGroup F) (S : Finset (Place F)),
    (∀ (i : G.Index) (g : AdelicGroupPoints F (G.component i).G),
      g ∈ (G.insertComponent S i).range ↔ ∀ v ∉ S, atPlace F (G.component i).G v g = 1) ∧
    ((∀ w : NumberField.InfinitePlace F, Sum.inl w ∈ S) →
      (∀ (i : G.Index) (g : G.ComponentPoints S (G.indices S i)),
        ∃ c ∈ Subgroup.center (G.ComponentPoints S (G.indices S i)),
          G.height S i (c⁻¹ * g) = 1) ∧
      ∀ (Z : GlobalCentralTorus G) (j : G.Indices S) (g : G.ComponentPoints S j),
        ∃ h : Z.domain S j, MulAut.conj h.val = MulAut.conj g)

end Langlands.Stabilization.Geometric
