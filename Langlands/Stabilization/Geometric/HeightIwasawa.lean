import Langlands.Stabilization.Geometric.UnipotentRadicalSupport
import Langlands.Stabilization.Geometric.LeviOrbitProduct
import Langlands.Global.AdelicIwasawaHeight

/-! # Iwasawa decomposition on a central height domain -/

noncomputable section

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme Langlands.Global
open Langlands.Global.AdelicGroupPoints
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u

namespace Langlands.Stabilization.Geometric

open Langlands.TraceFormula.Ordinary.RationalTest OrbitalLift

attribute [local instance] Component.pointTopology component_group component_hausdorff
  component_locallyCompact place_secondCountable place_locallyCompact component_secondCountable

/-- The product of the local projections of an adelic subgroup. -/
def GlobalKGroup.productOfProjections {F : Type u} [Field F] [NumberField F]
    (G : GlobalKGroup F) (V : Finset (Place F)) (i : G.Index)
    (K : Subgroup (AdelicGroupPoints F (G.component i).G)) :
    Subgroup (G.ComponentPoints V (G.indices V i)) :=
  Subgroup.pi Set.univ (fun v : V => K.map ((G.localization v.val).component i).atPlace)

/-- Projecting any adelic Iwasawa compact to the chosen places and taking the
product yields compact right factors for the restricted parabolic. -/
def HeightIwasawaStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] {G : GlobalKGroup F}
    (Z : GlobalCentralTorus G) (V : Finset (Place F)),
    (∀ w : NumberField.InfinitePlace F, Sum.inl w ∈ V) → ∀ (i : G.Index)
    (D : GroupScheme (Spec (CommRingCat.of F))) (p : D ⟶ (G.component i).G),
    IsParabolicSubgroup p →
    let H := Z.domain V (G.indices V i)
    (∃ K, IsIwasawaCompact p K) ∧
    ∀ (K : Subgroup (AdelicGroupPoints F (G.component i).G)), IsIwasawaCompact p K →
      let T := G.productOfProjections V i K
      T ≤ H ∧ IsCompact (T.subgroupOf H : Set H) ∧
      ∀ (P : Subgroup H), (∀ x : H, x ∈ P ↔ x.val ∈ Set.range (G.coefficientImage V i p)) →
        ∀ g : H, ∃ a : P, ∃ k : H, k ∈ T.subgroupOf H ∧ (a : H) * k = g

end Langlands.Stabilization.Geometric
