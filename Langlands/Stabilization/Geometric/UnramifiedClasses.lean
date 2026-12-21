import Langlands.Stabilization.Geometric.OrbitalClasses

/-!
# Bounded conjugacy classes modulo the central torus

Let `G` be a global `K`-group over a number field `F` with central induced torus `Z`, and let `W`
be a finite set of places. On each tuple `j` of local components, `G_W` is the product of the
local groups of rational points, with the product of the local point topologies, and `Z_W` acts
through the central embedding. Following J. Arthur, *A stable trace formula I. General
expansions* (2002), §2, p. 31, an element `x` of `G_W` is *bounded modulo `Z_W`* when the
cyclic subgroup it generates in `G_W / Z_W` is relatively compact: its powers lie in a fixed
compact subset of `G_W` up to factors from `Z_W`. The set `K(G_W)` of bounded conjugacy classes
of `G_W / Z_W` is `GlobalCentralTorus.BoundedClasses`. For finite sets `V ⊆ S` of places,
Arthur's set `K(G^V_S)` of bounded classes of `G^V_S / Z^V_S` is the case `W = S \ V`
(`GlobalCentralTorus.unramifiedClasses`).

Classes are taken on each tuple of components separately, as for conjugacy classes in a `K`-group.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme Langlands.Global
open scoped CategoryTheory.MonObj

universe u

namespace Langlands.Stabilization.Geometric

variable {F : Type u} [Field F] [NumberField F] {G : GlobalKGroup F}

namespace GlobalKGroup

/-- The product of the local point topologies on `G_W` for one tuple `j` of local components. -/
@[instance_reducible]
def componentPointTopology (G : GlobalKGroup F) (W : Finset (Place F)) (j : G.Indices W) :
    TopologicalSpace (G.ComponentPoints W j) :=
  @Pi.topologicalSpace W (fun v => ((G.localGroup v.val).component (j v)).points)
    (fun v => ((G.localGroup v.val).component (j v)).pointTopology)

end GlobalKGroup

namespace GlobalCentralTorus

variable (Z : GlobalCentralTorus G)

/-- An element `x` of `G_W` (on the tuple of components `j`) is *bounded modulo `Z_W`* when there
is a compact subset `C` of `G_W` such that every power `x ^ n`, `n ∈ ℤ`, lies in `C` after
multiplication by a suitable element of `Z_W`. -/
def IsBoundedModulo (W : Finset (Place F)) {j : G.Indices W} (x : G.ComponentPoints W j) :
    Prop :=
  ∃ C : Set (G.ComponentPoints W j),
    @IsCompact _ (G.componentPointTopology W j) C ∧
      ∀ n : ℤ, ∃ z : Z.Points W, x ^ n * Z.embedAt W j z ∈ C

/-- The set `K(G_W)` of bounded conjugacy classes of `G_W / Z_W`: the classes `Z.Classes ⊤` of
`G_W` modulo `Z_W` (conjugators in the full group `G_W`) that contain an element bounded modulo
`Z_W`. -/
def BoundedClasses (W : Finset (Place F)) : Set (Set (G.Points W)) :=
  {c | c ∈ Z.Classes (V := W) (fun _ => ⊤) ∧ ∃ p ∈ c, Z.IsBoundedModulo W p.2}

/-- Arthur's set `K(G^V_S)` (STF I, §2, p. 31): the bounded conjugacy classes of
`G^V_S / Z^V_S`, where `G^V_S` is the product over the places in `S \ V`. -/
abbrev unramifiedClasses [DecidableEq (Place F)] (V S : Finset (Place F)) :
    Set (Set (G.Points (S \ V))) :=
  Z.BoundedClasses (S \ V)

end GlobalCentralTorus

end Langlands.Stabilization.Geometric
