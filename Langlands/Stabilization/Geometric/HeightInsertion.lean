import Langlands.Stabilization.Geometric.HeightDomain
import Langlands.Global.AdelicFiniteFactors

/-! # Inserting the finite product of local components into the adelic height domain -/

noncomputable section

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme Langlands.Global
open Langlands.Global.AdelicGroupPoints
open scoped CategoryTheory.MonObj

universe u

namespace Langlands.Stabilization.Geometric

variable {F : Type u} [Field F] [NumberField F]

/-- On the global component `i`, insert the given local points over `V` and
put the identity at every other place. -/
def GlobalKGroup.insertComponent (G : GlobalKGroup F) (V : Finset (Place F)) (i : G.Index) :
    G.ComponentPoints V (G.indices V i) →* AdelicGroupPoints F (G.component i).G :=
  letI := (G.component i).reductive.isAffineHom
  letI := isAffine_of_isAffineHom (G.component i).G.X.hom
  (insertFiniteFactors F (G.component i).G (Function.Embedding.subtype (· ∈ V))).toMonoidHom.comp
    (MonoidHom.pi fun v : V => ((G.localization v.val).component i).toPlacePoints.comp
      (Pi.evalMonoidHom (fun w : V =>
        ((G.localGroup w.val).component ((G.localization w.val).index i)).points) v))

/-- The finite product height is the restriction of the adelic height. Right
multiplication by a point of a compact subgroup leaves this comparison unchanged.
When the central height range is trivial the resulting domain is the pullback
of the norm-one subgroup. -/
def HeightInsertionStatement (F : Type u) [Field F] [NumberField F]
    (G : GlobalKGroup F) (V : Finset (Place F)) (i : G.Index) : Prop :=
  Function.Injective (G.insertComponent V i) ∧
  (characterLogHom F (G.component i).G).toMonoidHom.comp (G.insertComponent V i) =
    G.height V i ∧
  (∀ (K : Subgroup (AdelicGroupPoints F (G.component i).G)),
    IsCompact (K : Set (AdelicGroupPoints F (G.component i).G)) →
    ∀ (k : K) (x : G.ComponentPoints V (G.indices V i)),
      characterLogHom F (G.component i).G (G.insertComponent V i x * k.val) =
        G.height V i x) ∧
  ∀ Z : GlobalCentralTorus G,
    Z.componentDomain V i = (Z.adelicDomain i).comap (G.insertComponent V i) ∧
    ((∀ w : NumberField.InfinitePlace F, Sum.inl w ∈ V) →
      Z.domain V (G.indices V i) = Z.componentDomain V i) ∧
    (Z.heightImage i = ⊥ →
      Z.componentDomain V i = (normOneSubgroup F (G.component i).G).comap (G.insertComponent V i))

end Langlands.Stabilization.Geometric
