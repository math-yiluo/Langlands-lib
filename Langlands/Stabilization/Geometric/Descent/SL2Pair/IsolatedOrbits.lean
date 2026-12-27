import Langlands.Stabilization.Geometric.Descent.IsolatedProjection
import Langlands.Stabilization.Geometric.Descent.IndexedTransport
import Langlands.Stabilization.Geometric.Descent.SliceHyperspecial
import Langlands.Stabilization.Geometric.Descent.SL2Pair.Stabilizers
import Langlands.Stabilization.Geometric.Descent.SL2Pair.RotationRational

/-! # Isolation of the quarter turn and the centralizer shear -/

noncomputable section

open CategoryTheory _root_.AlgebraicGeometry Langlands.Global Langlands.GroupScheme
open Langlands.GroupScheme.GaloisPointComparison Langlands.Global.AdelicGroupPoints
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

universe u

namespace Langlands.Stabilization.Geometric.Descent

/-- For a unipotent element of a trivial quotient, meeting the levels suffices. -/
theorem TrivialQuotient.Isolated.of_one {F : Type u} [Field F] [NumberField F]
    {G : GlobalKGroup F} {S : Finset (Place F)} {χ : (TrivialQuotient.globalExtension G).globalKernel.Character}
    {x : RationalOrbit χ S} {K : ∀ i, Levels (G.component i).G}
    (hS : S.Nonempty) (hs : x.s = 1) (hm : x.pair.Meets S (K x.i)) :
    TrivialQuotient.Isolated K x := by
  refine ⟨hm, ?_, ?_⟩
  · rw [hs]
    have hrep : ((G.component x.i).G.pointCentralizer 1).IsRepresentedBy (𝟙 _) := by
      refine ⟨inferInstance, ?_⟩
      rw [SubgroupFunctor.range_id]
      ext T y
      rw [GroupScheme.mem_pointCentralizer]
      simp [MonObj.comp_one]
    exact subsingleton_localRationalComponents (TrivialQuotient.connected_at (G := G) (H := G)
      (i := x.i) (j := x.i) S 1 hrep)
  · intro y hy _ _
    rw [hs, map_one, isConj_one_left] at hy
    rw [hs, isConj_one_left]
    apply G.rationalAt_injective hS x.i
    rwa [map_one]

namespace SL2Pair

attribute [local instance 2000] AtPlace.algebra

/-- Restrict the levels on the split pair to the explicit centralizer model. -/
def modelLevels : Levels (model ℚ) := fun v =>
  (splitLevels ℚ v).comap (affinePointsTarget (model ℚ) (modelι ℚ) (placeCompletion ℚ v))

theorem modelShear_mem_levels (v : Place ℚ) : localSection (modelShear ℚ) v ∈ modelLevels v := by
  rw [modelLevels, Subgroup.mem_comap, ← localSection_map, modelι_shear]
  exact u_mem_splitLevels ℚ v

variable (hc : CentralizerStatement) (h : Hilbert90Statement.{0})
    (hr : RestrictedProductStatement.{0}) (S : Finset (Place ℚ))
    (hj : JordanStatement.{0}) (hS : essentialPlaces ℚ ⊆ S)

include hc hj hS in
theorem modelLevels_hyperspecial (hd : DiscriminantStatement) (hl : DescendantLevelsStatement.{0}) :
    HyperspecialOutside S modelLevels := by
  let hG : IsConnectedReductive (group ℚ) := (component ℚ).reductive
  obtain ⟨e, he⟩ := (hc.2.2.2.2.2 hG).2.2.1
  have he' : e.inv ≫ descendantι hG (c ℚ) (𝟙 _) = modelι ℚ := by
    rw [← he, e.inv_hom_id_assoc]
  intro v hv
  have heq : modelLevels (.inr v) =
      (descendantLevels hG (c ℚ) (𝟙 _) (splitLevels ℚ) 1 (.inr v)).comap
        (affinePointsTarget (model ℚ) e.inv (placeCompletion ℚ (.inr v))) := by
    ext u
    rw [modelLevels, Subgroup.mem_comap, Subgroup.mem_comap, mem_descendantLevels,
      map_one, one_mul, inv_one, mul_one, ← he']
    simp only [affinePointsTarget_apply, Grp.comp_hom_hom, Category.assoc]
  rw [heq]
  exact (descendant_hyperspecial hG S hj hd hl hS v hv).comap_iso e.symm

include hc in
theorem quarterTurn_isolated : TrivialQuotient.Isolated (fun _ => splitLevels ℚ)
    (quarterTurnOrbit h hr S hj hS) := by
  refine ⟨⟨1, ?_⟩, model_subsingleton_components hc h hr S,
    isConj_c_of_levels h hr S (hS (infinite_mem_essentialPlaces ℚ Rat.infinitePlace))⟩
  intro v _
  rw [map_one, one_mul, inv_one, mul_one]
  exact gamma_mem_splitLevels ℚ v

include hc in
theorem quarterTurn_stabilizer_card :
    Nat.card ((quarterTurnOrbit h hr S hj hS).pair.stabilizer S) = 1 :=
  RationalPair.stabilizer_card_of_one _ (hc.2.2.2.2.2 (component ℚ).reductive).2.2.2.1

theorem modelOrbit_isolated : TrivialQuotient.Isolated (fun _ => modelLevels)
    (modelOrbit hc h hr S hj hS) := by
  refine TrivialQuotient.Isolated.of_one ⟨_, hS (infinite_mem_essentialPlaces ℚ Rat.infinitePlace)⟩
    rfl ⟨1, ?_⟩
  intro v _
  rw [map_one, one_mul, inv_one, mul_one]
  change localSection (modelOrbit hc h hr S hj hS).x v ∈ modelLevels v
  rw [modelOrbit_x]
  exact modelShear_mem_levels v

end SL2Pair
end Langlands.Stabilization.Geometric.Descent
