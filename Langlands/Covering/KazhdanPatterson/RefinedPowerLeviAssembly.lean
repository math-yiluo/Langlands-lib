import Langlands.Covering.KazhdanPatterson.RefinedRankPowerCoordinates
import Langlands.Covering.KazhdanPatterson.CoveredRelativeJacquetImage

/-! # The flattened fine Levi and the nested power presentation -/

noncomputable section

namespace Langlands.KazhdanPatterson

open GeneralLinear (BlockShape)
open Geometric (BlockRefinement)

universe u

attribute [local instance] trivialCoefficientAction

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {r n : ℕ}
  (B : BlockShape r) (S : BlockRefinement B)
  (K : ∀ s, CentralTwoCocycle (GeneralLinear s F) (rootsOfUnity n F))
  (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ)

set_option quotPrecheck false

local notation "G" => fun s => CentralTwoCocycle.pointwiseMul (K s) (determinantTwist H c)
local notation "C" => B.flatten S
local notation "κ" => fun i => K (B.size i)
local notation "η" => fun i j => K ((S i).size j)
local notation "η₀" => fun k => K ((C).size k)
local notation "hA" => (fun a : rootsOfUnity n F => Subtype.ext a.property)
local notation "M" => Subgroup.pi Set.univ (fun i => leviPreimage (S i) ((G) (B.size i)))
local notation "Q" => (blockCoverPowerSubgroup B n κ H c).subgroupOf M
local notation "L" => (leviPreimage C ((G) r)).subgroupOf (leviPreimage B ((G) r))
local notation "X" => ∀ k, powerFactorPreimage C n η₀ H c k

variable
  (m : NormalizedTwoCocycle.MapData (blockLeviCocycle B (fun i => K (B.size i)) H c) (((fun s => CentralTwoCocycle.pointwiseMul (K s) (determinantTwist H c))) r)
    (MonoidHom.id _) (B.leviEmbedding F))
  (mᵢ : ∀ i, NormalizedTwoCocycle.MapData (blockLeviCocycle (S i) (((fun i j => K ((S i).size j))) i) H c)
    (((fun s => CentralTwoCocycle.pointwiseMul (K s) (determinantTwist H c))) (B.size i)) (MonoidHom.id _) ((S i).leviEmbedding F))
  (m₀ : NormalizedTwoCocycle.MapData (blockLeviCocycle (B.flatten S) (fun k => K ((B.flatten S).size k)) H c) (((fun s => CentralTwoCocycle.pointwiseMul (K s) (determinantTwist H c))) r)
    (MonoidHom.id _) (((B.flatten S)).leviEmbedding F))
  (hB : 0 < B.length) (hS : ∀ i, 0 < (S i).length) (hC : 0 < ((B.flatten S)).length)

/-- Assemble the inner presentations. Each factor lies in its fine Levi
and has a power determinant in its coarse block. -/
def flattenedPowerToRefinedPower : (X) →* Q := by
  let g : (X) →* ∀ i, ((G) (B.size i)).Extension :=
    (MonoidHom.pi fun i => (powerLeviPreimage (S i) n ((G) (B.size i))).subtype.comp
      (((localAmbientPowerPresentation (S i) n ((η) i) H c ((G) (B.size i))
        (mᵢ i) hA (hS i)).projection).comp
        ((Pi.evalMonoidHom _ i).comp (refinedRankPowerTuple B S K n H c).toMonoidHom)))
  let gM := g.codRestrict M (fun x i _ =>
    powerLeviPreimage_le_leviPreimage (S i) n ((G) (B.size i))
      (((localAmbientPowerPresentation (S i) n ((η) i) H c ((G) (B.size i))
        (mᵢ i) hA (hS i)).projection (refinedRankPowerTuple B S K n H c x i)).property))
  exact gM.codRestrict Q (fun x => (mem_blockCoverPowerSubgroup_iff B n κ H c (g x)).mpr
    (fun i => (refinedPowerFactor B n H c hA S κ η mᵢ hS (refinedRankPowerTuple B S K n H c x) i).property))

/-- The direct presentation of the flat power tuple in the covered fine Levi. -/
def flattenedPowerLeviProjection : (X) →* coveredLeviPowerSubgroup C n ((G) r) :=
  (coveredLeviPowerEquiv C n ((G) r)).toMonoidHom.comp
    (localAmbientPowerPresentation C n η₀ H c ((G) r) m₀ hA hC).projection

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
theorem flattenedPowerLeviProjection_surjective :
    Function.Surjective (flattenedPowerLeviProjection B S K H c m₀ hC) :=
  (coveredLeviPowerEquiv C n ((G) r)).surjective.comp
    (localAmbientPowerPresentation C n η₀ H c ((G) r) m₀ hA hC).surjective

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- With canonical comparisons, a flattened tuple gives the same element
of the fine Levi through either presentation. -/
theorem refinedPowerToFineLevi_flattenedPowerToRefinedPower
    (hm : ∀ g, m.cochain g = 1) (hmᵢ : ∀ i g, (mᵢ i).cochain g = 1)
    (hm₀ : ∀ g, m₀.cochain g = 1) (x : X) :
    refinedPowerToFineLevi B S ((G) r) κ H c m hB
        (flattenedPowerToRefinedPower B S K H c mᵢ hS x) =
      (Subgroup.subgroupOfEquivOfLe (leviPreimage_flatten_le B S ((G) r))).symm
        (flattenedPowerLeviProjection B S K H c m₀ hC x).val := by
  apply Subtype.ext
  apply Subtype.ext
  exact refinedRankPowerPresentation_eq B S K n H c hA m mᵢ m₀ hB hS hC hm hmᵢ hm₀ x

end Langlands.KazhdanPatterson
