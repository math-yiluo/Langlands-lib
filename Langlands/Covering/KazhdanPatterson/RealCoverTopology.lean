import Langlands.Covering.KazhdanPatterson.PullbackSplittings
import Langlands.Covering.KazhdanPatterson.RealDeterminantTwist
import Langlands.GroupTheory.CocyclePullbackTopology
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-! # The covering topology of a real determinant pullback -/

namespace Langlands.KazhdanPatterson

open KTheory (realQuadraticHilbertSymbol)
open NormalizedTwoCocycle.Extension (inl projection)
open Filter Set Topology

attribute [local instance] trivialCoefficientAction

variable {r : ℕ}
  (σ : CentralTwoCocycle (Matrix.SpecialLinearGroup (Fin (r + 1)) ℝ) (rootsOfUnity 2 ℝ))
  (c : ℤ) (tσ : TopologicalSpace σ.Extension)

local notation "E" => (NormalizedTwoCocycle.Extension (realKPCocycle σ c))

/-- The topology comes from the special-linear covering topology and the general linear base. -/
@[instance_reducible]
noncomputable def realKPTopology : TopologicalSpace E :=
  σ.twistedPullbackTopology (determinantTwist realQuadraticHilbertSymbol (c + 1)) determinantEmbedding tσ

/-- The real determinant twist preserves the topological group property. -/
theorem realKP_isTopologicalGroup (hσ : @IsTopologicalGroup σ.Extension tσ _) :
    @IsTopologicalGroup E (realKPTopology σ c tσ) _ :=
  σ.isTopologicalGroup_twistedPullback _ _ tσ hσ continuous_of_discreteTopology
    (continuous_realDeterminantTwist (c + 1))

/-- The central coefficient inclusion is continuous. -/
theorem realKP_continuous_inl :
    @Continuous _ E _ (realKPTopology σ c tσ) (inl (realKPCocycle σ c)) := by
  let : TopologicalSpace E := realKPTopology σ c tσ
  exact continuous_of_discreteTopology

/-- The projection is a covering map, using the pullback of the special-linear charts. -/
theorem realKP_isCoveringMap
    (hσ : @IsCoveringMap σ.Extension (Matrix.SpecialLinearGroup (Fin (r + 1)) ℝ) tσ _ (projection σ)) :
    @IsCoveringMap E (GeneralLinear r ℝ) (realKPTopology σ c tσ) _ (projection (realKPCocycle σ c)) :=
  σ.isCoveringMap_twistedPullback _ _ tσ continuous_determinantEmbedding hσ

/-- Every fibre of the projection contains two points. -/
theorem card_realKP_projection_fiber (g : GeneralLinear r ℝ) :
    Nat.card {x : E // projection (realKPCocycle σ c) x = g} = 2 := by
  have hprim : IsPrimitiveRoot (-1 : ℝ) 2 := IsPrimitiveRoot.neg_one 0 (by decide)
  let e : {x : E // projection (realKPCocycle σ c) x = g} ≃ rootsOfUnity 2 ℝ :=
    { toFun x := x.val.left
      invFun a := ⟨⟨a, g⟩, rfl⟩
      left_inv x := Subtype.ext (NormalizedTwoCocycle.Extension.ext rfl x.property.symm)
      right_inv _ := rfl }
  exact (Nat.card_congr e).trans hprim.card_rootsOfUnity

/-- The real pullback is Hausdorff. -/
theorem realKP_t2Space
    (hσ : @IsCoveringMap σ.Extension (Matrix.SpecialLinearGroup (Fin (r + 1)) ℝ) tσ _ (projection σ)) :
    @T2Space E (realKPTopology σ c tσ) := by
  let : TopologicalSpace E := realKPTopology σ c tσ
  have h := realKP_isCoveringMap σ c tσ hσ
  refine ⟨fun x y hxy => ?_⟩
  let p := projection (realKPCocycle σ c)
  by_cases hp : p x = p y
  · exact h.isSeparatedMap x y hp hxy
  · obtain ⟨U, V, hU, hV, hx, hy, hUV⟩ := t2_separation hp
    exact ⟨p ⁻¹' U, p ⁻¹' V, hU.preimage h.continuous, hV.preimage h.continuous, hx, hy,
      hUV.preimage p⟩

/-- Covering charts transfer local compactness from the real general linear group. -/
theorem realKP_locallyCompactSpace
    (hσ : @IsCoveringMap σ.Extension (Matrix.SpecialLinearGroup (Fin (r + 1)) ℝ) tσ _ (projection σ)) :
    @LocallyCompactSpace E (realKPTopology σ c tσ) := by
  let : TopologicalSpace E := realKPTopology σ c tσ
  have : LocallyCompactSpace (Matrix (Fin r) (Fin r) ℝ) :=
    inferInstanceAs (LocallyCompactSpace (Fin r → Fin r → ℝ))
  have h := (realKP_isCoveringMap σ c tσ hσ).isLocalHomeomorph
  refine ⟨fun x V hV => ?_⟩
  obtain ⟨e, hx, _⟩ := h x
  let y : e.source := ⟨x, hx⟩
  have : LocallyCompactSpace e.source := e.isOpenEmbedding_restrict.locallyCompactSpace
  have he := e.open_source.isOpenEmbedding_subtypeVal
  obtain ⟨K, hK, hKV, hc⟩ := local_compact_nhds (he.continuous.continuousAt (x := y).preimage_mem_nhds hV)
  exact ⟨Subtype.val '' K, he.image_mem_nhds.mpr hK, image_subset_iff.mpr hKV, hc.image he.continuous⟩

end Langlands.KazhdanPatterson
