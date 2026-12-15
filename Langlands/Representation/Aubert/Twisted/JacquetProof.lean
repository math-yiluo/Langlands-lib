import Langlands.Representation.Aubert.Twisted.Jacquet

/-! Compatibility of twisted transport with normalized Jacquet actions and projections. -/

namespace Langlands.Aubert.Twisted

open General General.GroupTransport Jacquet.Localization

universe uG uV

/-- Twisted transport applies the intertwiner to a representative. -/
@[simp] theorem jacquetMap_mk {G : Type uG} [Group G] [TopologicalSpace G]
    [NonarchimedeanGroup G] (θ : G ≃ₜ* G) (A : SmoothRep.{0, uG, uV} ℂ G)
    (T : A ≃ₗ[ℂ] A)
    (hT : ∀ (g : G) (v : A), T (A.representation g v) = A.representation (θ g) (T v))
    {U U' : Subgroup G} (hU : ∀ g : G, g ∈ U ↔ θ g ∈ U') (v : A) :
    jacquetMap θ A T hT hU (mk A.representation U 1 v) = mk A.representation U' 1 (T v) :=
  rfl

/-- Twisted Jacquet transport preserves Haar normalization, intertwines the Levi
    actions, commutes with quotient transitions and respects involutions. -/
theorem jacquetTransport : JacquetTransportStatement.{uG, uV} := by
  intro G _ _ _ _ θ A T hT U U' hU
  dsimp only
  refine ⟨jacquetMap_mk θ A T hT hU, ?_, ?_, ?_⟩
  · intro M M' hM hc hc' hn hn' m
    have hδ := closedInverseHalfCharacter_transport θ hU hM hc' hc hn' hn m
    refine ⟨closedRestrictCharacter_transport θ hU hM hc' hc hn' hn m, hδ, ?_⟩
    intro x
    obtain ⟨v, rfl⟩ := mk_surjective A.representation U 1 x
    rw [jacquetMap_mk, normalizedJacquetFunctor_obj_apply, normalizedJacquetFunctor_obj_apply,
      map_smul, jacquetMap_mk, hδ, hT, subgroupEquiv_apply]
  · intro N N' hN h h' x
    obtain ⟨v, rfl⟩ := mk_surjective A.representation U 1 x
    rw [transitionLinear_mk, jacquetMap_mk, jacquetMap_mk, transitionLinear_mk]
  · intro hθ hTT x
    obtain ⟨v, rfl⟩ := mk_surjective A.representation U 1 x
    rw [jacquetMap_mk, jacquetMap_mk, hTT v]

end Langlands.Aubert.Twisted
