import Langlands.BaseChange.TwistedCharacter.TwistedSliceCentralizer
import Langlands.HarmonicAnalysis.UnitConjugation.SliceUnitCentralizers
import Langlands.Analysis.Local.QuotientMeasureEquiv

/-! # Haar measures on twisted slice centralizers

Near the identity, the twisted centralizer of a slice point `u δ` is the image of the
centralizer of `u - 1` in the fixed algebra (`exists_twistedSliceCentralizer`). The inclusion of
the fixed-algebra units is a closed embedding, so this identification is an isomorphism of
topological groups. Consequently every right-invariant Haar measure on the centralizer of
`u - 1` pushes forward to a right-invariant Haar measure on the twisted centralizer of `u δ`
with the same image in `GL_n(E)`. -/

noncomputable section

open MeasureTheory Topology Langlands.HarmonicAnalysis.UnitConjugation Langlands.TraceFormula
open Langlands.QuotientIntegration

namespace Langlands.BaseChange

/-- A subgroup and its image under a topological group embedding are isomorphic topological
groups. -/
def subgroupMapContinuousMulEquiv {G₁ G₂ : Type*} [Group G₁] [Group G₂] [TopologicalSpace G₁]
    [TopologicalSpace G₂] (j : G₁ →* G₂) (hj : IsEmbedding j) (H : Subgroup G₁) :
    H ≃ₜ* H.map j where
  toMulEquiv := H.equivMapOfInjective j hj.injective
  continuous_toFun := (hj.continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := by
    rw [IsEmbedding.subtypeVal.continuous_iff, hj.continuous_iff]
    refine continuous_subtype_val.congr fun h => ?_
    obtain ⟨g, hg, hgh⟩ := h.property
    change (h : G₂) = j ((H.equivMapOfInjective j hj.injective).symm h : G₁)
    conv_lhs => rw [← (H.equivMapOfInjective j hj.injective).apply_symm_apply h]
    rfl

@[simp] theorem subgroupMapContinuousMulEquiv_apply_coe {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    [TopologicalSpace G₁] [TopologicalSpace G₂] (j : G₁ →* G₂) (hj : IsEmbedding j)
    (H : Subgroup G₁) (h : H) :
    ((subgroupMapContinuousMulEquiv j hj H h : H.map j) : G₂) = j h := rfl

section Topology

variable {K E : Type*} [NontriviallyNormedField K] [CompleteSpace K] [Field E] [Algebra K E]
  [FiniteDimensional K E] [TopologicalSpace E] [IsTopologicalRing E] [T2Space E]
  [IsModuleTopology K E]
  {n : ℕ} (σ : E ≃ₐ[K] E)

local notation "G" => GeneralLinear n E
local notation "M" => Matrix (Fin n) (Fin n) E
local notation "α[" d "]" => twistedAdjointAlgEquiv σ d
local notation "S[" d "]" => adjointFixedAlgebra (twistedAdjointAlgEquiv σ d)

omit [CompleteSpace K] [FiniteDimensional K E] in
/-- The fixed algebra of a twisted adjoint is closed. -/
theorem isClosed_adjointFixedAlgebra (δ : G) : IsClosed ((S[δ] : Subalgebra K M) : Set M) := by
  have hσ : Continuous σ := IsModuleTopology.continuous_of_linearMap σ.toLinearMap
  have hα : Continuous fun X : M => δ.val * (X.map σ) * (δ⁻¹ : G).val :=
    (continuous_const.matrix_mul (continuous_id.matrix_map hσ)).matrix_mul continuous_const
  exact isClosed_eq hα continuous_id

omit [CompleteSpace K] [FiniteDimensional K E] in
/-- The inclusion of the fixed-algebra units into `GL_n(E)` is a closed embedding. -/
theorem isClosedEmbedding_fixedUnits (δ : G) :
    IsClosedEmbedding (Units.map (S[δ]).val.toMonoidHom : (S[δ])ˣ → G) :=
  isClosedEmbedding_unitsMap (S[δ]) (isClosed_adjointFixedAlgebra σ δ)

local instance subgroupBorelSpace'' {X : Type*} [Group X] [TopologicalSpace X]
    [MeasurableSpace X] [BorelSpace X] (J : Subgroup X) : BorelSpace J :=
  Subtype.borelSpace (· ∈ J)

/-- **Haar measures on slice centralizers.** For semisimple twisted adjoint, there is an open
neighborhood `V` of `0` in the fixed algebra such that for every fixed unit `u` with `u - 1 ∈ V`,
every right-invariant Haar measure on the centralizer of `u - 1` in the fixed-algebra units has a
right-invariant Haar measure on the twisted centralizer of `u δ` with the same image in
`GL_n(E)`. -/
theorem exists_twistedSliceCentralizerMeasure (δ : G)
    (hδ : Module.End.IsSemisimple (α[δ]).toLinearMap)
    [MeasurableSpace G] [BorelSpace G] [MeasurableSpace (S[δ])ˣ] [BorelSpace (S[δ])ˣ] :
    ∃ V : Set (S[δ]), IsOpen V ∧ (0 : S[δ]) ∈ V ∧ ∀ u : (S[δ])ˣ, (u : S[δ]) - 1 ∈ V →
      ∀ (μT : Measure (conjugationCentralizer ((u : S[δ]) - 1))) [μT.IsHaarMeasure]
        [μT.IsMulRightInvariant],
        ∃ μH : Measure (twistedCentralizer (entrywiseAut σ n)
            (Units.map (S[δ]).val.toMonoidHom u * δ)),
          μH.IsHaarMeasure ∧ μH.IsMulRightInvariant ∧
          μH.map Subtype.val =
            μT.map (fun t => Units.map (S[δ]).val.toMonoidHom t.val) := by
  obtain ⟨V, hV, hV0, hVeq⟩ := exists_twistedSliceCentralizer σ δ hδ
  refine ⟨V, hV, hV0, fun u hu μT _ _ => ?_⟩
  rw [hVeq u hu]
  let Φ := subgroupMapContinuousMulEquiv (Units.map (S[δ]).val.toMonoidHom)
    (isClosedEmbedding_fixedUnits σ δ).isEmbedding (conjugationCentralizer ((u : S[δ]) - 1))
  refine ⟨μT.map Φ, Φ.isHaarMeasure_map μT, isMulRightInvariant_map Φ μT, ?_⟩
  rw [Measure.map_map continuous_subtype_val.measurable (map_continuous Φ).measurable]
  rfl

end Topology

end Langlands.BaseChange
