import Langlands.Endoscopy.TwistedGL.RefinedQuotientStatement
import Langlands.Representation.Parabolic.FlattenedJacquetComparisonProof
import Langlands.Representation.NormalizedIntertwining.UnnormalizedQuotientMeasure

/-! # Inversion charts and the inclusion of radical quotients under refinement -/

noncomputable section

namespace Langlands.Endoscopy.TwistedGL

open GeneralLinear Geometric NormalizedIntertwining Plancherel.StandardIntertwining MeasureTheory
open NormalizedIntertwining.Unnormalized

universe u

private theorem radical_le_flatten (K : Type u) [CommRing K] {n : ℕ} (B : BlockShape n)
    (S : BlockRefinement B) : B.unipotentSubgroup K ≤ (B.flatten S).unipotentSubgroup K := by
  rw [← Parabolic.flattenedUnipotentComparison K n B S]
  rintro _ ⟨x, hx, rfl⟩
  exact (Parabolic.radicalInPreimage K B (refinedUnipotent K B S) ⟨x, hx⟩).property

private theorem quotientMap_congr_of_le {G : Type u} [Group G]
    {U V U' V' : Subgroup G} (h : U ≤ V) (h' : U' ≤ V') {x y : U'}
    (hxy : Induction.quotientMap (U.subgroupOf U') x = Induction.quotientMap _ y) :
    Induction.quotientMap (V.subgroupOf V') (Subgroup.inclusion h' x) =
      Induction.quotientMap _ (Subgroup.inclusion h' y) := by
  have hx : y * x⁻¹ ∈ U.subgroupOf U' := QuotientGroup.rightRel_apply.mp (Quotient.exact hxy)
  exact Quotient.sound (QuotientGroup.rightRel_apply.mpr (h (Subgroup.mem_subgroupOf.mp hx)))

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p)

private local instance : TopologicalSpace F.Carrier := F.canonicalTopologicalData.topology
private local instance : IsTopologicalRing F.Carrier := isTopologicalRing F.canonicalTopologicalData

/-- Index the chart, its conjugation formula and its product measure by the matrix permutation. -/
private theorem chart_at_permutation {n : ℕ} (D : BlockShape n) (τ : Equiv.Perm (Fin D.length))
    (π : Equiv.Perm (Fin n)) (hπ : D.blockPermutation τ⁻¹ = π) :
    let Q := QuotientSpace (U := D.unipotentSubgroup F.Carrier) (targetRadical F D τ)
    ∃ c : inversionUnipotent F.Carrier π ≃ₜ Q,
      (∀ (a : inversionUnipotent F.Carrier π) (x : targetRadical F D τ),
        x.val = MulAut.conj (titsLift F π)⁻¹ a.val → c a = Induction.quotientMap _ x) ∧
      (∀ [MeasurableSpace F.Carrier] [BorelSpace F.Carrier] (μ : Measure F.Carrier) [SigmaFinite μ],
        letI : MeasurableSpace Q := borel _
        letI : MeasurableSpace (inversionUnipotent F.Carrier π) := borel _
        inversionMeasure F.canonicalTopologicalData D μ τ =
          Measure.map c (Measure.map (inversionCoordinates π).symm (Measure.pi fun _ => μ))) := by
  subst π
  refine ⟨inversionQuotientChart F D τ, ?_, fun μ => inversionMeasure_eq_map F D τ μ⟩
  intro a x hx
  rw [show x = inversionSection F D τ a from Subtype.ext hx]
  exact inversionQuotientChart_apply F D τ a

/-- The inclusion on all representatives identifies the radical quotients and preserves
inversion measure for every common σ-finite Borel coordinate measure. -/
theorem refinedQuotient : RefinedQuotientStatement.{u} := by
  intro p hp F n B S σ
  let D := B.flatten S
  let τ := refinedPermutation B S σ
  have h := radical_le_flatten F.Carrier B S
  have h' : targetRadical F B σ ≤ targetRadical F D τ := by
    unfold targetRadical
    rw [refined_weylRepresentative B S σ F, ← permutedShape_flatten B S σ]
    exact Subgroup.map_mono (radical_le_flatten F.Carrier _ _)
  obtain ⟨c, hc, hμ⟩ := chart_at_permutation F D τ _ (refined_blockPermutation B S σ)
  let b := inversionQuotientChart F B σ
  let e := b.symm.trans c
  refine ⟨h, h', e, ?_, ?_⟩
  · intro x
    obtain ⟨a, ha⟩ := b.surjective (Induction.quotientMap _ x)
    rw [← ha, Homeomorph.trans_apply, b.symm_apply_apply]
    refine (hc a (Subgroup.inclusion h' (inversionSection F B σ a)) rfl).trans ?_
    exact quotientMap_congr_of_le h h' ((inversionQuotientChart_apply F B σ a).symm.trans ha)
  · intro mF hF μ hσ
    let _ : MeasurableSpace (QuotientSpace (U := B.unipotentSubgroup F.Carrier)
        (targetRadical F B σ)) := borel _
    let _ : MeasurableSpace (QuotientSpace (U := D.unipotentSubgroup F.Carrier)
        (targetRadical F D τ)) := borel _
    let _ : MeasurableSpace (inversionUnipotent F.Carrier (B.blockPermutation σ⁻¹)) := borel _
    refine ⟨e.continuous.borel_measurable, ?_⟩
    have he : e ∘ b = c := by
      funext a
      exact congrArg c (b.symm_apply_apply a)
    rw [inversionMeasure_eq_map F B σ μ, hμ μ,
      Measure.map_map e.continuous.borel_measurable b.continuous.borel_measurable, he]

end Langlands.Endoscopy.TwistedGL
