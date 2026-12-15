import Langlands.Global.AdelicSpectralTransformSpaces
import Langlands.Global.AdelicSquareIntegrableInducedSubmodule
import Langlands.Global.AdelicGroupPolish
import Langlands.Global.LeftCosetHaarMeasure
import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.MeasureTheory.Measure.SeparableMeasure

noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory Set TopologicalSpace
open scoped CategoryTheory.MonObj ENNReal InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 350000
set_option maxRecDepth 8192

namespace Langlands.KazhdanPatterson.RankTwoMoments
open Langlands.GroupScheme Langlands.Global Langlands.Global.AdelicGroupPoints
  Langlands.Automorphic.GroupSchemeFunctions Langlands.QuotientIntegration

open InnerProductSpace Submodule in
private theorem basis_in_submodule {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] [SecondCountableTopology E] (W : Submodule ℂ E) :
    ∃ (s : Set ℕ) (b : HilbertBasis s ℂ W.topologicalClosure), ∀ j, (b j).val ∈ W := by
  let i : W → W.topologicalClosure := Set.inclusion (subset_closure (s := (W : Set E)))
  let f := i ∘ denseSeq W
  have hd : DenseRange f :=
    ((denseRange_inclusion_iff (subset_closure (s := (W : Set E)))).2 subset_rfl).comp
      (denseRange_denseSeq W) (continuous_inclusion subset_closure)
  let g := gramSchmidtNormed ℂ f
  let s : Set ℕ := {n | g n ≠ 0}
  let u := fun n : s => g n.val
  have hu : Orthonormal ℂ u := gramSchmidtNormed_orthonormal' f
  have he : span ℂ (range g) = span ℂ (range f) :=
    (span_gramSchmidtNormed_range (𝕜 := ℂ) f).trans (span_gramSchmidt ℂ f)
  have hs : span ℂ (range f) ≤ span ℂ (range u) := by
    rw [← he]
    refine span_le.mpr (range_subset_iff.mpr fun n => ?_)
    by_cases hn : g n = 0
    · rw [hn]; exact zero_mem _
    exact subset_span ⟨⟨n, hn⟩, rfl⟩
  have ht : ⊤ ≤ (span ℂ (range u)).topologicalClosure := by
    intro x _
    exact closure_mono (show range f ⊆ (span ℂ (range u) : Set W.topologicalClosure) from
      fun _ h => hs (subset_span h)) (hd x)
  refine ⟨s, HilbertBasis.mk hu ht, ?_⟩
  rw [HilbertBasis.coe_mk]
  have hW : span ℂ (range g) ≤ W.comap W.topologicalClosure.subtype := by
    rw [he]
    exact span_le.mpr (range_subset_iff.mpr fun n => (denseSeq W n).property)
  exact fun j => hW (subset_span (mem_range_self j.val))

variable {F : Type} [Field F] [NumberField F]
  {G P M U : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  [IsAffine P.X.left] [LocallyOfFiniteType P.X.hom] [IsAffine M.X.left] [LocallyOfFiniteType M.X.hom]
  (p : P ⟶ G) (iU : U ⟶ P) (l : M ⟶ P)
  {K : Subgroup (AdelicGroupPoints F G)} (hK : IsCompact (K : Set (AdelicGroupPoints F G)))
  {N d : ℕ} (rho : MatrixRepresentation G (Fin N)) (hs : SmoothOfRelativeDimension d G.X.hom)
  (hc : AdelicDifferentialCommutator F G hs)
  (μM : Measure (AdelicGroupPoints F M)) [μM.IsHaarMeasure] {n : ℕ}
  (e : (Fin n → ℝ) ≃ₗ[ℝ] RealCharacterParameter F P) (β : (Fin n → ℝ) → ℝ)

local notation "V" => inducedHilbertSpace K hK rho hs hc p iU l μM e β
local notation "dV" => inducedL2Measure K hK l μM e β

private theorem secondCountable_inducedLp : SecondCountableTopology (Lp ℂ 2 dV) := by
  let : BorelSpace (RationalQuotient F M) := LeftCosetSpace.quotient_borelSpace (rationalSubgroup F M)
  let := LeftCosetSpace.isLocallyFiniteMeasure_discreteQuotientMeasure (rationalSubgroup F M)
    (isDiscrete_rationalSubgroup F M) μM
  let : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩
  let : SFinite dV := by unfold inducedL2Measure; infer_instance
  infer_instance

/-- Classes represented by single square-integrable inducing forms in Iwasawa coordinates. -/
def inducingRestrictions : Set (Lp ℂ 2 dV) :=
  {f | ∃ v, IsSquareIntegrableInducedForm K hK rho hs hc p iU l v ∧
    ⇑f =ᵐ[dV] inducedRestriction K p l v}

/-- The inducing space admits a countable Hilbert basis represented by inducing forms. -/
theorem exists_inducingBasis :
    ∃ (s : Set ℕ) (b : HilbertBasis s ℂ V) (v : s → AdelicGroupPoints F G → ℂ),
      ∀ j, IsSquareIntegrableInducedForm K hK rho hs hc p iU l (v j) ∧
        ⇑(b j : Lp ℂ 2 dV) =ᵐ[dV] inducedRestriction K p l (v j) := by
  let := secondCountable_inducedLp l hK μM e β
  let T := inducingRestrictions p iU l hK rho hs hc μM e β
  let A := squareIntegrableInducedForms p l hK rho hs hc iU
  have hT : ∀ f ∈ Submodule.span ℂ T, f ∈ T := by
    intro f hf
    induction hf using Submodule.span_induction with
    | mem f hf => exact hf
    | zero => exact ⟨0, A.zero_mem, Lp.coeFn_zero ℂ 2 dV⟩
    | add f g _ _ hf hg =>
      obtain ⟨v, hv, he⟩ := hf
      obtain ⟨u, hu, he'⟩ := hg
      exact ⟨v + u, A.add_mem hv hu, (Lp.coeFn_add f g).trans (he.add he')⟩
    | smul c f _ hf =>
      obtain ⟨v, hv, he⟩ := hf
      exact ⟨c • v, A.smul_mem c hv, (Lp.coeFn_smul c f).trans (he.const_smul c)⟩
  obtain ⟨s, b, hb⟩ := basis_in_submodule (Submodule.span ℂ T)
  choose v hv using fun j => hT _ (hb j)
  exact ⟨s, b, v, hv⟩

end Langlands.KazhdanPatterson.RankTwoMoments
