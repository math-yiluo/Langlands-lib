import Langlands.AllFieldBZ.Representation.Classification.CuspidalProductMirabolicSupportShiftProof
import Langlands.AllFieldBZ.Representation.Classification.SupercuspidalEmbeddingProof

/-! Shift of cuspidal support under a highest derivative. -/

noncomputable section

open CategoryTheory

namespace Langlands.AllFieldBZ.Classification

open Langlands.GeneralLinear LocalFieldPackage.TopologicalData Langlands.AllFieldBZ.Derivative
open Langlands.Classification (IsIrreducibleSubrepresentation)
open MirabolicDerivativeContragredient (mirabolicDerivativeOfOrder_restriction)

universe uF uV

variable {F : LocalFieldPackage.{uF}} (T : F.TopologicalData)

/-- The positive unit twist of the support of an irreducible subobject of a
highest derivative is contained in the support of the original irreducible. -/
theorem highestDerivativeSupportShift
    (ψ : @HarmonicAnalysis.UnitaryAdditiveCharacter F.Carrier _ T.topology)
    {N k : ℕ} (hk : 0 < k ∧ k ≤ N + 1) :
    letI := T.topology
    ∀ (ω : SmoothRep.{0,uF,max uF uV} ℂ (GeneralLinear (N + 1) F.Carrier))
      (σ : SmoothRep.{0,uF,max uF uV} ℂ (GeneralLinear (N + 1 - k) F.Carrier)),
      ω.IsIrreducible →
      level T ψ ((generalLinearRestriction T N).obj ω) = k →
      IsIrreducibleSubrepresentation
        ((generalLinearDerivative T ψ (N + 1) k hk.2).obj ω).representation σ.representation →
      ∀ s t : Multiset (CuspidalDatum.{uV,uF} T),
      T.IsSupercuspidalSupport ω s → T.IsSupercuspidalSupport σ t →
      t.map (CuspidalDatum.twist 1) ≤ s := by
  let _ := T.topology
  intro ω σ hω hlevel hσ s t hS hT
  obtain ⟨r, ρ, hsub⟩ := glSupercuspidalEmbedding.{uV,uF} F T (N + 1) (Nat.succ_pos N) ω hω
  have hρ : (List.ofFn ρ : Multiset (CuspidalDatum.{uV,uF} T)) = s :=
    glSupercuspidalSupportUniqueness.{uV,uF} F T (N + 1) (Nat.succ_pos N) ω hω _ _
      ⟨r, ρ, rfl, hsub.isCuspidalConstituent⟩ hS
  obtain ⟨h, A, hA, _, i, hi⟩ := hsub
  let W := (generalLinearRestriction T N).obj ω
  have hD : IsIrreducibleSubrepresentation
      ((mirabolicDerivativeOfOrder T ψ N k hk).obj W).representation σ.representation := by
    rw [mirabolicDerivativeOfOrder_restriction ψ N k hk ω]
    exact hσ
  let f := (generalLinearRestriction T N).map (SmoothRep.ofHom i)
  have hf : Function.Injective (SmoothRep.hom f) := hi
  rw [← hρ]
  exact cuspidalProductMirabolicSupportShift.{uF,uV} F T ψ N r ρ h A hA W f hf k hk hlevel σ hD t hT

end Langlands.AllFieldBZ.Classification
