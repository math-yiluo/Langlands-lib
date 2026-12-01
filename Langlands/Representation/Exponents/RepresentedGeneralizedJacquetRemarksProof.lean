import Langlands.Representation.Exponents.RepresentedUniformCompressionStabilizationProof
import Langlands.Representation.Aubert.General.RationalPointSecondCountable
import Langlands.Representation.Jacquet.CompressionSeparationBound
import Langlands.Representation.Jacquet.FixedVectorIrreducibleSeparation
import Langlands.Representation.Jacquet.IwahoriContractionRemarks

/-! # Renard VI.9.1, bound and Remarks 1–2, along an arbitrary parabolic

This module proves `RepresentedGeneralizedJacquetRemarksStatement` at arbitrary independent
universes, from the represented uniform stabilization
`representedUniformCompressionStabilization`, the separation of fixed-vector endomorphisms by
irreducible representations, and the abstract-group remarks lemma
`Jacquet.remarks_of_uniformStabilization`.
-/

noncomputable section

universe u v

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Aubert.General.RepresentedParabolic

open GroupScheme

/-- Renard VI.9.1, the bound `b ≤ c(G, K)` and Remarks 1–2, along arbitrary actual rational
parabolics, deduced from the represented uniform stabilization
`representedUniformCompressionStabilization`. -/
theorem representedGeneralizedJacquetRemarks :
    RepresentedGeneralizedJacquetRemarksStatement.{u, v} := by
  intro k _ _ _ _ _ G hG
  have := hG.isAffineHom
  let : TopologicalSpace (rationalPoints G) := RationalPointFamily.pointTopology
  intro _ _ P Pbar M N Nbar p m n hp hm hn hmul pbar mbar nbar hpbar hmbar hnbar hmulbar hP hPP
    Nf Mf Nbarf K hK g hcent hI
  have hNc : IsClosed (Nf : Set (rationalPoints G)) :=
    isClosed_pointImage_comp p n hp.isClosedSubgroup hn.1.isClosedSubgroup
  have hNbarc : IsClosed (Nbarf : Set (rationalPoints G)) :=
    isClosed_pointImage_comp pbar nbar hpbar.isClosedSubgroup hnbar.1.isClosedSubgroup
  have hMN : Mf ≤ Subgroup.normalizer (Nf : Set (rationalPoints G)) :=
    pointImage_le_normalizer p m n hn
  have hMNbar : Mf ≤ Subgroup.normalizer (Nbarf : Set (rationalPoints G)) := by
    change pointImage (m ≫ p) ≤ _
    rw [← hP]
    exact pointImage_le_normalizer pbar mbar nbar hnbar
  -- Clauses 1–2 of the represented Proposition, for every `M(F)`-central contraction.
  have hU' : ∀ g' : rationalPoints G, (∀ x ∈ Mf, x * g' = g' * x) →
      Jacquet.IsIwahoriContraction K Nf Mf Nbarf g' →
      ∃ b : ℕ, ∀ (W : Type v) [AddCommGroup W] [Module ℂ W]
        (σ : Representation ℂ (rationalPoints G) W) (hσ : IsSmooth σ),
        (∀ s : ℕ, b ≤ s →
          Jacquet.stableImage σ hσ K hK g' =
              LinearMap.range (Jacquet.compressedAction σ hσ K hK g' ^ s) ∧
            Jacquet.powerKernelSup σ hσ K hK g' =
              LinearMap.ker (Jacquet.compressedAction σ hσ K hK g' ^ s)) ∧
          Jacquet.CompactCompressionSplits σ hσ K hK g' := by
    intro g' hc' hI'
    obtain ⟨b, hb⟩ := representedUniformCompressionStabilization.{u, v} k G hG P Pbar M N Nbar
      p m n hp hm hn hmul pbar mbar nbar hpbar hmbar hnbar hmulbar hP hPP K hK g' hc' hI'
    exact ⟨b, fun W _ _ σ hσ => ⟨(hb W σ hσ).1, (hb W σ hσ).2.1⟩⟩
  -- `G(F) / K` is countable, so irreducibles separate natural endomorphisms of `K`-fixed vectors.
  have : SecondCountableTopology (rationalPoints G) :=
    RationalPointFamily.reductiveRationalPoint_secondCountable k G hG
  have : DiscreteTopology (rationalPoints G ⧸ K.toSubgroup) :=
    QuotientGroup.discreteTopology K.isOpen
  have : Countable (rationalPoints G ⧸ K.toSubgroup) :=
    TopologicalSpace.separableSpace_iff_countable.mp inferInstance
  obtain ⟨b, hb⟩ := hU' g hcent hI
  refine ⟨fun c hc V _ _ ρ hρ => Jacquet.stabilization_bound_of_separation K hK g
      (Jacquet.fixedVectorsSeparatedByIrreducibles K hK) (fun W _ _ σ hσ => (hb W σ hσ).2)
      c hc ρ hρ, ?_⟩
  exact Jacquet.remarks_of_uniformStabilization hK hNc hNbarc hMN hMNbar hU' hcent hI

end Langlands.Aubert.General.RepresentedParabolic
