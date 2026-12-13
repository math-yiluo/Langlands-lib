import Langlands.BaseChange.Unitary.PrincipalSeriesFixedMultiplicity
import Langlands.BaseChange.Unitary.PrincipalSeriesCyclicRestriction

/-! # Twisted spherical separation from the permuted grading of induction -/

noncomputable section

set_option autoImplicit false

open CategoryTheory Langlands.HarmonicAnalysis
open Langlands.Shimura (CompactOpenLevel)

universe u

namespace Langlands.BaseChange.Unitary.PrincipalSeries.CyclicBorelAction

variable {G : Type u} [Group G] [TopologicalSpace G] [NonarchimedeanGroup G]
  [LocallyCompactSpace G] {B : BorelData G} (σ : CyclicBorelAction B)

/-- The canonical extension of induction has a permuted grading by all Weyl labels. -/
def HasCanonicalGrading : Prop :=
  ∀ (χ : B.UnramifiedCharacter) (A : σ.Intertwiner (B.principalSeries χ)),
    σ.IsCanonical A → ∃ labels : Finset B.W, (labels : Set B.W) = Set.univ ∧
      σ.HasPermutedJacquetGrading χ A labels

variable {σ} {H : Type*} [Group H] [TopologicalSpace H] {B₀ : BorelData H}
  (N : σ.NormComparison B₀) [T2Space G] [TotallyDisconnectedSpace G]
  [MeasurableSpace G] [BorelSpace G] {T : TorusCoordinates B} {T₀ : TorusCoordinates B₀}
  (R : RootData T) (R₀ : RootData T₀)

set_option maxHeartbeats 600000 in
/-- Ordinary trace weights and spherical separation give the twisted statements once the
canonical grading, elementary levels and the density comparison are known. -/
theorem NormComparison.twistedSphericalSeparation_of_grading
    (hU : Jacquet.Localization.IsLimitOfCompactSubgroups B.borel.U)
    (hIw : ∀ g : G, ∃ k ∈ B.level.subgroup, g * k ∈ B.borel.P)
    (hcomm : ∀ a ∈ B.borel.M, ∀ b ∈ B.borel.M, a * b = b * a)
    (hc : Continuous σ.automorphism)
    (hlevel : ∀ t : B.borel.M, IsRegularTorusPoint R t → IsRegularTorusPoint R₀ (N.norm t) →
      ∃ (L : CompactOpenLevel G) (Nbar : Subgroup G),
        Jacquet.IsElementaryTraceLevel B.level L B.borel.U B.borel.M Nbar t σ.automorphism ∧
        (∀ g, σ.automorphism g ∈ L.subgroup ↔ g ∈ L.subgroup) ∧
        (∀ g, σ.automorphism g ∈ Nbar ↔ g ∈ Nbar))
    (hdens : ∀ t : B.borel.M,
      Jacquet.elementaryTraceDensity B.borel.U B.borel.M B.borel.closed_U B.borel.normalizes t *
        (B.borel.halfModulus t : ℂ) = elementaryFactor R₀ (N.norm t))
    (hj : B.JacquetStatement) (hw : ElementaryTraceWeights R)
    (hs : SphericalWeightSeparation R) (hgr : σ.HasCanonicalGrading) :
    N.TwistedSphericalSeparation R R₀ := by
  intro χ
  let χ' := N.pullback χ
  have hχ : ∀ t, χ'.toMonoidHom (σ.torusAutomorphism t) = χ'.toMonoidHom t :=
    fun t => congrArg χ.toMonoidHom (DFunLike.congr_fun N.norm_invariant t)
  let AI := canonicalIntertwiner σ hc χ' hχ
  have hcan : σ.IsCanonical AI := canonicalIntertwiner_isCanonical σ hc χ' hχ
  have hδ : ∀ s, B.borel.halfModulus (σ.torusAutomorphism s) = B.borel.halfModulus s :=
    halfModulus_map (B := B) σ.automorphism hc (continuous_automorphism_symm σ hc)
      σ.preserves_radical σ.preserves_torus
  obtain ⟨full, hfull, hg⟩ := hgr χ' AI hcan
  have hwI : B.HasWeylWeights χ' (B.principalSeries χ') full := by rw [hfull]; exact hj χ'
  obtain ⟨hI, -⟩ := hw χ' (B.principalSeries χ') (SmoothRep.isSubquotient_iff_exists.mpr
    ⟨_, 𝟙 _, 𝟙 _, Function.injective_id, Function.surjective_id⟩)
  refine ⟨AI, hcan, fun _ hf => hcan.apply_eq_of_fixed hIw hf.1, ?_,
    ⟨full, hfull, hg, N.hasFixedWeylTrace_of_grading R R₀ hcomm hc hlevel hdens hwI hI hg⟩, ?_, ?_⟩
  · intro V A hA
    obtain ⟨hV, labels, hv, -⟩ := hw χ' V hA.isSubquotient
    exact ⟨labels, _, N.hasTwistedTraceWeights_of_hasWeylWeights R R₀ hcomm hc hlevel hdens
      hδ hv hV A⟩
  · intro V A hA labels hg'
    obtain ⟨hV, _, hv, -⟩ := hw χ' V hA.isSubquotient
    exact N.hasFixedWeylTrace_of_grading R R₀ hcomm hc hlevel hdens hv hV hg'
  · intro hanti
    obtain ⟨V, labels, hsph, ⟨i, hi⟩, hv, habs, hother⟩ := hs χ' hanti
    obtain ⟨A, hA, hfix, -⟩ := hcan.exists_spherical_restriction hIw hsph i hi
    obtain ⟨hV, -⟩ := hw χ' V hsph.2.1
    refine ⟨V, A, labels, jacquetTwistCoefficient A.jacquetAction, i, hsph, hi, hA, hfix,
      N.hasTwistedTraceWeights_of_hasWeylWeights R R₀ hcomm hc hlevel hdens hδ hv hV A, habs,
      N.jacquetTwistCoefficient_eq_of_absoluteStabilizer hU i hi hA
        (fun a b => Subtype.ext (hcomm _ a.property _ b.property)) hδ hv habs hfull hwI hg, ?_⟩
    intro V' A' hirr hA' hne
    obtain ⟨hV', labels', hv', -⟩ := hw χ' V' hA'.isSubquotient
    obtain ⟨_, _, havoid⟩ := hother V' hirr hA'.isSubquotient hne
    exact ⟨labels', _, N.hasTwistedTraceWeights_of_hasWeylWeights R R₀ hcomm hc hlevel hdens
      hδ hv' hV' A', havoid _ hv'⟩

end Langlands.BaseChange.Unitary.PrincipalSeries.CyclicBorelAction
