import Langlands.Representation.RealReductive.CompactCartanConjugacy
import Langlands.Representation.RealReductive.DiscreteSeriesCartanExpansionReductionStatement
import Langlands.Representation.RealReductive.DiscreteSeriesIdentityComponentConstituent
import Langlands.Representation.RealReductive.EllipticCartanConstituentFormula
import Langlands.Representation.RealReductive.LimitOfDiscreteSeriesConjugation
import Langlands.Representation.RealReductive.NondegenerateLimitAdmissibility

/-! # The disconnected Weyl expansion from compact Cartan formulas -/

noncomputable section

open MeasureTheory

set_option autoImplicit false

namespace Langlands.RealReductive.RealReductiveGroup

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (R : RealReductiveGroup A G)

/-- Existence of regular characters with the compact Cartan formula, at a fixed Haar measure
and with trivial split character. For a discrete series the parameter and positive system are
outputs. For a limit of discrete series they are the given limit data. -/
def HasCompactCartanCharacterFormulas (𝔱 : LieSubalgebra ℝ R.lieAlgebra)
    (ν : Measure R.zeroGroup) : Prop :=
  (∀ σ : HilbertRepresentation.{v, w} G, σ.IsIrreducible → IsDiscreteSeries R σ ν →
    ∃ (θ : R.zeroGroup → ℂ) (lam : 𝔱 →ₗ[ℝ] ℂ) (Δ : Set (𝔱 →ₗ[ℝ] ℂ)),
      IsRegularCharacterFunction σ (1 : R.splitComponent →* ℂˣ) ν θ ∧
      R.IsPositiveSystem 𝔱 Δ ∧ R.IsCompactCartanCharacterFormula 𝔱 lam Δ θ) ∧
  (∀ (σ : HilbertRepresentation.{v, w} G) (lam : 𝔱 →ₗ[ℝ] ℂ) (Δ : Set (𝔱 →ₗ[ℝ] ℂ)),
    R.IsLimitOfDiscreteSeries 𝔱 lam Δ σ →
    ∃ θ : R.zeroGroup → ℂ,
      IsRegularCharacterFunction σ (1 : R.splitComponent →* ℂˣ) ν θ ∧
      R.IsCompactCartanCharacterFormula 𝔱 lam Δ θ)

set_option maxHeartbeats 1000000 in
/-- Compact Cartan character formulas on the identity component of `⁰G`, for the measures
pulled back from `⁰G`, imply the alternating Weyl expansion for disconnected `⁰G`. -/
theorem discreteSeriesCartanExpansionDisconnected_of_compactCartan
    (hformulas : ∀ (hconn : R.IsConnectedRealPoints)
      (𝔥 : LieSubalgebra ℝ R.lieAlgebra), R.IsEllipticCartan 𝔥 →
      ∀ μ : Measure R.zeroGroup, μ.IsHaarMeasure →
      let hI := connectedRealPointsInnerType A G R hconn
      let R₀ := R.zeroReductive hI
      let S := R₀.identityComponent
      let 𝔱 := R₀.identityComponentCartan (R.zeroCartanSubalgebra hI 𝔥)
      let ν := (R.zeroGroupIdentityComponentMeasure μ).comap S.zeroGroup.subtype
      S.HasCompactCartanCharacterFormulas.{u, v, w} 𝔱 ν) :
    DiscreteSeriesCartanExpansionDisconnectedStatement.{u, v, w} R := by
  intro hconn hI 𝔥 hell P hP μ hμ _ δ χ Θ hδ hΘ
  let R₀ := R.zeroReductive hI
  let S := R₀.identityComponent
  let 𝔱 := R₀.identityComponentCartan (R.zeroCartanSubalgebra hI 𝔥)
  let ν := (R.zeroGroupIdentityComponentMeasure μ).comap S.zeroGroup.subtype
  have h𝔱 : S.IsCompactCartan 𝔱 := R₀.isCompactCartan_identityComponentCartan
    (R.zeroCartanSubalgebra hI 𝔥)
    (R.isCompactCartan_zeroCartanSubalgebra hI hell)
  obtain ⟨hdiscrete, hlimit⟩ : S.HasCompactCartanCharacterFormulas.{u, v, w} 𝔱 ν :=
    hformulas hconn 𝔥 hell μ hμ
  rcases hδ with hd | hl
  · obtain ⟨C, hC, hstab, hirrC, _, _, hdisc⟩ :=
      R.exists_discreteSeries_on_zeroGroupIdentityComponent hI hd
    have hirr : (δ.restrict R.zeroGroup).IsIrreducible :=
      (R.isIrreducible_iff_restrict hI χ δ
        (by simpa only [Units.val_inv_eq_inv_val] using hd.2.2.2)).mp hd.1
    have hne : C ≠ ⊥ := Submodule.nontrivial_iff_ne_bot.mp hirrC.1
    obtain ⟨θ, lam, Δ, hθ, hΔ, hθformula⟩ := hdiscrete _ hirrC hdisc
    exact exists_weylAlternatingExpansion_of_compactCartan_constituent hI hconn hell hP
      hd.2.2.1 hΘ hd.2.1.1 hirr C hC hne hstab hθ hΔ hθformula
  · have hlim : R₀.IsNondegenerateLimit (δ.restrict R.zeroGroup) := hl.2.2
    let : Nontrivial δ.Space := hlim.1.1
    have hscalar := R₀.hasScalarCommutantLC_of_isNondegenerateLimit hlim
    obtain ⟨n, C, hinternal, hC⟩ := hlim.2
    choose hclosed hstable 𝔟 lam Δ hlimC hnondeg using hC
    refine exists_weylAlternatingExpansion_of_compactCartan_internalSum hI hconn hell hP
      hl.1 hΘ hscalar C hclosed hinternal hstable ?_
    intro j
    have hS : S.IsInnerType := Bridge.isInnerType_identityComponent R₀ (R.zeroReductive_isInnerType hI)
    obtain ⟨k, hk⟩ := S.exists_conjSubalgebra_eq_of_isCompactCartan (hlimC j).1 h𝔱
    have hlim𝔱 := S.isLimitOfDiscreteSeries_cartanConj hS k hk h𝔱 (hlimC j)
    obtain ⟨θ, hθ, hθformula⟩ := hlimit _ _ _ hlim𝔱
    exact ⟨θ, _, _, hθ, hlim𝔱.2.2.1, hθformula⟩

end Langlands.RealReductive.RealReductiveGroup
