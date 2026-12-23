import Langlands.Endoscopy.Real.ProductRealPartition
import Langlands.Representation.RealReductive.DiscreteSeriesCartanMoment
import Langlands.Representation.RealReductive.TraceSubquotient

/-! # Identification of discrete series from a common occurrence -/

noncomputable section
set_option autoImplicit false
open scoped Classical

namespace Langlands.Endoscopy.Real.ProductGlobalization

open Cartan

open MeasureTheory RealReductive RealReductive.RealReductiveGroup CM Parameter Weil.Archimedean
open scoped RealReductive

universe u v w r
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G} {𝔥 : LieSubalgebra ℝ R.lieAlgebra}
  {P : Finset (𝔥 →ₗ[ℝ] ℂ)} (hc : R.IsConnectedRealPoints) (ht : R.IsCompactCartan 𝔥)
  (hP : R.IsCartanPositiveSystem 𝔥 P)
  {μ : Measure R.zeroGroup} {π σ : HilbertRepresentation.{v,w} G}
  {τ : R.rhoCover 𝔥 P →* ℂˣ} {Θ Ψ : R.zeroGroup → ℂ} {c d : ℂ}
  {ξ : R.splitComponent →* ℂˣ}

local notation "H" => R.cartanSubgroup 𝔥
local notation "hh" => IsCompactCartan.isThetaStableCartan R ht
local notation "ε" => cartanWeylSignature hc hh (P := P)

/-- Genuine characters with nonzero coefficient in the numerator of the discrete series. -/
def discreteSupport (R : RealReductiveGroup A G) (𝔥 : LieSubalgebra ℝ R.lieAlgebra)
    (P : Finset (𝔥 →ₗ[ℝ] ℂ)) (μ : Measure R.zeroGroup) (ξ : R.splitComponent →* ℂˣ)
    (π : HilbertRepresentation.{v,w} G) : Set (R.rhoCover 𝔥 P →* ℂˣ) :=
  {τ | DiscreteOccurrence R 𝔥 P τ μ ξ π}

theorem DiscreteOccurrence.of_equivalent (ho : DiscreteOccurrence R 𝔥 P τ μ ξ π)
    (hσ : R.IsDiscreteSeriesModuloSplit μ ξ σ) (he : π.IsEquivalent σ) :
    DiscreteOccurrence R 𝔥 P τ μ ξ σ := by
  obtain ⟨e,he⟩ := he
  obtain ⟨Θ,c,hΘ,hn,hc⟩ := ho.occurs
  refine ⟨hσ,ho.genuine,Θ,c,⟨hΘ.1,hΘ.2.1,?_⟩,hn,hc⟩
  intro f hf
  exact hasTraceOn_of_continuousLinearEquiv π.action σ.action R.zeroGroup μ f _ e
    (fun g x => (he g x).symm) (hΘ.2.2 f hf)

theorem discreteSupport_eq_of_equivalent (hπ : R.IsDiscreteSeriesModuloSplit μ ξ π)
    (hσ : R.IsDiscreteSeriesModuloSplit μ ξ σ) (he : π.IsEquivalent σ) :
    discreteSupport R 𝔥 P μ ξ π = discreteSupport R 𝔥 P μ ξ σ := by
  have he' : σ.IsEquivalent π := by
    obtain ⟨e,h⟩ := he
    refine ⟨e.symm,fun g x => e.injective ?_⟩
    rw [h, e.apply_symm_apply, e.apply_symm_apply]
  exact Set.ext fun _ => ⟨fun ho => DiscreteOccurrence.of_equivalent ho hσ he,
    fun ho => DiscreteOccurrence.of_equivalent ho hπ he'⟩

include hc ht in
theorem Cartan.SeriesFormula.regular (hf : SeriesFormula R 𝔥 P μ ξ π Θ τ c)
    (hg : SeriesFormula R 𝔥 P μ ξ σ Ψ τ d) (t : H) (hr : R.IsRegular ((t : R.zeroGroup) : G)) :
    Θ t = c / d * Ψ t := by
  have hu := (show Continuous (fun t : H => (t : R.zeroGroup)) from continuous_subtype_val)
  refine eqOn_regular_of_strong hc ht.isEllipticCartan (f := fun b => Θ b)
    (g := fun b => c / d * Ψ b) (hf.character.1.comp hu.continuousOn (fun _ h => h))
    (continuousOn_const.mul (hg.character.1.comp hu.continuousOn (fun _ h => h))) ?_ hr
  intro b hb
  rw [hf.formula b hb, hg.formula b hb, ← mul_assoc, div_mul_cancel₀ _ hg.scalar_ne]

include hc ht in
theorem Cartan.SeriesFormula.restriction (hf : SeriesFormula R 𝔥 P μ ξ π Θ τ c)
    (hg : SeriesFormula R 𝔥 P μ ξ σ Ψ τ d) (hz : R.zeroGroup = ⊤) :
    R.regularCompactCartanRestriction hz 𝔥 Θ = (c / d) • R.regularCompactCartanRestriction hz 𝔥 Ψ := by
  funext t
  let b : H := ⟨(R.fullSliceEquiv hz).symm (t.val : G), R.mem_cartanSubgroup.mpr t.val.property.2⟩
  exact hf.regular hc ht hg b t.property

variable [μ.IsHaarMeasure]

include hc ht hP in
theorem DiscreteOccurrence.basedFormula (ho : DiscreteOccurrence R 𝔥 P τ μ ξ π) :
    ∃ Θ c, SeriesFormula R 𝔥 P μ ξ π Θ τ c := by
  obtain ⟨Θ,η,c,hf⟩ := exists_seriesFormula_of_occurrence hc ht hP ho
  obtain ⟨w,rfl⟩ := hf.translate hc ht hP ho
  have hn : ε w ≠ 0 := by unfold cartanWeylSignature imaginarySignature; simp
  exact ⟨Θ,c * ε w,hf.series,hf.character,ho.genuine,mul_ne_zero hf.scalar_ne hn,
    StrongFormula.weyl hc ht hP hf.formula w ho.genuine⟩

include hc ht hP in
theorem DiscreteOccurrence.equivalent [ConnectedSpace G]
    (ho : DiscreteOccurrence R 𝔥 P τ μ 1 π) (ho' : DiscreteOccurrence R 𝔥 P τ μ 1 σ) :
    π.IsEquivalent σ := by
  obtain ⟨Θ,c,hf⟩ := ho.basedFormula hc ht hP
  obtain ⟨Ψ,d,hg⟩ := ho'.basedFormula hc ht hP
  have hz := Frame.compact_zeroGroup hc ht
  exact (isEquivalent_of_regularCompactCartanRestriction_smul inferInstance hz ht inferInstance
    ho.series.1 ho.series.2.1 ho'.series.1 ho'.series.2.1 hf.character hg.character
    (hf.restriction hc ht hg hz)).2

include hc ht hP in
theorem discreteSupport_eq_iff [ConnectedSpace G]
    (ho : DiscreteOccurrence R 𝔥 P τ μ 1 π) (hσ : R.IsDiscreteSeriesModuloSplit μ 1 σ) :
    discreteSupport R 𝔥 P μ 1 π = discreteSupport R 𝔥 P μ 1 σ ↔ π.IsEquivalent σ := by
  refine ⟨fun he => ho.equivalent hc ht hP ?_,discreteSupport_eq_of_equivalent ho.series hσ⟩
  have hm : τ ∈ discreteSupport R 𝔥 P μ 1 π := ho
  rw [he] at hm
  exact hm

end Langlands.Endoscopy.Real.ProductGlobalization
