import Langlands.Endoscopy.Real.ProductRealRecovery
import Langlands.Representation.RealReductive.DiscreteSeriesCartanCharacterProof

/-! # Discrete series expansions with nonzero compact Cartan numerator -/

noncomputable section
set_option autoImplicit false
open scoped Classical Topology

namespace Langlands.Endoscopy.Real.ProductGlobalization.Cartan

open MeasureTheory RealReductive RealReductive.RealReductiveGroup CM Parameter Weil.Archimedean
open scoped RealReductive

universe u v w r
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G} {𝔥 : LieSubalgebra ℝ R.lieAlgebra}
  {P Q : Finset (𝔥 →ₗ[ℝ] ℂ)} (hc : R.IsConnectedRealPoints) (ht : R.IsCompactCartan 𝔥)
  (hP : R.IsCartanPositiveSystem 𝔥 P) (hQ : R.IsCartanPositiveSystem 𝔥 Q)
  {τ : R.rhoCover 𝔥 Q →* ℂˣ} {Θ : R.zeroGroup → ℂ} {c : ℂ}

open TorusCocycle

local notation "Wc" => R.cartanWeylGroup 𝔥
local notation "hI" => connectedRealPointsInnerType A G R hc
local notation "hh" => IsCompactCartan.isThetaStableCartan R ht
local notation "wm" => rhoCoverWeylMap hc hh hQ
variable {μ : Measure R.zeroGroup} {π : HilbertRepresentation.{v,w} G}
  {ξ : R.splitComponent →* ℂˣ} {η : R.rhoCover 𝔥 P →* ℂˣ}

/-- A discrete series together with its regular character function and a strongly
regular formula in the given positive system with nonzero scalar. -/
structure SeriesFormula (R : RealReductiveGroup A G) (𝔥 : LieSubalgebra ℝ R.lieAlgebra)
    (Q : Finset (𝔥 →ₗ[ℝ] ℂ)) (μ : Measure R.zeroGroup) (ξ : R.splitComponent →* ℂˣ)
    (π : HilbertRepresentation.{v,w} G) (Θ : R.zeroGroup → ℂ)
    (τ : R.rhoCover 𝔥 Q →* ℂˣ) (c : ℂ) : Prop where
  series : R.IsDiscreteSeriesModuloSplit μ ξ π
  character : IsRegularCharacterFunction π ξ μ Θ
  genuine : R.IsGenuineRhoCoverCharacter 𝔥 Q τ
  scalar_ne : c ≠ 0
  formula : StrongFormula Q (rhoCoverCharacterToBase genuine) Θ c

include hc ht hQ in
theorem exists_strongFormula [μ.IsHaarMeasure] (hπ : R.IsDiscreteSeriesModuloSplit μ ξ π)
    (hΘ : IsRegularCharacterFunction π ξ μ Θ) :
    ∃ (τ : R.rhoCover 𝔥 Q →* ℂˣ) (c : ℂ) (hg : R.IsGenuineRhoCoverCharacter 𝔥 Q τ),
      StrongFormula Q (rhoCoverCharacterToBase hg) Θ c := by
  obtain ⟨τ,c,hg,he⟩ := (discreteSeriesCartanCharacter R hc 𝔥 ht.isEllipticCartan Q hQ μ
    inferInstance).1 π ξ Θ (Or.inl hπ) hΘ
  have hb := continuous_rhoCoverCharacterToBase hg (continuous_rhoSquareCharacter Q).continuousAt
  refine ⟨τ,c,hg,(strongFormula_iff_expansion hc ht.isEllipticCartan hQ hb hΘ.1).mpr ?_⟩
  have hη : R.rhoCoverCharacter 𝔥 Q (rhoCoverCharacterToBase hg) = τ := by
    refine MonoidHom.ext fun t => ?_
    rw [rhoCoverCharacter_apply, rhoCoverCharacterToBase_apply, mul_div_cancel]
  rwa [hη]

include hc ht hQ in
theorem StrongFormula.scalar_ne {hg : R.IsGenuineRhoCoverCharacter 𝔥 Q τ}
    (hf : StrongFormula Q (rhoCoverCharacterToBase hg) Θ c)
    (hΘ : ContinuousOn Θ {g : R.zeroGroup | R.IsRegular (g : G)})
    (σ : R.rhoCover 𝔥 Q →ₜ* ℂˣ) {a : ℂ} (ha : a ≠ 0)
    (hs : R.IsRhoCoverCoefficient 𝔥 Q Θ σ.toMonoidHom a) : c ≠ 0 := by
  have hb := (hf.coefficient_iff hc ht hQ hΘ σ).mp hs
  intro hz
  apply ha
  rw [← hb,hz]
  simp [orbitCoefficients]

variable [μ.IsHaarMeasure]

include hc ht hP hQ in
theorem seriesFormula_of_coefficient (hπ : R.IsDiscreteSeriesModuloSplit μ ξ π)
    (hΘ : IsRegularCharacterFunction π ξ μ Θ) (hη : Continuous η) {a : ℂ} (ha : a ≠ 0)
    (hs : R.IsRhoCoverCoefficient 𝔥 P Θ η a) :
    ∃ τ c, SeriesFormula R 𝔥 Q μ ξ π Θ τ c ∧
      ∃ w : Wc, τ.comp (wm w) = η.comp (switchCover ht hQ hP) := by
  obtain ⟨τ,c,hg,hf⟩ := exists_strongFormula hc ht hQ hπ hΘ
  let σ : R.rhoCover 𝔥 Q →ₜ* ℂˣ := ⟨η.comp (switchCover ht hQ hP),
    hη.comp (continuous_switchCover ht hQ hP)⟩
  have hb := coefficient_switch ht hP hQ hs
  have hn := hf.scalar_ne hc ht hQ hΘ.1 σ (mul_ne_zero (by simp) ha) hb
  refine ⟨τ,c,⟨hπ,hΘ,hg,hn,hf⟩,?_⟩
  exact translate_of_coefficient_ne hc ht hQ σ
    (ne_of_eq_of_ne ((hf.coefficient_iff hc ht hQ hΘ.1 σ).mp hb) (mul_ne_zero (by simp) ha))

namespace Frame

variable {s : Shape} {k : s.I → ℕ} {D : RealData.{r} s} {x : RealSum}
  {F : Frame R 𝔥 P s} {m : ℕ} {χ : RealWeil →* ℤˣ} {φ : OrthogonalSection m χ}
  {e : Index s → ℤ}

include hP in
theorem seriesFormula_of_occurrence (ho : DiscreteOccurrence R 𝔥 P (F.weightLift e) μ 1 π) :
    ∃ Θ τ c, SeriesFormula R 𝔥 Q μ 1 π Θ τ c ∧
      ∃ w : Wc, τ.comp (wm w) = F.ellipticCharacter hc ht Q e := by
  obtain ⟨Θ,a,hΘ,ha,hs⟩ := ho.occurs
  rw [← F.weightLift_switch hc ht hP hQ]
  exact ⟨Θ,seriesFormula_of_coefficient hc ht hP hQ ho.series hΘ ho.genuine.1 ha hs⟩

include hP in
theorem OrientedFamily.expansion (ho : F.OrientedFamily μ φ π) :
    ∃ Θ τ c, SeriesFormula R 𝔥 Q μ 1 π Θ τ c ∧ F.EllipticParameter hc ht hQ φ τ := by
  obtain ⟨e,he,hs⟩ := ho
  obtain ⟨Θ,τ,c,hf,w,hw⟩ := seriesFormula_of_occurrence hc ht hP hQ hs
  exact ⟨Θ,τ,c,hf,ellipticParameter_of_oriented hc ht hQ he hw⟩

include hP in
theorem orientedFamily_iff_expansion (hind : LinearIndependent ℝ F.form)
    (h : MatchesOrthogonal x φ) (hx : Discrete D x k) :
    F.OrientedFamily μ φ π ↔
      ∃ Θ τ c, SeriesFormula R 𝔥 Q μ 1 π Θ τ c ∧ F.EllipticParameter hc ht hQ φ τ := by
  refine ⟨OrientedFamily.expansion hc ht hP hQ,?_⟩
  rintro ⟨Θ,τ,c,hf,hτ⟩
  exact (ellipticParameter_iff_family hc ht hP hQ hind h hx hf.series hf.character hf.scalar_ne
    hf.formula).mp hτ

end Frame
end Langlands.Endoscopy.Real.ProductGlobalization.Cartan
