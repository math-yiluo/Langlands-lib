import Langlands.Endoscopy.Real.ProductRealExpansion

/-! # The real Weyl orbit of a regular discrete occurrence -/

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
  {ξ : R.splitComponent →* ℂˣ} {η σ : R.rhoCover 𝔥 Q →* ℂˣ}
  [μ.IsHaarMeasure]

include hc ht hQ in
theorem SeriesFormula.translate (hf : SeriesFormula R 𝔥 Q μ ξ π Θ τ c)
    (ho : DiscreteOccurrence R 𝔥 Q η μ ξ π) : ∃ w : Wc, τ.comp (wm w) = η := by
  obtain ⟨Ψ,a,hΨ,ha,S,b,he,hs,hb⟩ := ho.occurs
  have heq := (normOneRegularCharacter (Frame.compact_zeroGroup hc ht) hI μ inferInstance π ξ).1
    Θ Ψ hf.character hΨ
  have hv : R.IsRhoCoverCoefficient 𝔥 Q Θ η a := by
    refine ⟨S,b,he,hs,fun y hy => ?_⟩
    have hr := isRegular_of_mem_rhoCoverRegularSet hc hh hQ
      (fun _ hα => R.finrank_cartanRootSpace_eq_one hh hα) hy
    rw [heq (show y.val.1.val ∈ {g : R.zeroGroup | R.IsRegular (g : G)} from hr), hb y hy]
  let ψ : R.rhoCover 𝔥 Q →ₜ* ℂˣ := ⟨η,ho.genuine.1⟩
  have he' := (hf.formula.coefficient_iff hc ht hQ hf.character.1 ψ).mp hv
  exact translate_of_coefficient_ne hc ht hQ ψ (ne_of_eq_of_ne he' ha)

omit [μ.IsHaarMeasure] in
theorem SeriesFormula.occurs (hf : SeriesFormula R 𝔥 Q μ ξ π Θ τ c)
    (hi : Function.Injective fun w : Wc => τ.comp (wm w)) (w : Wc) :
    DiscreteOccurrence R 𝔥 Q (τ.comp (wm w)) μ ξ π := by
  have hg : R.IsGenuineRhoCoverCharacter 𝔥 Q (τ.comp (wm w)) :=
    isGenuineRhoCoverCharacter_comp_rhoCoverWeylHom hI hh w.out hQ hf.genuine
  obtain ⟨a,ha,hs⟩ := (hf.formula.nonzero_iff_translate hc ht hQ hf.character.1 hi
    (translatedCharacter hc ht hQ hf.genuine w) hf.scalar_ne).mpr ⟨w,rfl⟩
  exact ⟨hf.series,hg,Θ,a,hf.character,ha,hs⟩

omit [μ.IsHaarMeasure] in
theorem free_of_translate {v : Wc} (hv : τ.comp (wm v) = η)
    (hi : Function.Injective fun w : Wc => η.comp (wm w)) :
    Function.Injective fun w : Wc => τ.comp (wm w) := by
  intro a b hab
  change τ.comp (wm a) = τ.comp (wm b) at hab
  apply mul_right_cancel (b := v⁻¹)
  apply hi
  simp only [← hv, ← translate_mul hc ht hQ, inv_mul_cancel_right, hab]

include hc ht hQ in
theorem exists_seriesFormula_of_occurrence (ho : DiscreteOccurrence R 𝔥 Q η μ ξ π) :
    ∃ Θ τ c, SeriesFormula R 𝔥 Q μ ξ π Θ τ c := by
  obtain ⟨Θ,a,hΘ,ha,hs⟩ := ho.occurs
  obtain ⟨τ,c,hg,hf⟩ := exists_strongFormula hc ht hQ ho.series hΘ
  have hn := hf.scalar_ne hc ht hQ hΘ.1 ⟨η,ho.genuine.1⟩ ha hs
  exact ⟨Θ,τ,c,ho.series,hΘ,hg,hn,hf⟩

/-- One freely moving occurrence determines every occurrence of the same representation. -/
theorem occurrence_iff_translate (ho : DiscreteOccurrence R 𝔥 Q η μ ξ π)
    (hi : Function.Injective fun w : Wc => η.comp (wm w)) :
    DiscreteOccurrence R 𝔥 Q σ μ ξ π ↔ ∃! w : Wc, η.comp (wm w) = σ := by
  obtain ⟨Θ,τ,c,hf⟩ := exists_seriesFormula_of_occurrence hc ht hQ ho
  obtain ⟨v,hv⟩ := hf.translate hc ht hQ ho
  constructor
  · intro hσ
    obtain ⟨u,hu⟩ := hf.translate hc ht hQ hσ
    have he : η.comp (wm (u * v⁻¹)) = σ := by
      rw [← hv, ← translate_mul hc ht hQ, inv_mul_cancel_right, hu]
    exact ⟨_,he,fun w hw => hi (hw.trans he.symm)⟩
  · rintro ⟨w,rfl,_⟩
    have hs := hf.occurs hc ht hQ (free_of_translate hc ht hQ hv hi) (w * v)
    rwa [translate_mul hc ht hQ, hv] at hs

/-- All genuine characters with a nonzero coefficient for the specified representation,
indexed by the real Weyl group based at the chosen occurrence. -/
def occurrenceEquiv (ho : DiscreteOccurrence R 𝔥 Q η μ ξ π)
    (hi : Function.Injective fun w : Wc => η.comp (wm w)) :
    Wc ≃ {σ // DiscreteOccurrence R 𝔥 Q σ μ ξ π} := by
  let f : Wc → {σ // DiscreteOccurrence R 𝔥 Q σ μ ξ π} := fun w =>
    ⟨_,(occurrence_iff_translate hc ht hQ ho hi).mpr ⟨w,rfl,fun u hu => hi hu⟩⟩
  refine Equiv.ofBijective f ⟨fun a b h => hi (congrArg Subtype.val h),?_⟩
  rintro ⟨σ,hσ⟩
  obtain ⟨w,hw,_⟩ := (occurrence_iff_translate hc ht hQ ho hi).mp hσ
  exact ⟨w,Subtype.ext hw⟩

include hc ht hQ in
theorem card_occurrences {lam : 𝔥 →ₗ[ℝ] ℂ} (ho : DiscreteOccurrence R 𝔥 Q η μ ξ π)
    (hd : R.IsRhoCoverDifferential 𝔥 Q η lam) (hr : R.IsRegularParameter 𝔥 lam) :
    Nat.card {σ // DiscreteOccurrence R 𝔥 Q σ μ ξ π} = Nat.card Wc :=
  Nat.card_congr (occurrenceEquiv hc ht hQ ho (translate_injective hc ht hQ hd hr)).symm

namespace Frame

variable {s : Shape} {k : s.I → ℕ} {D : RealData.{r} s} {x : RealSum}
  {F : Frame R 𝔥 P s} {e : Index s → ℤ}

include hP in
theorem occurrence_iff_weight_translate (hind : LinearIndependent ℝ F.form) (hx : Discrete D x k)
    (he : SignedSpectrum x e) (ho : DiscreteOccurrence R 𝔥 P (F.weightLift e) μ 1 π)
    (ψ : R.rhoCover 𝔥 P →* ℂˣ) :
    DiscreteOccurrence R 𝔥 P ψ μ 1 π ↔ ∃! w : Wc,
      (F.weightLift e).comp (rhoCoverWeylMap hc hh hP w) = ψ := by
  have hi := ellipticCharacter_free hc ht hP hP hind hx he
  rw [F.ellipticCharacter_self hc ht] at hi
  exact occurrence_iff_translate hc ht hP ho hi

end Frame
end Langlands.Endoscopy.Real.ProductGlobalization.Cartan
