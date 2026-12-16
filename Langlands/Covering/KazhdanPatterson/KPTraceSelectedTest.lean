import Langlands.Covering.KazhdanPatterson.KPTraceFiniteFactors
import Langlands.Covering.KazhdanPatterson.KPTraceSphericalWords

/-! # Selected local comparison pairs as factors of the trace tensors -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option Elab.async false
namespace Langlands.KazhdanPatterson

open _root_.MeasureTheory GeneralLinear HarmonicAnalysis HarmonicAnalysis.Distribution
open NormalizedTwoCocycle.Extension (inl projection projection_inl)
open JacquetLanglands (IsRegularElliptic)
open scoped NNReal Classical
namespace KPTraceCoverData
set_option maxRecDepth 7000
open NumberField IsDedekindDomain GlobalClassFieldTheory.Reciprocity Automorphic
attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

variable {K : Type} [Field K] [NumberField K] {n r : ℕ} [NeZero n]
  {hζ : (primitiveRoots n K).Nonempty} {c : ℤ} (C : KPTraceCoverData hζ (r+1) c)
  (v : HeightOneSpectrum (𝓞 K))
set_option quotPrecheck false
local notation "F" => (HeightOneSpectrum.adicAbv K v).Completion
local notation "G" => GeneralLinear (r+1) F
local notation "D" => C.datum
local notation "B" => ((D).localCocycle (.inl v)).Extension
local notation "T" => kpFinitePlaceTwistedCocycle hζ v c C.hc C.ρ
local notation "j" => WeilHilbertSymbol.kpTraceTwistedEquiv hζ c C.hc C.ρ C.hJ C.s C.hs v
local notation "κ" => WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ v 0 C.hc C.ρ
local notation "H" => WeilHilbertSymbol.kpFinitePlaceHilbertPairing hζ v
local notation "εᵥ" => kpFinitePlaceCoefficientCharacter hζ v C.ε.val C.ε.property
local notation "Z" => Subgroup.center (D).cocycle.Extension
local notation "Ωᵥ" => kpFixedCentreRestriction hζ c C.hc C.ρ C.hJ C.s C.hs v
local notation "σ" => (D).localCocycle (.inl v)
local notation "W" => (T).Extension
local notation "w" => (Sum.inl v : KTheory.NumberFieldPlace K)
open kpTraceCentreCoordinates

/-- Matching and the local hypotheses used by the two trace operators.
The first flag marks the supercuspidal place and the second the elliptic place. -/
def SelectedTest (P Q : Prop) (f g : G → ℂ) (u z : B → ℂ) : Prop :=
  letI := C.topology
  C.LocalTest w f u ∧ IsLocallyConstant f ∧ IsLocallyConstant u ∧ kpTraceFiniteMatch C v g z ∧
  (P → kpTraceLinearSupercusp f ∧ ∃ S : LocalSplitData (projection T),
    letI := S.topology
    letI : MeasurableSpace W := borel _
    ∃ a, u = a ∘ j ∧ IsCoverSupercuspForm T a) ∧
  (Q → (∀ x, f x ≠ 0 → IsRegularElliptic x) ∧ (∀ x, u x ≠ 0 → IsRegularElliptic x.right) ∧
    kpTraceExceptionalZero («F» := F) K n g)

/-- Continuity of the covering restriction in the coordinates of the restricted product. -/
theorem continuous_restrictedCentre (Ω : Z →* ℂˣ) (η : Subgroup.center B →* ℂˣ)
    (he : η.comp (Subgroup.centerCongr (j).symm).toMonoidHom = Ωᵥ Ω) :
    letI := C.topology
    letI := (D).adelicTopology
    Continuous Ω → Continuous η := by
  let := C.topology
  let := C.group
  let := (D).adelicTopology
  intro hΩ
  let i := single (D).coverMap (D).coverMap_mem_center_iff w
  have hi : Continuous i := by
    apply Continuous.subtype_mk
    change Continuous fun z : Subgroup.center B => (i z).val
    simp only [i, RestrictedProductCocycleData.kpTrace_single_val]
    exact ((D).continuous_localEmbedding C.levels w).comp continuous_subtype_val
  have h : η = Ω.comp i := by
    rw [← C.kpTrace_twisted_restriction v Ω] at he
    ext1 x
    obtain ⟨y,rfl⟩ := (Subgroup.centerCongr (j).symm).surjective x
    exact MonoidHom.ext_iff.mp he y
  rw [h]
  exact hΩ.comp hi

variable [t : TopologicalSpace (kpFinitePlaceTwistedCocycle hζ v c C.hc C.ρ).Extension]
  [IsTopologicalGroup (kpFinitePlaceTwistedCocycle hζ v c C.hc C.ρ).Extension]
  [Fintype (rootsOfUnity n (HeightOneSpectrum.adicAbv K v).Completion)]

/-- The scale factors are uniform over all compatible characters and tests
for the chosen central measures and split topology. -/
theorem exists_selectedTest [T2Space W]
    [MeasurableSpace (Subgroup.center G)] [BorelSpace (Subgroup.center G)] [MeasurableSpace Fˣ] [BorelSpace Fˣ]
    [MeasurableSpace (Subgroup.center B)]
    (m : Measure (Subgroup.center G)) (p : Measure (Subgroup.center B))
    (μ : Measure Fˣ)
    [m.IsHaarMeasure] [μ.IsHaarMeasure]
    (S : LocalSplitData (projection T)) (ht : S.topology = t) :
    letI : MeasurableSpace W := borel _
    ∀ (ν : Measure (Subgroup.center W)) [ν.IsHaarMeasure],
    letI := C.topology
    letI := C.group
    ∀ [T2Space B] [LocallyCompactSpace B] [SecondCountableTopology B]
      [BorelSpace (Subgroup.center B)] [p.IsHaarMeasure],
    ∃ a b : ℝ≥0, 0 < a ∧ 0 < b ∧
    ∀ (χ : IdeleClassGroup (𝓞 K) K →ₜ* ℂˣ) (Ω : Z →* ℂˣ),
    IsKPCompatibleCentralCharacter hζ c C.hc C.ρ C.hJ C.s C.hs C.rationalLift C.ε.val χ Ω →
    ∀ (ω : Fˣ →* ℂˣ) (ξ : Subgroup.center G →* ℂˣ) (η : Subgroup.center B →* ℂˣ),
    (∀ z, ω z = centralIdeleCharacter K χ (kpPlaceIdeleInclusion (.inl v) z)) →
    (∀ z, ξ (scalarCenterContinuousEquiv (Nat.succ_pos r) z) = ω z) →
    Continuous ω → η.comp (Subgroup.centerCongr (j).symm).toMonoidHom = Ωᵥ Ω →
    letI : MeasurableSpace G := borel _
    ∀ {P Q : Prop} (d : KPComparisonPair (kpFinitePlace_natCast_ne_zero v) κ H c εᵥ μ ν ω P Q),
    d.HasEllipticSupport →
    let f := (a : ℂ) • (d.f : G → ℂ)
    let u := C.kpTraceSelectedFactor v b d.ft
    C.SelectedTest v P Q f (centerAverage m ξ f) u (centerAverage p η u) := by
  subst t
  let := S.topology
  let : MeasurableSpace W := borel _
  have : BorelSpace W := ⟨rfl⟩
  intro ν hν
  let := C.topology
  let := C.group
  let := (D).adelicTopology
  intro _ _ _ _ _
  obtain ⟨a,b,ha,hb,h⟩ := C.exists_kpTrace_selected_factors v m p μ ν S rfl
  refine ⟨a,b,ha,hb,?_⟩
  intro χ Ω hχ ω ξ η hω hξ hcω hη
  let : MeasurableSpace G := borel _
  intro P Q d hd
  have hcη := C.continuous_restrictedCentre v Ω η hη hχ.2.1
  obtain ⟨hg,_,hm⟩ := h χ Ω hχ ω ξ η hω hξ hcη hη d.f d.ft d.matching
  obtain ⟨hf,hkf,hu,hku,hgen,hell,hs⟩ := C.kpTraceSelectedFactor_properties v S rfl a b d hd
  refine ⟨⟨hf,hkf,hu,hku,hgen⟩, d.f.locallyConstant.comp (fun x => (a : ℂ) * x), ?_, hm, ?_, ?_⟩
  · have hj : IsHomeomorph j := C.isHomeomorph_twisted v S
    exact ((kpTraceProjectedFactor (inl T) (εᵥ).val d.ft).locallyConstant.comp_continuous
      hj.continuous).comp (fun x => (b : ℂ) * x)
  · intro hP
    exact ⟨(hs hP).1,S,(hs hP).2⟩
  · intro hQ
    refine ⟨(hell hQ).1,(hell hQ).2,?_⟩
    rw [hg]
    have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
    exact d.exceptionalZero (Nat.succ_pos r) hQ S.continuous_projection hcω (Ωᵥ Ω)
      (d.matching _ (hχ.finite_coefficient hζ c C.hc C.ρ C.hJ C.s C.hs v C.ε.property)
        (fun z hz => (hχ.finite_power hζ c C.hc C.ρ C.hJ C.s C.hs v z hz).trans (hω z).symm))

end KPTraceCoverData
end Langlands.KazhdanPatterson
