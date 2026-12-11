import Langlands.Covering.GenuineBorelRightTranslation
import Langlands.Covering.KazhdanPatterson.KPSectionAverageSmooth
import Langlands.Covering.KazhdanPatterson.KPSectionAverageFlatIntertwining
import Langlands.Covering.KazhdanPatterson.KPSelectedIntertwiningFiniteGrid

/-! # Induced sections in the archimedean grid kernels -/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Filter _root_.MeasureTheory
open Langlands.Covering.GenuineAutomorphic Langlands.GeneralLinear Langlands.Global
open NormalizedTwoCocycle.Extension (projection)
open scoped Classical RestrictedProduct

attribute [local instance] trivialCoefficientAction

universe u v

variable {K : Type u} [Field K] [NumberField K] {n r : ℕ} [NeZero n] {A : Type v}
  [CommGroup A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A)
  (c : ℤ)
  [∀ q, TopologicalSpace (D.localCocycle q).Extension]
  [∀ q, IsTopologicalGroup (D.localCocycle q).Extension]
  (hOpen : ∀ᶠ q in cofinite, IsOpen (D.liftedLevel q : Set (D.localCocycle q).Extension))
  (hπ : ∀ q, IsLocalHomeomorph (projection (D.localCocycle q)))
  (hA : ∀ a : A, a ^ n = 1) (σ : RationalGL K r →* D.cocycle.Extension)
  (hσ : ∀ γ, kpNumberFieldAdelicProjection D (σ γ) = AdelicGL.rational K r γ)

set_option quotPrecheck false

local notation "E" => D.cocycle.Extension
local notation "p" => kpNumberFieldAdelicProjection D
local notation "M" => kpPowerCenterPreimage D c
local notation "U" => kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ
local notation "Γ" => kpEisensteinSections D c σ hOpen hπ hA hσ
local notation "S₀" => kpRationalPowerCenterSubgroup D c σ
local notation "mB" => kpPowerCenterPreimage_le_borelPreimage D c
local notation "W" => Equiv.Perm (Fin r)
local notation "R" => {q : NumberField.InfinitePlace K // q.IsReal}
local notation "C" => {q : NumberField.InfinitePlace K // q.IsComplex}
local notation "I(" w ")" => permutationInversions r w⁻¹
local notation "X(" w ")" => ((R → I(w) → ℝ) × (C → I(w) → ℂ))

set_option quotPrecheck true

private local instance : TopologicalSpace E := D.adelicTopology

include hOpen hπ in
/-- Flat deformation twists the power-center inducing character of a smooth
induced section. -/
theorem flatBorelFamily_mem_kpPowerCenterInducedFunctions
    {ω : M →* ℂˣ} {f : E → ℂ}
    (hf : f ∈ borelInducedFunctions p U M mB ω) (ν : Fin r → ℂ) :
    flatBorelFamily p f ν ∈ borelInducedFunctions p U M mB (kpEisensteinTwist D c ν ω) := by
  let : IsTopologicalGroup E := D.adelic_isTopologicalGroup hOpen
  have hp := kpNumberFieldAdelicProjection_continuous D hOpen hπ
  obtain ⟨hcont, hsm, hlevel, htor, hunip⟩ := (mem_borelInducedFunctions p U M mB ω f).mp hf
  refine (mem_borelInducedFunctions p U M mB _ _).mpr
    ⟨continuous_flatBorelFamily_apply hp hcont ν, hsm.flatBorelFamily ν,
      hlevel.flatBorelFamily hp ν, ?_, ?_⟩
  · intro m g
    let b := kpPowerCenterCoordinates D c m
    have hb : p (m : E) = GroupScheme.GeneralLinear.diagonalMatrixUnits (Adeles K) b :=
      (kpPowerCenterCoordinates_spec D c m).symm
    obtain ⟨t, ht⟩ := exists_isBorelIwasawaDiagonal (p g)
    have hmt : IsBorelIwasawaDiagonal (p ((m : E) * g)) (b * t) := by
      rw [map_mul, hb]
      exact ht.diagonal_mul b
    rw [isFlatBorelFamily_flatBorelFamily p f _ _ _ hmt,
      isFlatBorelFamily_flatBorelFamily p f _ _ _ ht,
      borelHeightCharacter_mul, kpEisensteinTwist_apply, htor]
    change _ * (_ * _ * _) = _ * _ * (_ * _)
    dsimp only [b]
    ring
  · intro a b hab x g
    have hx : p ((U).lift hab x) ∈ upperUnipotent r (Adeles K) := by
      rw [show p ((U).lift hab x) = blockUnipotent hab (Multiplicative.toAdd x) from
        (U).isUnipotentLift hab (Multiplicative.toAdd x)]
      exact blockUnipotent_mem_upperUnipotent hab _
    obtain ⟨t, ht⟩ := exists_isBorelIwasawaDiagonal (p g)
    have ht' : IsBorelIwasawaDiagonal (p ((U).lift hab x * g)) t := by
      rw [map_mul]
      simpa only [one_mul] using ht.mul_left (s := 1) hx.1 (fun i => by simpa using hx.2 i)
    rw [isFlatBorelFamily_flatBorelFamily p f _ _ _ ht',
      isFlatBorelFamily_flatBorelFamily p f _ _ _ ht, hunip hab x g]

/-- In a star average from the compact quotient, right translation and flat
deformation give sections induced from the corresponding power-center character. -/
def KPStarArchimedeanGridSectionStatement : Prop :=
  ∀ (H : ∀ q, Subgroup (D.localCocycle q).Extension), IsKPLocalMaximalAbelianFamily D H →
    let Hs := kpAdelicLocalProduct D H
    let Q := kpStarQuotient D c σ H
    letI : MeasurableSpace Q := borel _
    CompactSpace Q →
  ∀ (hcH : M ≤ Hs) (hT : Hs ≤ kpAdelicTorusPreimage D) (χ : Hs →* ℂˣ) (ω : M →* ℂˣ),
    IsKPStarCharacter D c σ Hs hcH ω χ →
  ∀ (μ : Measure Q), IsFiniteMeasure μ → SMulInvariantMeasure Hs Q μ →
  ∀ f ∈ Γ ω, ∀ b : E,
    let hB := hT.trans (kpAdelicTorusPreimage_le_borelPreimage D)
    let ψ := kpSectionAverage p Hs S₀ hB χ μ f
    let ψb := Whittaker.rightTranslation ℂ E b ψ
    ψb ∈ borelInducedFunctions p U M mB ω ∧
      ∀ ν, flatBorelFamily p ψb ν ∈ borelInducedFunctions p U M mB (kpEisensteinTwist D c ν ω)

set_option maxHeartbeats 1300000 in
theorem kpStarArchimedeanGridSection :
    KPStarArchimedeanGridSectionStatement D c hOpen hπ hA σ hσ := by
  intro H hH Hs Q hQ hcH hT χ ω hχ μ hμ hμinv f hf b hB ψ ψb
  let : MeasurableSpace Q := borel _
  let : SMulInvariantMeasure Hs Q μ := hμinv
  let : IsTopologicalGroup E := D.adelic_isTopologicalGroup hOpen
  have hp := kpNumberFieldAdelicProjection_isLocalHomeomorph D hOpen hπ
  have hcomm := kpAdelicLocalProduct_mul_comm D H hH.2.1
  have hleft := kpEisensteinSections_mul_of_mem_star D c σ hσ hOpen hπ hA ω Hs hcH hB χ hχ hf
  have hfactor := continuous_kpSectionFactor p Hs hB hχ.1
    (continuous_borelHalfModulus_of_le_borelTorusPreimage hp.continuous hT hB)
  have hsm : IsArchimedeanSmooth p ψ :=
    kpSectionAverageSmooth p Hs S₀ hB χ μ hp hQ hμ hcomm hfactor f hf.1.2.1 hf.1.2.2.1 hleft
  have hlevel : HasFiniteLevel p ψ := by
    filter_upwards [hf.1.2.2.1] with x hx hx₁ g
    exact kpSectionAverage_mul_right_of_invariant D c σ H hT χ μ x (hx hx₁) g
  have hLaw := isBorelInducedLaw_kpSectionAverage D c hOpen hπ hA σ hσ H hT χ μ hH hχ hf
  have hψ : ψ ∈ borelInducedFunctions p U M mB ω := by
    refine (mem_borelInducedFunctions p U M mB ω ψ).mpr
      ⟨continuous_of_archimedeanSmooth_of_hasFiniteLevel hp hsm hlevel, hsm, hlevel, ?_, hLaw.2⟩
    intro m g
    let m' : Hs := ⟨m, hcH m.property⟩
    have hm := hLaw.1 m' g
    rw [hχ.2.1 m] at hm
    exact hm
  have hψb : ψb ∈ borelInducedFunctions p U M mB ω :=
    rightTranslation_mem_borelInducedFunctions U mB ω hψ b
  exact ⟨hψb, fun ν => flatBorelFamily_mem_kpPowerCenterInducedFunctions
    D c hOpen hπ hA σ hσ hψb ν⟩

omit [∀ q, TopologicalSpace (D.localCocycle q).Extension]
  [∀ q, IsTopologicalGroup (D.localCocycle q).Extension] in
/-- An archimedean grid kernel is the flat family of the right translate
by the finite grid lift, evaluated at the archimedean intertwining argument. -/
theorem kpSelectedArchimedeanGridKernel_eq_flat_rightTranslation
    (S : Finset (FinitePlace K)) (f : E → ℂ) (ν : Fin r → ℂ) (w : W)
    (a x : D.RestrictedLocalCovers) (z : ∀ q : S, (D.localCocycle (.inl q.val)).Extension)
    (b : X(w)) :
    kpSelectedArchimedeanGridKernel D hA S f ν w a x z b =
      flatBorelFamily p (Whittaker.rightTranslation ℂ E (D.coverMap (kpSelectedFiniteGridLift D S z)) f) ν
        (kpArchimedeanIntertwiningArgument D hA w a x (kpSelectedArchimedeanCoordinates w b)).val := by
  rw [flatBorelFamily_eq_borelIwasawaHeightCharacter]
  rfl

end Langlands.KazhdanPatterson
