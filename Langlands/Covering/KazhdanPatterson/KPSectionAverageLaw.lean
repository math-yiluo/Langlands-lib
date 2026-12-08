import Langlands.Covering.KazhdanPatterson.KPSectionAverageTorus
import Langlands.Covering.GenuineEnvelopingRightTranslation

/-!
# Inducing laws of the Kazhdan–Patterson section average

The average of a section satisfies the inducing law on the restricted product
of the local abelian torus subgroups. The unipotent law follows because the
diagonal torus normalizes each lifted block unipotent radical. On a compact
quotient with a finite Borel measure, the average is complex linear on the
space of sections.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Filter MeasureTheory Langlands.Global Langlands.Covering.GenuineAutomorphic NumberField
open KTheory
open NormalizedTwoCocycle.Extension (inl projection)
open scoped RestrictedProduct

attribute [local instance] trivialCoefficientAction

universe u w

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n] {r : ℕ} {A : Type w}
  [CommGroup A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A) (c : ℤ)
  [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]
  (hOpen : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension))
  (hπ : ∀ v, IsLocalHomeomorph (projection (D.localCocycle v)))
  (hA : ∀ a : A, a ^ n = 1) (σ : RationalGL K r →* D.cocycle.Extension)
  (hσ : ∀ γ, kpNumberFieldAdelicProjection D (σ γ) = AdelicGL.rational K r γ)

local notation "G" => D.cocycle.Extension
local notation "π" => kpNumberFieldAdelicProjection D
local notation "U" => kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ
local notation "S" => kpRationalPowerCenterSubgroup D c σ

private local instance : TopologicalSpace G := D.adelicTopology

variable {ω : kpPowerCenterPreimage D c →* ℂˣ} {f : D.cocycle.Extension → ℂ}

include hσ in
/-- Right translation preserves the Eisenstein inducing space. -/
theorem kpEisensteinSections_comp_mul_right
    (hf : f ∈ kpEisensteinSections D c σ hOpen hπ hA hσ ω) (x : G) :
    (fun y => f (y * x)) ∈ kpEisensteinSections D c σ hOpen hπ hA hσ ω := by
  let := D.adelic_isTopologicalGroup hOpen
  refine ⟨⟨hf.1.1.comp (continuous_id.mul continuous_const), hf.1.2.1.comp_mul_right x,
    hf.1.2.2.1.comp_mul_right x, ?_, ?_⟩, ?_⟩
  · intro m e
    simpa only [← mul_assoc] using hf.1.2.2.2.1 m (e * x)
  · intro a b hab y e
    simpa only [← mul_assoc] using hf.1.2.2.2.2 hab y (e * x)
  · intro t e
    simpa only [← mul_assoc] using hf.2 t (e * x)

variable (H : ∀ v, Subgroup (D.localCocycle v).Extension)

local notation "Hs" => kpAdelicLocalProduct D H
local notation "Q" => kpStarQuotient D c σ H

omit [NeZero n] [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  [∀ v, IsTopologicalGroup (D.localCocycle v).Extension] in
/-- Local commutativity passes to the image of the restricted product. -/
theorem kpAdelicLocalProduct_mul_comm
    (hH : ∀ v, ∀ x ∈ H v, ∀ y ∈ H v, x * y = y * x) :
    ∀ x ∈ Hs, ∀ y ∈ Hs, x * y = y * x := by
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
  rw [← map_mul, ← map_mul]
  apply congrArg D.coverMap
  apply RestrictedProduct.ext
  intro v
  exact hH v _ (hx v) _ (hy v)

variable (hT : kpAdelicLocalProduct D H ≤ kpAdelicTorusPreimage D)
  (ω' : kpAdelicLocalProduct D H →* ℂˣ)

local notation "hB" => hT.trans (kpAdelicTorusPreimage_le_borelPreimage D)

private local instance : MeasurableSpace Q := borel Q
private local instance : BorelSpace Q := ⟨rfl⟩

variable (μ : Measure (kpStarQuotient D c σ H))

omit [∀ v, IsTopologicalGroup (D.localCocycle v).Extension] in
/-- Any right invariance of a function passes to its section average. -/
theorem kpSectionAverage_mul_right_of_invariant (x : G) (hx : ∀ e, f (e * x) = f e) (g : G) :
    kpSectionAverage π Hs S hB ω' μ f (g * x) = kpSectionAverage π Hs S hB ω' μ f g := by
  rw [← kpSectionAverage_comp_mul_right π Hs S hB ω' μ f x g, funext hx]

variable {hc : kpPowerCenterPreimage D c ≤ kpAdelicLocalProduct D H}

include hσ in
/-- The compact-quotient integrability of the section integrand follows from the
rational-power-center transformation law of the section. -/
theorem integrable_kpSectionAverageIntegrand_of_section
    (hH : IsKPLocalMaximalAbelianFamily D H) (hω' : IsKPStarCharacter D c σ Hs hc ω ω')
    [CompactSpace Q] [IsFiniteMeasure μ]
    (hf : f ∈ kpEisensteinSections D c σ hOpen hπ hA hσ ω) (g : G) :
    Integrable (kpSectionAverageIntegrand π Hs S hB ω' f g) μ := by
  let := D.adelic_isTopologicalGroup hOpen
  exact integrable_kpSectionAverageIntegrand (kpAdelicLocalProduct_mul_comm D H hH.2.1)
    (kpEisensteinSections_mul_of_mem_star D c σ hσ hOpen hπ hA ω Hs hc hB ω' hω' hf)
    hf.1.1 hω'.1 (continuous_borelHalfModulus_of_le_borelTorusPreimage
      (kpNumberFieldAdelicProjection_isLocalHomeomorph D hOpen hπ).continuous hT hB) g μ

/-- Averaging over the compact quotient gives a complex linear map on the
Eisenstein sections. The section integrands are integrable for the finite
Borel measure `μ`. -/
def kpSectionAverageLinear
    (hH : IsKPLocalMaximalAbelianFamily D H) (hω' : IsKPStarCharacter D c σ Hs hc ω ω')
    [CompactSpace Q] [IsFiniteMeasure μ] :
    kpEisensteinSections D c σ hOpen hπ hA hσ ω →ₗ[ℂ] (G → ℂ) where
  toFun f := kpSectionAverage π Hs S hB ω' μ f
  map_add' f₁ f₂ := by
    funext g
    change kpSectionAverage π Hs S hB ω' μ ((f₁ : G → ℂ) + (f₂ : G → ℂ)) g =
      kpSectionAverage π Hs S hB ω' μ f₁ g + kpSectionAverage π Hs S hB ω' μ f₂ g
    have h : kpSectionAverageIntegrand π Hs S hB ω' ((f₁ : G → ℂ) + (f₂ : G → ℂ)) g =
        kpSectionAverageIntegrand π Hs S hB ω' f₁ g +
          kpSectionAverageIntegrand π Hs S hB ω' f₂ g := by
      funext q
      simp only [kpSectionAverageIntegrand, Pi.add_apply, mul_add]
    unfold kpSectionAverage
    rw [h]
    exact integral_add
      (integrable_kpSectionAverageIntegrand_of_section D c hOpen hπ hA σ hσ H hT ω' μ hH hω' f₁.2 g)
      (integrable_kpSectionAverageIntegrand_of_section D c hOpen hπ hA σ hσ H hT ω' μ hH hω' f₂.2 g)
  map_smul' a f := by
    funext g
    change kpSectionAverage π Hs S hB ω' μ (a • (f : G → ℂ)) g =
      a • kpSectionAverage π Hs S hB ω' μ f g
    have h : kpSectionAverageIntegrand π Hs S hB ω' (a • (f : G → ℂ)) g =
        a • kpSectionAverageIntegrand π Hs S hB ω' f g := by
      funext q
      simp only [kpSectionAverageIntegrand, Pi.smul_apply, smul_eq_mul, mul_left_comm]
    unfold kpSectionAverage
    rw [h]
    exact integral_smul a _

include hσ in
/-- An invariant section average obeys the left law of induction from `ω'`, including
invariance under the lifts of the block unipotent radicals. -/
theorem isBorelInducedLaw_kpSectionAverage
    (hH : IsKPLocalMaximalAbelianFamily D H) (hω' : IsKPStarCharacter D c σ Hs hc ω ω')
    [SMulInvariantMeasure Hs Q μ]
    (hf : f ∈ kpEisensteinSections D c σ hOpen hπ hA hσ ω) :
    IsBorelInducedLaw π U Hs hB ω' (kpSectionAverage π Hs S hB ω' μ f) := by
  let := D.adelic_isTopologicalGroup hOpen
  refine ⟨fun m e => kpSectionAverage_mul_left (kpAdelicLocalProduct_mul_comm D H hH.2.1)
    (kpEisensteinSections_mul_of_mem_star D c σ hσ hOpen hπ hA ω Hs hc hB ω' hω' hf) μ m e,
    ?_⟩
  intro a b hab x e
  apply kpSectionAverage_conj_mul (N := Set.range ((U).lift hab)) ?_ ?_ μ e
  · rintro _ ⟨y, rfl⟩ g
    exact hf.1.2.2.2.2 hab y g
  · intro m
    obtain ⟨t, ht⟩ := hT m.2
    refine ⟨blockDiagonalConj hab t x, ?_⟩
    exact (UnipotentLiftFamily.mul_lift_mul_inv U
      (fun z hz y => by
        rw [(kpNumberFieldAdelicProjection_eq_one_iff D z).mp hz]
        exact (Subgroup.mem_center_iff.mp (D.cocycle.inl_mem_center z.left) y).symm)
      (Nat.pos_of_ne_zero (NeZero.ne n))
      (fun z hz => by
        rw [(kpNumberFieldAdelicProjection_eq_one_iff D z).mp hz, ← map_pow, hA, map_one])
      hab ht.symm x).symm

end Langlands.KazhdanPatterson
