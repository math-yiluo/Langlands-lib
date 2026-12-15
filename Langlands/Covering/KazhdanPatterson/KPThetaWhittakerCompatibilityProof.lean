import Langlands.Covering.KazhdanPatterson.KPPlaceSetSeparationProof
import Langlands.Covering.KazhdanPatterson.KPThetaWhittakerPlaceStepProof

/-!
# The compatibility of the coefficient functions from separation and the one-place step

`kpThetaWhittakerCompatibility` proves the compatibility in `S` of the coefficient functions
of Kazhdan and Patterson (*Metaplectic forms*, pp. 119–120, with the factor `T(S)` of the
Corrections). Separation by Jacquet integrals gives uniqueness at every sufficiently large `S`.
Iterating the one-place step from `S'` down to `S` gives a coefficient function at `S` by
restricting `T(S' \ S) c_{S'}` to `H̃_𝔸(S)` and extending by zero. Uniqueness then identifies
this function with `c_S`.
-/

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Filter _root_.MeasureTheory Langlands.Global Langlands.Covering.GenuineAutomorphic
open Langlands.GeneralLinear Langlands.Automorphic NumberField
open KTheory GlobalClassFieldTheory.Reciprocity
open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction

universe u v w

section Monotone

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n] {r : ℕ} {A : Type w}
  [CommGroup A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A)

omit [NeZero n] in
/-- `G̃_𝔸(S)` grows with `S`. -/
private theorem kpPlaceSetCover_le_of_subset {S S' : Finset (KTheory.NumberFieldPlace K)}
    (h : S ⊆ S') : kpPlaceSetCover D S ≤ kpPlaceSetCover D S' := by
  classical
  unfold kpPlaceSetCover kpAdelicLocalProduct
  refine Subgroup.map_mono ?_
  intro x hx
  have hx' : ∀ v, x v ∈ (if v ∈ S then ⊤ else D.liftedLevel v) := hx
  show ∀ v, x v ∈ (if v ∈ S' then ⊤ else D.liftedLevel v)
  intro v
  by_cases hv : v ∈ S'
  · simp [hv]
  · have hvS : v ∉ S := fun h' => hv (h h')
    simpa [hvS, hv] using hx' v

/-- `H̃_𝔸(S)` grows with `S`. -/
private theorem kpTorusPlaceSet_le_of_subset {S S' : Finset (KTheory.NumberFieldPlace K)}
    (h : S ⊆ S') :
    kpAdelicTorusPreimage D ⊓ kpPlaceSetCover D S ≤
      kpAdelicTorusPreimage D ⊓ kpPlaceSetCover D S' :=
  inf_le_inf_left _ (kpPlaceSetCover_le_of_subset D h)

end Monotone

section Reduction

variable {K : Type u} [Field K] [NumberField K] [CompactSpace (AdeleQuotient K)] {n : ℕ} [NeZero n]
  {r : ℕ} {A : Type w} [CommGroup A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A) (c : ℤ)
  [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]
  (hOpen : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension))
  (hπ : ∀ v, IsLocalHomeomorph (projection (D.localCocycle v)))
  (hA : ∀ a : A, a ^ n = 1) (σ : RationalGL K r →* D.cocycle.Extension)
  (hσ : ∀ γ, kpNumberFieldAdelicProjection D (σ γ) = AdelicGL.rational K r γ)
  (ε : A →* ℂˣ) (μ : @Measure (Adeles K) (borel (Adeles K)))

/-- Uniqueness of the coefficient functions: under the hypotheses of
`KPPlaceSetWhittakerSeparationProperties`, there is a finite set `S₀` of places such that any two
coefficient functions at a finite set `S ⊇ S₀` agree on `H̃_𝔸(S)`. The separating vectors for the
chosen representative `η₁` of the class of `η ∈ H̃_𝔸(S)` reduce the finite expansion to the single
term of that class, and the transformation law under `H̃_{*,𝔸}(S)` carries the equality from `η₁`
to `η`. -/
theorem kpThetaWhittakerCoefficientAt_eqOn_of_separation
    (hsep : KPPlaceSetWhittakerSeparationProperties D c hOpen hπ hA σ hσ ε μ)
    (ω : kpPowerCenterPreimage D c →* ℂˣ) (hω : IsKPEisensteinCharacter D c σ ε ω)
    (θ : (D.cocycle.Extension → ℂ) → D.cocycle.Extension → ℂ)
    (H : ∀ v, Subgroup (D.localCocycle v).Extension) (hH : IsKPLocalMaximalAbelianFamily D H)
    (hc : kpPowerCenterPreimage D c ≤ kpAdelicLocalProduct D H)
    (hB : kpAdelicLocalProduct D H ≤ borelPreimage (kpNumberFieldAdelicProjection D))
    (ω' : kpAdelicLocalProduct D H →* ℂˣ)
    (hω' : IsKPStarCharacter D c σ (kpAdelicLocalProduct D H) hc ω ω')
    (ψ : AddChar (Adeles K) Circle) (hψ : Continuous ψ)
    (hψK : ∀ a : K, ψ (algebraMap K (Adeles K) a) = 1) (hψ1 : ∃ x, ψ x ≠ 1) :
    ∃ S₀ : Finset (KTheory.NumberFieldPlace K), ∀ S, S₀ ⊆ S →
      ∀ cS₁ cS₂ : D.cocycle.Extension → ℂ,
        IsKPThetaWhittakerCoefficientAt D c hOpen hπ hA σ hσ μ ω θ H hB ω' ψ S cS₁ →
        IsKPThetaWhittakerCoefficientAt D c hOpen hπ hA σ hσ μ ω θ H hB ω' ψ S cS₂ →
        ∀ η ∈ kpAdelicTorusPreimage D ⊓ kpPlaceSetCover D S, cS₁ η = cS₂ η := by
  obtain ⟨S₀, hS₀⟩ := hsep ω hω H hH hc hB ω' hω' ψ hψ hψK hψ1
  refine ⟨S₀, fun S hS cS₁ cS₂ h₁ h₂ η hη => ?_⟩
  set q₀ : Quotient (QuotientGroup.rightRel
      ((kpAdelicLocalProduct D H ⊓ kpPlaceSetCover D S).subgroupOf
        (kpAdelicTorusPreimage D ⊓ kpPlaceSetCover D S))) :=
    Quotient.mk _ ⟨η, hη⟩ with hq₀
  -- separating vectors for the representative `η₁ = out q₀` of the class of `η`
  obtain ⟨f₀, hf₀, f, hf, hsum, hpure, hΛ, hvan⟩ :=
    hS₀ S hS (Quotient.out q₀).1 (Quotient.out q₀).2
  have e := (h₁.2.2 f₀ hf₀ f hf hsum hpure.1 hpure.2).symm.trans
    (h₂.2.2 f₀ hf₀ f hf hsum hpure.1 hpure.2)
  -- the Jacquet integral of `f` vanishes at the representatives of the other classes
  have hzero : ∀ q : Quotient (QuotientGroup.rightRel
        ((kpAdelicLocalProduct D H ⊓ kpPlaceSetCover D S).subgroupOf
          (kpAdelicTorusPreimage D ⊓ kpPlaceSetCover D S))), q ≠ q₀ →
      (letI := D.adelicTopology;
        kpPlaceSetWhittakerIntegral
          (kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ) μ ψ
          (kpPlaceSetCover D S : Set D.cocycle.Extension) f (Quotient.out q).1) = 0 := by
    intro q hq
    have hv := hvan (Quotient.out q).1 (Quotient.out q).2 ?_ 0
    · rwa [flatBorelFamily_zero] at hv
    · intro h hh heq
      apply hq
      rw [← Quotient.out_eq q, ← Quotient.out_eq q₀, Quotient.eq, QuotientGroup.rightRel_apply,
        Subgroup.mem_subgroupOf]
      simp only [Subgroup.coe_mul, Subgroup.coe_inv, heq, mul_inv_rev, mul_inv_cancel_left]
      exact inv_mem hh
  rw [finsum_eq_single _ q₀ (fun q hq => by rw [hzero q hq, mul_zero]),
    finsum_eq_single _ q₀ (fun q hq => by rw [hzero q hq, mul_zero])] at e
  have hc₀ : cS₁ (Quotient.out q₀).1 = cS₂ (Quotient.out q₀).1 :=
    mul_right_cancel₀ hΛ e
  -- `out q₀ = h η` with `h ∈ H̃_{*,𝔸}(S)`
  have hrel : η * (Quotient.out q₀).1⁻¹ ∈ kpAdelicLocalProduct D H ⊓ kpPlaceSetCover D S := by
    have := Quotient.out_eq q₀
    rw [hq₀, Quotient.eq, QuotientGroup.rightRel_apply, Subgroup.mem_subgroupOf] at this
    simpa using this
  set h : kpAdelicLocalProduct D H :=
    ⟨(Quotient.out q₀).1 * η⁻¹, by simpa [mul_inv_rev] using inv_mem (Subgroup.mem_inf.1 hrel).1⟩ with hh
  have hhS : (h : D.cocycle.Extension) ∈ kpPlaceSetCover D S := by
    simpa [mul_inv_rev] using inv_mem (Subgroup.mem_inf.1 hrel).2
  have hout : (h : D.cocycle.Extension) * η = (Quotient.out q₀).1 := by
    simp [hh]
  rw [← hout, h₁.2.1 h η hhS hη, h₂.2.1 h η hhS hη] at hc₀
  refine mul_left_cancel₀ ?_ hc₀
  exact inv_ne_zero (mul_ne_zero (Units.ne_zero _) (Units.ne_zero _))

open Classical in
/-- Iterating the one-place step: if for every finite `S ⊇ S₀` and `v ∉ S` the restriction to
`H̃_𝔸(S)` of `T_v c_{S ∪ {v}}` is a coefficient function at `S` whenever `c_{S ∪ {v}}` is one at
`S ∪ {v}`, then for every finite set `T` of places disjoint from `S ⊇ S₀` the restriction to
`H̃_𝔸(S)` of `T(T) c_{S ∪ T}` is a coefficient function at `S` whenever `c_{S ∪ T}` is one at
`S ∪ T`. -/
theorem isKPThetaWhittakerCoefficientAt_indicator_of_placeStep
    {ω : kpPowerCenterPreimage D c →* ℂˣ}
    {θ : (D.cocycle.Extension → ℂ) → D.cocycle.Extension → ℂ}
    {H : ∀ v, Subgroup (D.localCocycle v).Extension}
    {hB : kpAdelicLocalProduct D H ≤ borelPreimage (kpNumberFieldAdelicProjection D)}
    {ω' : kpAdelicLocalProduct D H →* ℂˣ} {ψ : AddChar (Adeles K) Circle}
    {S₀ : Finset (KTheory.NumberFieldPlace K)}
    (hstep : ∀ S, S₀ ⊆ S → ∀ v ∉ S, ∀ cS' : D.cocycle.Extension → ℂ,
      IsKPThetaWhittakerCoefficientAt D c hOpen hπ hA σ hσ μ ω θ H hB ω' ψ (insert v S) cS' →
      IsKPThetaWhittakerCoefficientAt D c hOpen hπ hA σ hσ μ ω θ H hB ω' ψ S
        (Set.indicator
          ((kpAdelicTorusPreimage D ⊓ kpPlaceSetCover D S : Subgroup D.cocycle.Extension) :
            Set D.cocycle.Extension)
          fun η => kpWhittakerCorrection r {v} * cS' η))
    (T : Finset (KTheory.NumberFieldPlace K)) :
    ∀ S, S₀ ⊆ S → Disjoint S T → ∀ cST : D.cocycle.Extension → ℂ,
      IsKPThetaWhittakerCoefficientAt D c hOpen hπ hA σ hσ μ ω θ H hB ω' ψ (S ∪ T) cST →
      IsKPThetaWhittakerCoefficientAt D c hOpen hπ hA σ hσ μ ω θ H hB ω' ψ S
        (Set.indicator
          ((kpAdelicTorusPreimage D ⊓ kpPlaceSetCover D S : Subgroup D.cocycle.Extension) :
            Set D.cocycle.Extension)
          fun η => kpWhittakerCorrection r T * cST η) := by
  induction T using Finset.induction_on with
  | empty =>
    intro S _ _ cST h
    rw [Finset.union_empty] at h
    convert h using 1
    funext η
    by_cases hη : η ∈ kpAdelicTorusPreimage D ⊓ kpPlaceSetCover D S
    · rw [Set.indicator_of_mem (SetLike.mem_coe.2 hη)]
      simp [kpWhittakerCorrection]
    · rw [Set.indicator_of_notMem (fun h' => hη (SetLike.mem_coe.1 h')), h.1 η hη]
  | insert v T₀ hv ih =>
    intro S hS hdisj cST h
    rw [Finset.disjoint_insert_right] at hdisj
    rw [Finset.union_insert] at h
    have hvS : v ∉ S ∪ T₀ := by
      rw [Finset.mem_union, not_or]
      exact ⟨hdisj.1, hv⟩
    have h' := ih S hS hdisj.2 _
      (hstep (S ∪ T₀) (hS.trans Finset.subset_union_left) v hvS cST h)
    convert h' using 1
    funext η
    by_cases hη : η ∈ kpAdelicTorusPreimage D ⊓ kpPlaceSetCover D S
    · have hη' : η ∈ kpAdelicTorusPreimage D ⊓ kpPlaceSetCover D (S ∪ T₀) :=
        kpTorusPlaceSet_le_of_subset D Finset.subset_union_left hη
      rw [Set.indicator_of_mem (SetLike.mem_coe.2 hη), Set.indicator_of_mem (SetLike.mem_coe.2 hη),
        Set.indicator_of_mem (SetLike.mem_coe.2 hη')]
      unfold kpWhittakerCorrection
      rw [Finset.prod_insert hv, Finset.prod_singleton]
      ring
    · rw [Set.indicator_of_notMem (fun h' => hη (SetLike.mem_coe.1 h')),
        Set.indicator_of_notMem (fun h' => hη (SetLike.mem_coe.1 h'))]

open Classical in
/-- The compatibility of the coefficient functions in `S` (Kazhdan and Patterson, pp. 119–120, as
corrected) follows from the separation of the Jacquet integrals and the one-place step: for
`S₀ ⊆ S ⊆ S'` with `S₀` large, `T(S' \ S) c_{S'}` restricted to `H̃_𝔸(S)` is a coefficient
function at `S`, hence equal to `c_S` on `H̃_𝔸(S)`, and `T(S') = T(S) T(S' \ S)`. -/
theorem kpThetaWhittakerCompatibilityProperties_of_separation_of_placeStep
    (hsep : KPPlaceSetWhittakerSeparationProperties D c hOpen hπ hA σ hσ ε μ)
    (hstep : KPThetaWhittakerPlaceStepProperties D c hOpen hπ hA σ hσ ε μ) :
    KPThetaWhittakerCompatibilityProperties D c hOpen hπ hA σ hσ ε μ := by
  intro ω l hω hl hex χ hχ Λ hΛ Eis U hEis hmero θ hθ H hH hc hB ω' hω' ψ hψ hψK hψ1
  obtain ⟨S₁, hS₁⟩ := kpThetaWhittakerCoefficientAt_eqOn_of_separation D c hOpen hπ hA σ hσ ε μ
    hsep ω hω θ H hH hc hB ω' hω' ψ hψ hψK hψ1
  obtain ⟨S₂, hS₂⟩ := hstep ω l hω hl hex χ hχ Λ hΛ Eis U hEis hmero θ hθ H hH hc hB ω' hω' ψ hψ
    hψK hψ1
  refine ⟨S₁ ∪ S₂, fun S S' hS hSS' cS cS' h h' η hη => ?_⟩
  have hT := isKPThetaWhittakerCoefficientAt_indicator_of_placeStep D c hOpen hπ hA σ hσ μ hS₂
    (S' \ S) S (Finset.subset_union_right.trans hS) Finset.disjoint_sdiff cS'
    (by rwa [Finset.union_sdiff_of_subset hSS'])
  rw [hS₁ S (Finset.subset_union_left.trans hS) cS _ h hT η hη,
    Set.indicator_of_mem (SetLike.mem_coe.2 hη)]
  have hTS : kpWhittakerCorrection r S' =
      kpWhittakerCorrection r S * kpWhittakerCorrection r (S' \ S) := by
    unfold kpWhittakerCorrection
    rw [← Finset.prod_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hSS']
  rw [hTS]
  ring

end Reduction

/-- The compatibility `KPThetaWhittakerCompatibilityStatement` on the number field cover follows
from the separation `KPPlaceSetWhittakerSeparationStatement` and the one-place step
`KPThetaWhittakerPlaceStepStatement`. -/
theorem kpThetaWhittakerCompatibilityStatement_of_separation_of_placeStep
    (hsep : KPPlaceSetWhittakerSeparationStatement.{u})
    (hstep : KPThetaWhittakerPlaceStepStatement.{u}) :
    KPThetaWhittakerCompatibilityStatement.{u} := by
  intro K _ _ _ n _ hζ r c hc ρ J hJ s hs hcoeff hTor _ _ hOpen hπ ε μ hε hμ
  exact kpThetaWhittakerCompatibilityProperties_of_separation_of_placeStep _ _ _ _ _ _ _ _ _
    (hsep K n hζ r c hc ρ J hJ s hs hcoeff hTor hOpen hπ ε μ hε hμ)
    (hstep K n hζ r c hc ρ J hJ s hs hcoeff hTor hOpen hπ ε μ hε hμ)

/-- With the separation proved (`kpPlaceSetWhittakerSeparation`), the compatibility
`KPThetaWhittakerCompatibilityStatement` follows from the one-place step
`KPThetaWhittakerPlaceStepStatement` alone. -/
theorem kpThetaWhittakerCompatibilityStatement_of_placeStep
    (hstep : KPThetaWhittakerPlaceStepStatement.{u}) :
    KPThetaWhittakerCompatibilityStatement.{u} :=
  kpThetaWhittakerCompatibilityStatement_of_separation_of_placeStep
    kpPlaceSetWhittakerSeparation hstep

/-- For sufficiently large nested sets of places, the coefficient functions multiplied by
the correction factors agree on the torus for the smaller set. -/
theorem kpThetaWhittakerCompatibility : KPThetaWhittakerCompatibilityStatement.{u} :=
  kpThetaWhittakerCompatibilityStatement_of_placeStep kpThetaWhittakerPlaceStep

end Langlands.KazhdanPatterson
