import Langlands.Covering.CentralCoverNormOneCuspidalPairing
import Langlands.Covering.CentralCoverParabolicPeriodVanishing
import Langlands.Global.AdelicProperEisensteinTestVanishing

/-! # A proper parabolic series paired with a covering cuspidal test -/

noncomputable section

universe u v

open AlgebraicGeometry CategoryTheory MeasureTheory
open scoped CategoryTheory.MonObj ENNReal Pointwise

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Covering.CentralCover

open Langlands.GroupScheme Langlands.Global AdelicGroupPoints LeftCosetSpace
open EisensteinConstantTerm

variable {F : Type u} [Field F] [NumberField F]
  {G P L U : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {E : Type v} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  {π : E →* AdelicGroupPoints F G} {σ : AdelicGroupPoints.rationalSubgroup F G →* E}
  (hπ : IsFiniteCentralCovering π) (hσ : IsRationalLift π σ)
  (p : P ⟶ G)

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩

local notation "E₁" => coverNormOneSubgroup π
local notation "A₁" => normOneSubgroup F G
local notation "Γ" => rationalNormOneSubgroup F G
local notation "Λ" => parabolicRationalNormOneSubgroup p
local notation "σ₁" => coverNormOneRationalLift hσ
local notation "Γ̃" => MonoidHom.range σ₁
local notation "Q̃" => CoverNormOneRationalQuotient hσ
local notation "Cosets" => AmbientCosets Γ Λ
local notation "proj" => coverNormOneProjection π
local notation "μE" => coverNormOneHaarMeasure hπ

/-- The tested proper parabolic series on the norm-one group of the covering. -/
def coverProperEisensteinTestSum (f ψ : E → ℂ) (m : E₁) : ℂ :=
  (∑' c : Cosets, f ((σ₁ c.out) * m).val) * starRingEnd ℂ (ψ m.val)

/-- The sum of the absolute values of the tested summands. -/
def coverProperEisensteinTestAbsoluteSum (f ψ : E → ℂ) (m : E₁) : ℝ≥0∞ :=
  ∑' c : Cosets, ‖f ((σ₁ c.out) * m).val * starRingEnd ℂ (ψ m.val)‖ₑ

variable [IsAffine U.X.left] [LocallyOfFiniteType U.X.hom]
  [IsAffine P.X.left] [LocallyOfFiniteType P.X.hom]
  [IsAffine L.X.left] [LocallyOfFiniteType L.X.hom]
  (l : L ⟶ P) (iU : U ⟶ P)
  [IsClosedImmersion p.hom.hom.left] [IsClosedImmersion (iU ≫ p).hom.hom.left]
  (jU : AdelicSubgroupPoints.adelicPoints F G (SubgroupFunctor.range (iU ≫ p)) →* E)
  (hjU : IsUnipotentLift π σ _ jU)

/-- With a uniform absolute tested sum bound on norm-one quotient representatives, the
proper parabolic series is integrable against the cusp test and its integral
over the covering norm-one rational quotient vanishes. -/
def CoverProperEisensteinTestVanishingStatement : Prop :=
  have := ‹IsClosedImmersion p.hom.hom.left›;
  have := ‹LocallyOfFiniteType U.X.hom›;
  have := ‹IsTopologicalGroup E›
  have := hjU
  IsConnectedReductive G → LeviSubgroup.IsGeometricUnipotentRadical iU →
    IsIso (subgroupMultiplication l iU) →
    IsFiniteMeasure (normOneRationalQuotientHaarMeasure F G) →
    IsFiniteMeasure (normOneRationalQuotientHaarMeasure F P) →
    IsFiniteMeasure (normOneRationalQuotientHaarMeasure F L) →
    ∀ f ψ : E → ℂ, Continuous f → Continuous ψ →
      (∀ r : AdelicGroupPoints.rationalSubgroup F G, r.val ∈ rationalImage F p →
        ∀ x, f (σ r * x) = f x) →
      (∀ n x, f (jU n * x) = f x) → IsLeftInvariantUnder σ.range ψ →
      coverSubgroupConstantTerm (iU ≫ p) jU ψ = 0 →
      (∃ (B : ℝ≥0∞), B ≠ ∞ ∧ ∀ x : Q̃, ∃ m : E₁,
        LeftCosetSpace.mk Γ̃ m = x ∧ coverProperEisensteinTestAbsoluteSum hσ p f ψ m ≤ B) →
      let pair := fun x : Q̃ => coverProperEisensteinTestSum hσ p f ψ x.out
      Integrable pair (coverNormOneQuotientMeasure hπ hσ) ∧
        ∫ x, pair x ∂coverNormOneQuotientMeasure hπ hσ = 0

set_option maxHeartbeats 1500000 in
theorem coverProperEisensteinTestVanishing :
    CoverProperEisensteinTestVanishingStatement hπ hσ p l iU jU hjU := by
  classical
  intro hG hU hsplit hGfin hPfin hLfin f ψ hf hψ hfP hfU hψG hψ0 hbound pair
  let := hπ.t2Space
  let := hπ.secondCountableTopology
  let : SecondCountableTopology E₁ := TopologicalSpace.Subtype.secondCountableTopology (E₁ : Set E)
  let := locallyCompactSpace_coverNormOneSubgroup hπ
  let := borelSpace_coverNormOneRationalQuotient hπ hσ
  let := isHaarMeasure_coverNormOneHaarMeasure hπ
  let := (coverNormOneQuotientMeasure_spec hπ hσ).2.2 hG
  let hΓ := isDiscrete_rationalNormOneSubgroup F G
  let hΛ := isDiscrete_parabolicRationalNormOneSubgroup p
  let hLiftDiscrete := isDiscrete_coverNormOneRationalLift hπ hσ
  let : Countable Γ̃ := LeftCosetSpace.countable_of_isDiscrete Γ̃ hLiftDiscrete
  let : Countable Γ := LeftCosetSpace.countable_of_isDiscrete Γ hΓ
  let : Countable Cosets := inferInstance
  have hle : (Λ : Subgroup A₁) ≤ Γ := by
    rintro _ ⟨_, ⟨z, rfl⟩, rfl⟩
    exact ⟨P.affinePointsTarget p _ z, (mapNormOne_rationalNormOne F P G p z).symm⟩
  let σΛ : Λ →* E₁ := (σ₁).comp (Subgroup.inclusion hle)
  let liftedParabolic := σΛ.range
  have hLiftedParabolicLe : liftedParabolic ≤ Γ̃ := by
    rintro _ ⟨r, rfl⟩
    exact ⟨Subgroup.inclusion hle r, rfl⟩
  let : Countable liftedParabolic := (Subgroup.inclusion_injective hLiftedParabolicLe).countable
  have hσΛ (r : Λ) : proj (σΛ r) = r.val :=
    coverNormOneProjection_rationalLift hσ (Subgroup.inclusion hle r)
  have hLiftP (r : Λ) : (σΛ r).val = σ (rationalNormOneSubgroupInclusion F G (Subgroup.inclusion hle r)) := rfl
  have hrP (r : Λ) : r.val.val ∈ rationalImage F p := by
    obtain ⟨_, ⟨z, rfl⟩, hz⟩ := r.property
    exact ⟨z, congrArg Subtype.val hz⟩
  let Φ (x : E) := f x * starRingEnd ℂ (ψ x)
  let Φ₁ (x : E₁) := Φ x.val
  have hΦc : Continuous Φ := hf.mul (Complex.continuous_conj.comp hψ)
  have hΦm : Measurable Φ₁ := (hΦc.comp continuous_subtype_val).measurable
  have hInv (r : liftedParabolic) (x : E₁) : Φ₁ (r.val * x) = Φ₁ x := by
    obtain ⟨_, r, rfl⟩ := r
    let r₀ := rationalNormOneSubgroupInclusion F G (Subgroup.inclusion hle r)
    change Φ ((σΛ r).val * x.val) = Φ x.val
    rw [hLiftP]
    exact congrArg₂ (fun a b : ℂ => a * starRingEnd ℂ b)
      (hfP r₀ (hrP r) x.val) (hψG _ ⟨r₀, rfl⟩ x.val)
  let ρ (c : Cosets) : E₁ := σ₁ c.out
  have hρmem (c : Cosets) : ρ c ∈ Γ̃ := ⟨c.out, rfl⟩
  have hReindex {Z : Type} [AddCommMonoid Z] [TopologicalSpace Z] (g : E₁ → Z)
      (hg : ∀ r : liftedParabolic, ∀ x : E₁, g (r.val * x) = g x) (r : Γ) (x : E₁) :
      (∑' c : Cosets, g (ρ c * (σ₁ r * x))) = ∑' c : Cosets, g (ρ c * x) := by
    let e := ambientRight (P := Λ) r
    conv_rhs => rw [← e.tsum_eq]
    refine tsum_congr fun c => ?_
    obtain ⟨t, ht, ht'⟩ := exists_out_ambientRight (P := Λ) r c
    have he : (e c).out = Subgroup.inclusion hle ⟨t, ht⟩ * c.out * r := Subtype.ext ht'
    change g (σ₁ c.out * (σ₁ r * x)) = g (σ₁ (e c).out * x)
    simp only [he, map_mul, mul_assoc]
    exact (hg ⟨σΛ ⟨t, ht⟩, ⟨⟨t, ht⟩, rfl⟩⟩ _).symm
  have hρ (x : E₁) (hx : x ∈ Γ̃) : ∃! c : Cosets, x * (ρ c)⁻¹ ∈ liftedParabolic := by
    obtain ⟨r, rfl⟩ := hx
    have he (c : Cosets) : σ₁ r * (ρ c)⁻¹ ∈ liftedParabolic ↔ r.val * (c.out : Γ).val⁻¹ ∈ Λ := by
      constructor
      · rintro ⟨t, ht⟩
        have ht' := congrArg proj ht
        rw [hσΛ, map_mul, map_inv, coverNormOneProjection_rationalLift,
          show proj (ρ c) = (c.out : Γ).val from coverNormOneProjection_rationalLift hσ c.out] at ht'
        change t.val = r.val * (c.out : Γ).val⁻¹ at ht'
        exact ht' ▸ t.property
      · intro hc
        refine ⟨⟨_, hc⟩, ?_⟩
        change σ₁ (r * c.out⁻¹) = σ₁ r * (σ₁ c.out)⁻¹
        rw [map_mul, map_inv]
    simpa only [he, RankinSelbergGlobal.Unfolding.cosetRep] using
      RankinSelbergGlobal.Unfolding.existsUnique_cosetRep Λ Γ r.val r.property
  have hψTrans (c : Cosets) (x : E₁) : ψ (ρ c * x).val = ψ x.val :=
    hψG _ ⟨rationalNormOneSubgroupInclusion F G c.out, rfl⟩ _
  have hterm (x : E₁) :
      coverProperEisensteinTestSum hσ p f ψ x = ∑' c, Φ₁ (ρ c * x) := by
    unfold coverProperEisensteinTestSum
    rw [← tsum_mul_right]
    exact tsum_congr fun c => by simp only [Φ₁, Φ, hψTrans, ρ]
  obtain ⟨B, hB, hBd⟩ := hbound
  have hBd' (x : E₁) : ∑' c, ‖Φ₁ (ρ c * x)‖ₑ ≤ B := by
    obtain ⟨m, hm, hM⟩ := hBd (LeftCosetSpace.mk Γ̃ x)
    have hδ : x * m⁻¹ ∈ Γ̃ := (LeftCosetSpace.mk_eq_mk_iff Γ̃ m x).mp hm
    obtain ⟨r, hr⟩ := hδ
    have hx : σ₁ r * m = x := by rw [hr, inv_mul_cancel_right]
    rw [← hx, hReindex (fun x => ‖Φ₁ x‖ₑ) (fun r x => congrArg enorm (hInv r x))]
    simpa only [coverProperEisensteinTestAbsoluteSum, Φ₁, Φ, hψTrans, ρ] using hM
  have hpc : Continuous proj := (isCoveringMap_coverNormOneProjection hπ).continuous
  let D := proj ⁻¹' LeftCosetSpace.fundamentalDomain Γ hΓ
  let D' := proj ⁻¹' LeftCosetSpace.fundamentalDomain Λ hΛ
  have hDₘ : MeasurableSet D := (measurableSet_fundamentalDomain Γ hΓ).preimage hpc.measurable
  have hD'ₘ : MeasurableSet D' := (measurableSet_fundamentalDomain Λ hΛ).preimage hpc.measurable
  have hDuniq := existsUnique_mul_mem_preimage (coverNormOneProjection_rationalLift hσ)
    (fundamentalDomain_unique Γ hΓ)
  have hD'uniq := existsUnique_mul_mem_preimage hσΛ (fundamentalDomain_unique Λ hΛ)
  have hD : IsFundamentalDomain Γ̃ D μE := IsFundamentalDomain.mk' hDₘ.nullMeasurableSet hDuniq
  have hD' : IsFundamentalDomain liftedParabolic D' μE := IsFundamentalDomain.mk' hD'ₘ.nullMeasurableSet hD'uniq
  have hμ : coverNormOneQuotientMeasure hπ hσ = quotientMeasure Γ̃ μE D :=
    discreteQuotientMeasure_eq Γ̃ hLiftDiscrete μE hD
  have hDfinite : μE D ≠ ∞ := by
    have h := (measure_lt_top (coverNormOneQuotientMeasure hπ hσ) Set.univ).ne
    rw [hμ, quotientMeasure, Measure.map_apply (measurable_mk _) MeasurableSet.univ, Set.preimage_univ,
      Measure.restrict_apply MeasurableSet.univ, Set.univ_inter] at h
    exact h
  have hfin : ∫⁻ m in D, ∑' c, ‖Φ₁ (ρ c * m)‖ₑ ∂μE ≠ ∞ := by
    apply ne_top_of_le_ne_top (ENNReal.mul_ne_top hB hDfinite)
    exact (lintegral_mono hBd').trans_eq (setLIntegral_const D B)
  obtain ⟨hIntOut, hInt, hEq⟩ := integral_unfold μE hDₘ hDuniq ρ hρmem hρ hΦm hInv hfin
  let A := ⋃ c, ρ c • D
  have hA := isFundamentalDomain_iUnion_smul hLiftedParabolicLe hDₘ hDuniq ρ hρmem hρ μE
  have hIntA : IntegrableOn Φ₁ A μE :=
    (RankinSelbergGlobal.Unfolding.integrable_out_iff liftedParabolic hΦm hInv μE A).mp hIntOut
  have hIntΛ := (hD'.integrableOn_iff hA hInv).2 hIntA
  have hCT : coverSubgroupConstantTerm (iU ≫ p) jU Φ = 0 := by
    funext x
    unfold coverSubgroupConstantTerm Φ
    simp_rw [hfU]
    rw [integral_const_mul, integral_conj]
    change f x * starRingEnd ℂ (coverSubgroupConstantTerm (iU ≫ p) jU ψ x) = _
    rw [hψ0, Pi.zero_apply, map_zero, mul_zero]
  have hZero :=
    coverParabolicPeriodVanishing hπ p l iU hσ jU hjU hU hsplit hGfin hPfin hLfin Φ hΦc
      (fun r hr x => by
        simp only [Φ, hfP r hr x, hψG _ ⟨r, rfl⟩ x]) hIntΛ hCT
  rw [RankinSelbergGlobal.Unfolding.integral_out_eq liftedParabolic hΦm hInv μE A,
    hA.setIntegral_eq hD' hInv, hZero] at hEq
  have hSInv (r : Γ̃) (x : E₁) : coverProperEisensteinTestSum hσ p f ψ (r.val * x) =
      coverProperEisensteinTestSum hσ p f ψ x := by
    obtain ⟨_, r, rfl⟩ := r
    rw [hterm, hterm]
    exact hReindex Φ₁ hInv r x
  have hSm : Measurable (coverProperEisensteinTestSum hσ p f ψ) := by
    rw [funext hterm]
    exact Measurable.tsum fun _ => hΦm.comp (measurable_const_mul _)
  have hPair : pair = LeftCosetSpace.lift Γ̃ (coverProperEisensteinTestSum hσ p f ψ) hSInv :=
    RankinSelbergGlobal.Unfolding.out_eq_lift Γ̃ _ _
  have hpairM : Measurable pair := hPair ▸ measurable_from_quotient.mpr hSm
  have hRep (m : E₁) : pair (LeftCosetSpace.mk Γ̃ m) = ∑' c, Φ₁ (ρ c * m) := by
    rw [hPair]
    exact hterm m
  rw [hμ]
  exact ⟨(integrable_quotientMeasure_iff Γ̃ μE D pair hpairM.aestronglyMeasurable).2
    (by simpa only [hRep] using hInt), by
      rw [integral_quotientMeasure Γ̃ μE D pair hpairM.aestronglyMeasurable]
      simpa only [hRep] using hEq.symm⟩

end Langlands.Covering.CentralCover
