import Langlands.Covering.KazhdanPatterson.KPIntertwiningFiniteLevel
import Langlands.Covering.KazhdanPatterson.KPStarInverseTransferProof

/-! # Finite transfer of height-normalized intertwining integrals -/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Filter MeasureTheory Langlands.Global Langlands.GeneralLinear NumberField
open Langlands.Covering.GenuineAutomorphic
open NormalizedTwoCocycle.Extension (projection)
open scoped Classical _root_.Topology

attribute [local instance] trivialCoefficientAction

universe u v

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n] {r : ℕ}
  {A : Type v} [CommGroup A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A) (c : ℤ)
  [∀ q, TopologicalSpace (D.localCocycle q).Extension]
  [∀ q, IsTopologicalGroup (D.localCocycle q).Extension]
  (hOpen : ∀ᶠ q in cofinite, IsOpen (D.liftedLevel q : Set (D.localCocycle q).Extension))
  (hπ : ∀ q, IsLocalHomeomorph (projection (D.localCocycle q)))
  (hA : ∀ a : A, a ^ n = 1) (σ : RationalGL K r →* D.cocycle.Extension)
  (hσ : ∀ γ, kpNumberFieldAdelicProjection D (σ γ) = AdelicGL.rational K r γ)

local notation "E" => D.cocycle.Extension
local notation "π" => kpNumberFieldAdelicProjection D
local notation "S₀" => kpRationalPowerCenterSubgroup D c σ
local notation "P" => kpPowerCenterPreimage D c
local notation "T" => kpAdelicTorusPreimage D
local notation "V" => Fin r → ℂ
local notation "Γ" => kpEisensteinSections D c σ hOpen hπ hA hσ
local notation "diag" => σ.comp (GroupScheme.GeneralLinear.diagonalMatrixUnits K)

/-- Every height-normalized intertwining integral of a flat family is recovered
from its average on a star subgroup by a sum on a finite set of rational cosets
that is independent of the flat parameter. -/
def KPNormalizedIntertwiningTransferStatement : Prop :=
  letI := D.adelicTopology
  ∀ (μ : @Measure (Adeles K) (borel (Adeles K))), IsCovolumeOneAdeleHaar μ →
  ∀ (w : Equiv.Perm (Fin r)) (ω ω₁ : P →* ℂˣ),
    IsConjugateCharacter (σ (GroupScheme.GeneralLinear.permGL K w)) ω ω₁ →
  ∀ (χ₀ : S₀ →* ℂˣ), IsKPRationalExtension D c σ ω₁ χ₀ →
  ∀ (H : Subgroup E) (χ : H →* ℂˣ)
    (d : IsKPTorusStoneVonNeumannDatum π T S₀ H P (kpCoefficientSubgroup D) χ₀ χ),
    letI : MeasurableSpace (H ⧸ Subgroup.subgroupOf S₀ H) := borel _
    CompactSpace (H ⧸ Subgroup.subgroupOf S₀ H) →
    ∀ μ' : Measure (H ⧸ Subgroup.subgroupOf S₀ H), IsProbabilityMeasure μ' →
      SMulInvariantMeasure H (H ⧸ Subgroup.subgroupOf S₀ H) μ' →
    ∀ f ∈ Γ ω, ∀ g : E,
      let M (ν : V) := kpNormalizedIntertwining D hOpen hπ hA σ hσ μ w (flatBorelFamily π f ν) ν
      let term (ν : V) (q : (Fin r → Kˣ) ⧸ H.comap diag) :=
        kpSectionAverage π H S₀ (d.H_le.trans (kpAdelicTorusPreimage_le_borelPreimage D)) χ μ'
          (M ν) (diag q.out * g)
      ∃ F : Finset ((Fin r → Kˣ) ⧸ H.comap diag),
        ∀ ν, (∀ q ∉ F, term ν q = 0) ∧ (∑ q ∈ F, term ν q) = M ν g

theorem kpNormalizedIntertwiningTransfer :
    KPNormalizedIntertwiningTransferStatement D c hOpen hπ hA σ hσ := by
  let := D.adelicTopology
  let := D.adelic_isTopologicalGroup hOpen
  intro μ hμ w ω ω₁ hw χ₀ hχ₀ H χ d hComp μ' hProb hInv f hf g M term
  let := hComp
  let : MeasurableSpace (H ⧸ Subgroup.subgroupOf S₀ H) := borel _
  let := hProb
  let := hInv
  let : BorelSpace (H ⧸ Subgroup.subgroupOf S₀ H) := ⟨rfl⟩
  let U := kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ
  have hp := kpNumberFieldAdelicProjection_continuous D hOpen hπ
  have hM (ν : V) (x : E) :
      borelFlatIntertwiningInCompactPicture U μ w ν f x = M ν x := by
    obtain ⟨t, ht⟩ := exists_isBorelIwasawaDiagonal (π x)
    rw [borelFlatIntertwiningInCompactPicture_eq U μ w ν f ht,
      borelIntertwiningIntegral_eq_mul_kpNormalizedIntertwining D hOpen hπ hA σ hσ μ w
        (flatBorelFamily π f ν) ν ht]
    change (borelHeightCharacter (ν ∘ w.symm) t)⁻¹ *
      (borelHeightCharacter (ν ∘ w.symm) t * M ν x) = M ν x
    rw [← mul_assoc, inv_mul_cancel₀ (borelHeightCharacter_ne_zero _ _), one_mul]
  have hlevel : ∀ᶠ k in 𝓝 (1 : E), AdelicGL.infinite K r (π k) = 1 →
      ∀ ν x, M ν (x * k) = M ν x := by
    filter_upwards [hf.1.2.2.1, eventually_mem_standardCompact hp] with k hk hstd hinf ν x
    have htranslate : (fun y => f (y * k)) = f := funext (hk hinf)
    simpa only [htranslate, hM] using
      (borelFlatIntertwiningInCompactPicture_comp_right_of_mem_standardCompact U μ w ν f x
        (hstd hinf)).symm
  let hTB := kpAdelicTorusPreimage_le_borelPreimage D
  let R : (Fin r → Kˣ) →* S₀ := MonoidHom.codRestrict diag S₀
    (fun t => Subgroup.mem_sup_left ⟨t, rfl⟩)
  let lift : (Fin r → Kˣ) →* T := (Subgroup.inclusion d.S_le).comp R
  have hR (t : Fin r → Kˣ) : χ₀ (R t) = 1 := hχ₀.2 t (R t) rfl
  have hS (s : S₀) : ∃ t : Fin r → Kˣ, ∃ z ∈ P, (s : E) = (R t : E) * z :=
    exists_eq_mul_of_mem_kpRationalPowerCenterSubgroup D c σ hσ s.2
  have hδ (t : Fin r → Kˣ) : borelHalfModulus π ⟨lift t, hTB (lift t).2⟩ = 1 :=
    borelHalfModulus_eq_one_of_map_eq_rational _ t (hσ _)
  have hlaw (ν : V) (s : S₀) (x : E) :
      M ν (s * x) = kpSectionFactor π S₀ (d.S_le.trans hTB) χ₀ s * M ν x := by
    obtain ⟨hm, hrat⟩ := isBorelInducedLaw_kpNormalizedIntertwining D c hOpen hπ hA σ hσ μ
      hμ w hw hf (isFlatBorelFamily_flatBorelFamily π f) ν
    exact kp_mul_of_mem_rationalPowerCenterSubgroup D c σ hσ ω₁ S₀ d.P_le_S
      (d.S_le.trans hTB) χ₀ hχ₀.1 hχ₀.2 hrat hm.1 s s.2 x
  exact kpSectionAverageUniformInverse (d := d) (R := R) μ' V hp le_rfl hTB hR hS hδ M
    hlevel hlaw g

end Langlands.KazhdanPatterson
