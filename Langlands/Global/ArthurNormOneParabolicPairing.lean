import Langlands.Global.AdelicNormOneRadicalAverage
import Langlands.Global.ArthurTruncationL2Quotient
import Langlands.Global.ArthurTruncationParabolicPairing
import Langlands.Global.EisensteinConstantTerm.Bruhat

/-! # Unfolding proper parabolic terms on a norm-one quotient -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped Classical CategoryTheory.MonObj ENNReal Pointwise

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Global.ArthurTruncation

open GroupScheme AdelicGroupPoints

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]

local notation "A" => AdelicGroupPoints F G
local notation "H" => normOneSubgroup F G
local notation "R" => rationalSubgroup F G
local notation "Γ" => rationalNormOneSubgroup F G
local notation "μQ" => normOneRationalQuotientHaarMeasure F G

omit [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] in
/-- The rational subgroup of the norm-one group is the pullback of the ambient rational subgroup. -/
theorem mem_rationalNormOneSubgroup_iff_val (x : H) : x ∈ Γ ↔ x.val ∈ R := by
  constructor
  · rintro ⟨z, hz⟩
    exact ⟨z, congrArg Subtype.val hz⟩
  · rintro ⟨z, hz⟩
    exact ⟨z, Subtype.ext hz⟩

open AdelicSubgroupPoints in
set_option maxHeartbeats 600000 in
/-- A periodization with finite absolute integral unfolds on the norm-one quotient. If the
periodized function averages to zero along a normalized compact radical quotient, its integral
vanishes. A bound on the absolute sum at one representative of each rational coset suffices. -/
theorem integrable_periodize_normOne_and_integral_eq_zero (U : SubgroupFunctor G)
    [IsClosed (adelicPoints F G U : Set A)] [CompactSpace (RationalQuotient F G U)]
    (hU : adelicPoints F G U ≤ H) (Δ : Subgroup A) (hΔ : Δ ≤ R)
    (hUΔ : (∀ w ∈ AdelicSubgroupPoints.rationalSubgroup F G U,
      ((w : adelicPoints F G U) : A) ∈ Δ) ∧
      ∀ l ∈ Δ, ∀ w ∈ AdelicSubgroupPoints.rationalSubgroup F G U,
        ∃ w' ∈ AdelicSubgroupPoints.rationalSubgroup F G U,
          ((w' : adelicPoints F G U) : A) = l * w * l⁻¹)
    (hnorm : ∀ l ∈ Δ, ∀ w ∈ adelicPoints F G U, l * w * l⁻¹ ∈ adelicPoints F G U)
    {f : A → ℂ} (hf : Measurable f) (hinv : ∀ l ∈ Δ, ∀ x, f (l * x) = f x)
    (hμ : IsFiniteMeasure μQ)
    (hbound : ∃ B : ℝ≥0∞, B ≠ ∞ ∧ ∀ q : NormOneRationalQuotient F G,
      ∃ x : H, LeftCosetSpace.mk Γ x = q ∧
        (∑' c : EisensteinConstantTerm.AmbientCosets R Δ,
          ‖f ((c.out : R).val * x.val)‖ₑ) ≤ B)
    (hzero : ∀ x : H, ConstantTermComposition.average U f x.val = 0) :
    let s (q : NormOneRationalQuotient F G) := periodize R Δ f q.out.val
    Integrable s μQ ∧ ∫ q, s q ∂μQ = 0 := by
  intro s
  let Λ := Δ.comap (Subgroup.subtype H)
  have hΛΓ : Λ ≤ Γ := fun x hx => (mem_rationalNormOneSubgroup_iff_val x).mpr (hΔ hx)
  let hΓ := isDiscrete_rationalNormOneSubgroup F G
  let hΛ := hΓ.mono (show (Λ : Set H) ⊆ Γ from hΛΓ)
  let mH : Measure H := Measure.haar
  let D := LeftCosetSpace.fundamentalDomain Γ hΓ
  let Cosets := EisensteinConstantTerm.AmbientCosets R Δ
  let ρ (c : Cosets) : H := ⟨c.out.val, rationalSubgroup_le_normOneSubgroup F G c.out.property⟩
  have hρΓ (c : Cosets) : ρ c ∈ Γ := (mem_rationalNormOneSubgroup_iff_val _).mpr c.out.property
  have hρ (x : H) (hx : x ∈ Γ) : ∃! c, x * (ρ c)⁻¹ ∈ Λ :=
    RankinSelbergGlobal.Unfolding.existsUnique_cosetRep Δ R x.val
      ((mem_rationalNormOneSubgroup_iff_val x).mp hx)
  let fH : H → ℂ := f ∘ Subtype.val
  have hfH : Measurable fH := hf.comp continuous_subtype_val.measurable
  have hfΛ (l : Λ) (x : H) : fH (l.val * x) = fH x := hinv _ l.property _
  have hsumInv {E : Type} [AddCommMonoid E] [TopologicalSpace E] (a : ℂ → E)
      (l : Γ) (x : H) :
      (∑' c : Cosets, a (fH (ρ c * (l.val * x)))) = ∑' c : Cosets, a (fH (ρ c * x)) :=
    EisensteinConstantTerm.tsum_out_mul_left (P := Δ) (Gr := R) (g := a ∘ f)
      (fun g hg y => congrArg a (hinv g hg y))
      ((mem_rationalNormOneSubgroup_iff_val l.val).mp l.property) x.val
  obtain ⟨B, hB, hrep⟩ := hbound
  have hBound (x : H) : (∑' c : Cosets, ‖fH (ρ c * x)‖ₑ) ≤ B := by
    obtain ⟨y, hy, hBy⟩ := hrep (LeftCosetSpace.mk Γ x)
    have hδ := (LeftCosetSpace.mk_eq_mk_iff Γ y x).mp hy
    have he : (⟨x * y⁻¹, hδ⟩ : Γ).val * y = x := inv_mul_cancel_right x y
    rw [← he]
    exact (hsumInv (fun z => ‖z‖ₑ) ⟨x * y⁻¹, hδ⟩ y).le.trans hBy
  let : IsFiniteMeasure (LeftCosetSpace.haarQuotientMeasure Γ hΓ) := hμ
  have hfin : ∫⁻ x in D, ∑' c : Cosets, ‖fH (ρ c * x)‖ₑ ∂mH ≠ ∞ := by
    apply ne_top_of_le_ne_top (ENNReal.mul_ne_top hB (LeftCosetSpace.haar_fundamentalDomain_ne_top Γ hΓ))
    exact (lintegral_mono hBound).trans_eq (setLIntegral_const D B)
  obtain ⟨hIntOut, hInt, hEq⟩ := EisensteinConstantTerm.integral_unfold mH
    (LeftCosetSpace.measurableSet_fundamentalDomain Γ hΓ)
    (LeftCosetSpace.fundamentalDomain_unique Γ hΓ) ρ hρΓ hρ hfH hfΛ hfin
  let E := ⋃ c : Cosets, ρ c • D
  have hE := EisensteinConstantTerm.isFundamentalDomain_iUnion_smul hΛΓ
    (LeftCosetSpace.measurableSet_fundamentalDomain Γ hΓ)
    (LeftCosetSpace.fundamentalDomain_unique Γ hΓ) ρ hρΓ hρ mH
  have hIntE : IntegrableOn fH E mH :=
    (RankinSelbergGlobal.Unfolding.integrable_out_iff Λ hfH hfΛ mH E).mp hIntOut
  let : Countable Λ := LeftCosetSpace.countable_of_isDiscrete Λ hΛ
  have hDΛ := LeftCosetSpace.isFundamentalDomain Λ hΛ mH
  have hIntΛ := (hDΛ.integrableOn_iff hE hfΛ).mpr hIntE
  have hZero := setIntegral_normOneCompactAverage U hU Λ hΛ Δ (fun _ => Iff.rfl)
    hUΔ hnorm hf hinv hIntΛ hzero
  change ∫ x in LeftCosetSpace.fundamentalDomain Λ hΛ, fH x ∂mH = 0 at hZero
  rw [RankinSelbergGlobal.Unfolding.integral_out_eq Λ hfH hfΛ mH E,
    hE.setIntegral_eq hDΛ hfΛ, hZero] at hEq
  let S : H → ℂ := fun x => ∑' c : Cosets, fH (ρ c * x)
  have hS : Measurable S := Measurable.tsum fun _ => hfH.comp (measurable_const_mul _)
  have hSinv (l : Γ) (x : H) : S (l.val * x) = S x := hsumInv id l x
  change Integrable (fun q : LeftCosetSpace Γ => S q.out) (LeftCosetSpace.quotientMeasure Γ mH D) ∧
    ∫ q : LeftCosetSpace Γ, S q.out ∂LeftCosetSpace.quotientMeasure Γ mH D = 0
  exact ⟨(RankinSelbergGlobal.Unfolding.integrable_out_iff Γ hS hSinv mH D).mpr hInt,
    (RankinSelbergGlobal.Unfolding.integral_out_eq Γ hS hSinv mH D).trans hEq.symm⟩

end Langlands.Global.ArthurTruncation
