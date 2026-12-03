import Langlands.Global.AdelicTwistedPairingCone
import Langlands.Global.AdelicRegularizedTruncatedInnerProduct
import Langlands.Global.AdelicRelativeTruncationGammaTermUnfolding
import Langlands.Global.LeftCosetUnfoldingBound
import Langlands.Global.EisensteinConstantTerm.UnfoldingAdelic

/-! # The integrand of the twisted integrals of truncated forms

Lapid 2011, §5.2 (p.320): the `Q`-term of the `ω`-twisted integral `I_P(φ, ψ, τ̂_P, T, ω)` is the
integral over `Q(F) \ G(𝔸)¹` of `twistedPairingIntegrand`. This module proves the measure-theoretic
facts needed before any estimate:

* `twistedPairingIntegrand_rationalParabolic_mul`: the integrand is left invariant under `Q(F)`;
* `measurable_twistedPairingIntegrand`: it is measurable;
* `integrable_parabolicNormOneQuotientMeasure`: on `Q(F) \ G(𝔸)¹`, a measurable left invariant
  function is integrable for the quotient of any Haar measure `μ₁` as soon as its lintegral for
  the quotient of the canonical Haar measure is finite;
* `parabolicNormOneSubgroup_eq_familyParabolic`: the subgroup `Q(F)` of `G(𝔸)¹` used by
  `twistedTruncatedInnerProduct` is the rational subgroup of the parabolic `P_Q` of the canonical
  standard parabolic family. -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Classical ENNReal

set_option autoImplicit false

namespace Langlands.Global.ArthurTruncation

open Langlands.GroupScheme Langlands.GroupScheme.RealTorusSpace AdelicGroupPoints
  ArthurParabolicSpaces

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  [LocallyOfFiniteType G.X.hom] {T : CommGroupScheme (Spec (CommRingCat.of F))}
  {i : T.toGrp ⟶ G} [Mono i.hom.hom.left] {ν : cocharacterLattice T}
  (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i)
  (hν : IsGenericCocharacter i ν) (D : RelativeRootReflectionData i)
  {K : Subgroup (AdelicGroupPoints F G)} (hK : IsIwasawaCompact (Standard.parabolicHom i ν ∅) K)
  (hρ : Function.Bijective (restrictToTorus F i ν ∅))

local notation "Roots" => characterLattice T
local notation "Δ" => simpleRelativeRoots i ν
local notation "Points" => AdelicGroupPoints F G
local notation "Pᵣ[" J "]" => parabolicRationalSubgroup F (Standard.parabolicHom i ν J)
local notation "𝓕" => StandardParabolicFamily.ofMaximalSplitTorus hG i hi ν hν

section Invariance

omit [LocallyOfFiniteType G.X.hom] in
include hν in
/-- `H_Q(γ x) = H_Q(x)` for `γ ∈ Q(F)`, where `Δ_0^Q = J` and `H_Q` is the projection of the height
`H_0` to `𝔞_Q`. -/
theorem levelProjection_height_rationalParabolic_mul {J : Set Roots} (hJ : J ⊆ Δ)
    (a : rationalSubgroup F G) (ha : a ∈ Pᵣ[J]) (x : Points) :
    ArthurRelative.levelProjection hG hi ν D J (height hi hK hρ ((a : Points) * x)) =
      ArthurRelative.levelProjection hG hi ν D J (height hi hK hρ x) := by
  have hv := height_sub_mem_parabolicCorootSpan hG hi hν D hK hρ hJ a ha x
  have hp : ArthurRelative.levelProjection hG hi ν D J
      (height hi hK hρ ((a : Points) * x) - height hi hK hρ x) = 0 := by
    rw [← ArthurRelative.levelProjection_eq_projectionOnto hG hi hν D hJ,
      Submodule.projectionOnto_apply_of_mem_right _ hv]
    rfl
  rwa [map_sub, sub_eq_zero] at hp

include hν in
/-- **The integrand of the `Q`-term of `I_P` is left invariant under `Q(F)`**, for `φ`, `ψ` left
invariant under `Q(F)`: the relative truncations `Λ^{T,Q}` preserve this invariance, `H_Q` is
invariant, and `τ_Q^P`, `τ̂_P` only depend on `H_Q` (on `H_P` for `τ̂_P`, invariant under
`P(F) ⊇ Q(F)`). -/
theorem twistedPairingIntegrand_rationalParabolic_mul {SQ SP : Finset Roots} (hQP : SQ ⊆ SP)
    (hSP : SP ⊆ simpleFinset ν hG hi) (Tp : V T) (ω : V T →ₗ[ℝ] ℂ) {φ ψ : Points → ℂ}
    (hφ : ∀ a ∈ Pᵣ[(SQ : Set Roots)], ∀ x, φ ((a : Points) * x) = φ x)
    (hψ : ∀ a ∈ Pᵣ[(SQ : Set Roots)], ∀ x, ψ ((a : Points) * x) = ψ x)
    (a : rationalSubgroup F G) (ha : a ∈ Pᵣ[(SQ : Set Roots)]) (x : Points) :
    twistedPairingIntegrand hG hi D hK hρ SQ SP Tp ω φ ψ ((a : Points) * x) =
      twistedPairingIntegrand hG hi D hK hρ SQ SP Tp ω φ ψ x := by
  have hSPΔ : (SP : Set Roots) ⊆ Δ := fun β hβ => (mem_simpleFinset hG hi).mp (hSP hβ)
  have hSQΔ : (SQ : Set Roots) ⊆ Δ := fun β hβ => hSPΔ (hQP hβ)
  have haP : a ∈ Pᵣ[(SP : Set Roots)] :=
    parabolicRationalSubgroup_mono hG hi hν (Finset.coe_subset.mpr hQP) hSPΔ ha
  have h1 : relativeTruncation hG hi D hK hρ SQ Tp φ ((a : Points) * x) =
      relativeTruncation hG hi D hK hρ SQ Tp φ x :=
    relativeTruncation_rationalParabolic_mul hG hi hν D hK hρ Tp hSQΔ hφ ⟨a, ha⟩ x
  have h2 : relativeTruncation hG hi D hK hρ SQ Tp ψ ((a : Points) * x) =
      relativeTruncation hG hi D hK hρ SQ Tp ψ x :=
    relativeTruncation_rationalParabolic_mul hG hi hν D hK hρ Tp hSQΔ hψ ⟨a, ha⟩ x
  unfold twistedPairingIntegrand
  rw [h1, h2, levelProjection_height_rationalParabolic_mul hG hi hν D hK hρ hSQΔ a ha x,
    tau_rationalParabolic_mul hG hi hν D hK hρ hSQΔ hSPΔ Tp a ha x,
    tauHat_rationalParabolic_mul hG hi hν D hK hρ hSPΔ subset_rfl Tp a haP x]

end Invariance

section Measurability

omit [LocallyOfFiniteType G.X.hom] [Mono i.hom.hom.left] in
/-- Every complex valued real linear form applied to `H_0` is continuous. -/
theorem continuous_complexLinear_height (L : V T →ₗ[ℝ] ℂ) :
    Continuous fun g => L (height hi hK hρ g) := by
  have h1 := continuous_linear_height hi hK hρ (Complex.reLm.comp L)
  have h2 := continuous_linear_height hi hK hρ (Complex.imLm.comp L)
  have he : (fun g => L (height hi hK hρ g)) = fun g =>
      ((Complex.reLm.comp L (height hi hK hρ g) : ℝ) : ℂ) +
        ((Complex.imLm.comp L (height hi hK hρ g) : ℝ) : ℂ) * Complex.I := by
    funext g
    simp [Complex.re_add_im]
  rw [he]
  exact (Complex.continuous_ofReal.comp h1).add
    ((Complex.continuous_ofReal.comp h2).mul continuous_const)

/-- `x ↦ τ_{P_1}^{P_2}(H_0(x) − T)` is measurable. -/
theorem measurable_tau_relative (J₁ : Set Roots) {J₂ : Set Roots} (hJ₂ : J₂ ⊆ Δ) (Tp : V T) :
    Measurable fun g => (ArthurRelative.tau hG hi ν D J₁ J₂ (height hi hK hρ g - Tp) : ℂ) := by
  simp only [ArthurRelative.tau_eq hG hi D J₁ hJ₂, Int.cast_ite, Int.cast_one, Int.cast_zero]
  apply Measurable.ite _ measurable_const measurable_const
  have hI : (J₂ \ J₁).Finite :=
    (hi.isSplitSubtorus.1.finite_simpleRelativeRoots i ν).subset (Set.sdiff_subset.trans hJ₂)
  have heq : {x : Points | ∀ β ∈ J₂ \ J₁,
      0 < eval T β (ArthurRelative.levelProjection hG hi ν D J₁ (height hi hK hρ x - Tp))} =
      ⋂ β ∈ J₂ \ J₁, {x | 0 < eval T β
        (ArthurRelative.levelProjection hG hi ν D J₁ (height hi hK hρ x - Tp))} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_iInter]
  change MeasurableSet {x : Points | ∀ β ∈ J₂ \ J₁,
    0 < eval T β (ArthurRelative.levelProjection hG hi ν D J₁ (height hi hK hρ x - Tp))}
  rw [heq]
  refine MeasurableSet.biInter hI.countable fun β _ => ?_
  have hc : Continuous fun x =>
      eval T β (ArthurRelative.levelProjection hG hi ν D J₁ (height hi hK hρ x - Tp)) := by
    simp only [map_sub]
    exact (continuous_linear_height hi hK hρ
      ((eval T β).comp (ArthurRelative.levelProjection hG hi ν D J₁))).sub continuous_const
  exact (isOpen_lt continuous_const hc).measurableSet

include hν in
/-- **The integrand of the `Q`-term of `I_P` is measurable**, for measurable `φ`, `ψ` left
invariant under the rational points of the unipotent radicals of the standard parabolic subgroups
contained in `Q`. -/
theorem measurable_twistedPairingIntegrand {SQ SP : Finset Roots} (hQP : SQ ⊆ SP)
    (hSP : SP ⊆ simpleFinset ν hG hi) (Tp : V T) (ω : V T →ₗ[ℝ] ℂ) {φ ψ : Points → ℂ}
    (hφm : Measurable φ) (hψm : Measurable ψ)
    (hφ : ∀ S ⊆ SQ, ∀ r ∈ rationalImage F (Standard.unipotentHom i ν (S : Set Roots)), ∀ g,
      φ (r * g) = φ g)
    (hψ : ∀ S ⊆ SQ, ∀ r ∈ rationalImage F (Standard.unipotentHom i ν (S : Set Roots)), ∀ g,
      ψ (r * g) = ψ g) :
    Measurable (twistedPairingIntegrand hG hi D hK hρ SQ SP Tp ω φ ψ) := by
  have hSPΔ : (SP : Set Roots) ⊆ Δ := fun β hβ => (mem_simpleFinset hG hi).mp (hSP hβ)
  have hSQ : SQ ⊆ simpleFinset ν hG hi := hQP.trans hSP
  have hexp : Measurable fun x => Complex.exp (ω (ArthurRelative.levelProjection hG hi ν D
      (SQ : Set Roots) (height hi hK hρ x))) :=
    Complex.measurable_exp.comp (continuous_complexLinear_height hi hK hρ
      (ω.comp (ArthurRelative.levelProjection hG hi ν D (SQ : Set Roots)))).measurable
  unfold twistedPairingIntegrand
  exact ((((measurable_relativeTruncation hG hi hν D hK hρ hSQ Tp hφm hφ).mul
    (Complex.continuous_conj.measurable.comp
      (measurable_relativeTruncation hG hi hν D hK hρ hSQ Tp hψm hψ))).mul hexp).mul
    (measurable_tau_relative hG hi D hK hρ _ hSPΔ Tp)).mul
    (measurable_tauHat_relative hG hi D hK hρ _ subset_rfl Tp)

end Measurability

section Quotient

omit [Mono i.hom.hom.left] in
/-- **Integrability on `Q(F) \ G(𝔸)¹`.** Let `μ₁` be a Haar measure on `G(𝔸)¹` and `f` a
measurable function on `G(𝔸)¹`, left invariant under `Q(F)` (`Δ_0^Q = J`). If the lintegral of
`‖f(q.out)‖` over `Q(F) \ G(𝔸)¹` for the quotient of the canonical Haar measure is finite, then
`q ↦ f(q.out)` is integrable for the quotient measure of `μ₁`
(`parabolicNormOneQuotientMeasure`), a constant multiple of the former. -/
theorem integrable_parabolicNormOneQuotientMeasure (J : Set Roots)
    (μ₁ : Measure (normOneSubgroup F G)) [μ₁.IsHaarMeasure] {f : normOneSubgroup F G → ℂ}
    (hf : Measurable f) (hinv : ∀ c ∈ parabolicNormOneSubgroup i ν J, ∀ g, f (c * g) = f g)
    (hfin : ∫⁻ q, ‖f q.out‖ₑ ∂(LeftCosetSpace.haarQuotientMeasure
      (parabolicNormOneSubgroup i ν J) (isDiscrete_parabolicNormOneSubgroup i ν J)) < ∞) :
    Integrable (fun q => f q.out) (parabolicNormOneQuotientMeasure i ν J μ₁) := by
  set s := Measure.haarScalarFactor μ₁ (Measure.haar : Measure (normOneSubgroup F G))
  have hμs : μ₁ = s • (Measure.haar : Measure (normOneSubgroup F G)) :=
    Measure.isMulLeftInvariant_eq_smul μ₁ Measure.haar
  have hdisc : parabolicNormOneQuotientMeasure i ν J μ₁ =
      s • LeftCosetSpace.haarQuotientMeasure (parabolicNormOneSubgroup i ν J)
        (isDiscrete_parabolicNormOneSubgroup i ν J) := by
    unfold parabolicNormOneQuotientMeasure LeftCosetSpace.haarQuotientMeasure
      LeftCosetSpace.discreteQuotientMeasure LeftCosetSpace.quotientMeasure
    rw [hμs, Measure.restrict_smul, Measure.map_smul]
    exact (LeftCosetSpace.measurable_mk _).aemeasurable
  rw [hdisc]
  exact Integrable.smul_measure (c := (s : ℝ≥0∞))
    ⟨(Langlands.Global.measurable_comp_out _ _ hf hinv).aestronglyMeasurable, hfin⟩
    ENNReal.coe_ne_top

include hν in
/-- For `S ⊆ Δ_0`, the subgroup `parabolicNormOneSubgroup i ν S` of `G(𝔸)¹` (rational points of
`G` lying in `P_S(F)`) is the image of the norm-one rational points of the parabolic `P_S` of the
canonical standard parabolic family (`parabolicRationalNormOneSubgroup`). -/
theorem parabolicNormOneSubgroup_eq_familyParabolic [IsAffine G.X.left] {S : Finset Roots}
    (hS : S ⊆ simpleFinset ν hG hi) :
    parabolicNormOneSubgroup i ν (S : Set Roots) =
      parabolicRationalNormOneSubgroup ((𝓕).p ((𝓕).finsetIndex S)) := by
  ext x
  have h1 : x ∈ parabolicRationalNormOneSubgroup ((𝓕).p ((𝓕).finsetIndex S)) ↔
      (x : Points) ∈ rationalImage F ((𝓕).p ((𝓕).finsetIndex S)) := by
    constructor
    · rintro ⟨_, ⟨q, rfl⟩, rfl⟩
      exact ⟨q, rfl⟩
    · rintro ⟨q, hq⟩
      exact ⟨rationalNormOne F _ q, ⟨q, rfl⟩, Subtype.ext hq⟩
  rw [h1, rationalImage_familyParabolic hG hi hν hS]
  constructor
  · rintro ⟨-, a, ha, hax⟩
    have hxa : (x : Points) = (a : Points) := hax.symm
    rw [hxa]
    exact (mem_parabolicRationalSubgroup_iff a).mp ha
  · intro hx
    have hr : (x : Points) ∈ rationalSubgroup F G := rationalImage_le_rationalSubgroup _ hx
    exact ⟨(InducedInnerProductIntegrable.mem_rationalNormOneSubgroup_iff x).mpr hr,
      ⟨(x : Points), hr⟩, (mem_parabolicRationalSubgroup_iff _).mpr hx, rfl⟩

end Quotient

end Langlands.Global.ArthurTruncation
