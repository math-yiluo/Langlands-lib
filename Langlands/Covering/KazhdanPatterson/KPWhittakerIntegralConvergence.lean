import Langlands.Covering.KazhdanPatterson.KPWhittakerIntegralStatement
import Langlands.Covering.KazhdanPatterson.KPWhittakerDimensionProof
import Langlands.Covering.KazhdanPatterson.KPIntertwiningConvergenceProof
import Langlands.Covering.KazhdanPatterson.KPSimpleTestVector
import Langlands.Representation.Intertwining.PQIntegralIdentificationGroup

/-! # Convergence, Whittaker property and translation rule of the Jacquet integrals -/

noncomputable section

open MeasureTheory
open scoped NNReal ENNReal Topology

namespace Langlands.KazhdanPatterson

open GeneralLinear (BlockShape upperUnipotent lowerUnipotent weylLong permutation)
open GeneralLinear.BlockShape (singletons)
open NormalizedTwoCocycle.Extension (projection projection_surjective)
open HarmonicAnalysis (UnitaryAdditiveCharacter)

attribute [local instance] trivialCoefficientAction

universe u

section Generic

/-- On a second countable locally compact group, composing an integrable function with a
continuous automorphism keeps it integrable for a Haar measure: the image of a Haar measure is a
finite multiple of it. -/
theorem integrable_comp_continuousMulEquiv {Γ : Type*} [Group Γ] [TopologicalSpace Γ]
    [IsTopologicalGroup Γ] [LocallyCompactSpace Γ] [SecondCountableTopology Γ]
    [MeasurableSpace Γ] [BorelSpace Γ] (μ : Measure Γ) [μ.IsHaarMeasure] (c : Γ ≃ₜ* Γ)
    {E : Type*} [NormedAddCommGroup E] {φ : Γ → E} (hφ : Integrable φ μ) :
    Integrable (fun x => φ (c x)) μ := by
  have hmap : μ.map c = Measure.haarScalarFactor (μ.map c) μ • μ :=
    Measure.isMulLeftInvariant_eq_smul (μ.map c) μ
  have h1 : Integrable φ (μ.map c) := by
    rw [hmap]
    exact hφ.smul_measure_nnreal
  exact (integrable_map_equiv c.toHomeomorph.toMeasurableEquiv φ).mp h1

/-- A Haar measure on a second countable locally compact group is regular. -/
theorem regular_of_isHaarMeasure {Γ : Type*} [Group Γ] [TopologicalSpace Γ]
    [IsTopologicalGroup Γ] [LocallyCompactSpace Γ] [SecondCountableTopology Γ]
    [MeasurableSpace Γ] [BorelSpace Γ] (μ : Measure Γ) [μ.IsHaarMeasure] : μ.Regular := by
  let K : TopologicalSpace.PositiveCompacts Γ := Classical.arbitrary _
  rw [Measure.isMulLeftInvariant_eq_smul μ (Measure.haarMeasure K)]
  infer_instance

end Generic

section Cover

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {m n : ℕ} {σ : CentralTwoCocycle (GeneralLinear (m + 1) F) (rootsOfUnity n F)}
  {D : LocalSplitData (projection σ)} {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)}
  (hn : (n : F) ≠ 0)

/-! ### The lifted upper unipotent group as an intertwining subgroup -/

/-- For a lift of the permutation matrix of the longest element, the lifted intertwining
subgroup `U₊* ∩ g U₋* g⁻¹` is the whole lifted upper unipotent group. -/
theorem kpIntertwiningSubgroup_eq_kpWhittakerSubgroup {g : σ.Extension}
    (hg : projection σ g = permutation (m + 1) F Fin.revPerm) :
    kpIntertwiningSubgroup σ D hn g = kpWhittakerSubgroup σ D hn := by
  refine le_antisymm (fun a ha => ha.1) fun a ha => ?_
  have hq := kpParabolicRadical_projection_mem_upperUnipotent σ D hn _ ha
  refine (mem_kpIntertwiningSubgroup_iff σ D hn).mpr
    ⟨⟨projection σ a, hq⟩, ?_, kpUpperUnipotentLift_projection σ D hn ha hq⟩
  rw [hg]
  show weylLong (m + 1) F * ((weylLong (m + 1) F)⁻¹ * projection σ a * weylLong (m + 1) F) *
    (weylLong (m + 1) F)⁻¹ ∈ upperUnipotent (m + 1) F
  rw [show weylLong (m + 1) F * ((weylLong (m + 1) F)⁻¹ * projection σ a * weylLong (m + 1) F) *
    (weylLong (m + 1) F)⁻¹ = projection σ a by group]
  exact hq

variable (D) in
/-- The lifted upper unipotent group is second countable: inversion coordinates for a lift of the
longest permutation matrix identify it with a finite power of `F`. -/
theorem kpWhittakerSubgroup_secondCountableTopology :
    letI := D.topology
    SecondCountableTopology (kpWhittakerSubgroup σ D hn) := by
  let : TopologicalSpace σ.Extension := D.topology
  let : SecondCountableTopology F := HarmonicAnalysis.GeneralLocalField.secondCountableTopology F
  obtain ⟨g, hg⟩ := projection_surjective σ (permutation (m + 1) F Fin.revPerm)
  let e : kpWhittakerSubgroup σ D hn ≃ₜ* kpIntertwiningSubgroup σ D hn g :=
    { MulEquiv.subgroupCongr (kpIntertwiningSubgroup_eq_kpWhittakerSubgroup (D := D) hn hg).symm with
      continuous_toFun := continuous_subtype_val.subtype_mk _
      continuous_invFun := continuous_subtype_val.subtype_mk _ }
  exact (e.toHomeomorph.trans (kpInversionCoordinates D hn hg)).secondCountableTopology

variable (D) in
/-- Every Haar measure on the lifted upper unipotent group is right invariant: every element lies
in a compact open subgroup. -/
theorem kpWhittaker_isMulRightInvariant
    (μ : @Measure (kpWhittakerSubgroup σ D hn) (kpWhittakerBorel σ D hn))
    (hμ : letI := D.topology; letI := kpWhittakerBorel σ D hn; μ.IsHaarMeasure) :
    letI := D.topology
    letI := kpWhittakerBorel σ D hn
    μ.IsMulRightInvariant := by
  let : TopologicalSpace σ.Extension := D.topology
  let : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  let : LocallyCompactSpace (GeneralLinear (m + 1) F) :=
    LocalFieldTopology.generalLinear_locallyCompactSpace F (m + 1)
  let : LocallyCompactSpace σ.Extension := D.locallyCompactSpace
  let : MeasurableSpace (kpWhittakerSubgroup σ D hn) := kpWhittakerBorel σ D hn
  let : BorelSpace (kpWhittakerSubgroup σ D hn) := ⟨rfl⟩
  let : LocallyCompactSpace (kpWhittakerSubgroup σ D hn) :=
    (kpParabolicTriple σ D hn (singletons (m + 1))).closed_U.locallyCompactSpace
  let : SecondCountableTopology (kpWhittakerSubgroup σ D hn) :=
    kpWhittakerSubgroup_secondCountableTopology D hn
  let : μ.IsHaarMeasure := hμ
  let : μ.Regular := regular_of_isHaarMeasure μ
  exact Aubert.General.IntegralIdentification.isMulRightInvariant_of_forall_mem_compactOpen
    (fun u => by
      obtain ⟨K, hK, hu⟩ := kpWhittakerSubgroup_compactOpenCover σ D hn u
      exact ⟨K.toSubgroup, K.isOpen, hK, hu⟩) μ

/-! ### Absolute convergence -/

/-- The Jacquet integrand at `η` is integrable once the long intertwining integrand is integrable
at every point for every Haar measure. Writing `x = g η g⁻¹`, the point `η g⁻¹ u` is
`g⁻¹ (x u x⁻¹) x`, so the integrand is the long intertwining integrand at `x` composed with
conjugation by `x`, times the character `conj θ` of absolute value one. -/
theorem integrable_kpWhittakerIntegrand (P : KPPrincipalSeriesCharacter σ D ε)
    (ψ : UnitaryAdditiveCharacter F) {g : σ.Extension}
    (hg : projection σ g = permutation (m + 1) F Fin.revPerm)
    (hconv : letI := D.topology; letI := kpIntertwiningBorel σ D hn g;
      ∀ (μ' : Measure (kpIntertwiningSubgroup σ D hn g)), μ'.IsHaarMeasure →
        ∀ (f : (P.principalSeries hn).obj) (x : σ.Extension),
          Integrable (fun a : kpIntertwiningSubgroup σ D hn g =>
            P.scalarValue hn f (g⁻¹ * a.val * x)) μ')
    (μ : @Measure (kpWhittakerSubgroup σ D hn) (kpWhittakerBorel σ D hn))
    (hμ : letI := D.topology; letI := kpWhittakerBorel σ D hn; μ.IsHaarMeasure)
    (η : leviPreimage (singletons (m + 1)) σ) (f : letI := D.topology; (P.principalSeries hn).obj) :
    letI := kpWhittakerBorel σ D hn
    Integrable (kpWhittakerIntegrand hn P ψ η.val g f) μ := by
  let : TopologicalSpace σ.Extension := D.topology
  let : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  let : LocallyCompactSpace (GeneralLinear (m + 1) F) :=
    LocalFieldTopology.generalLinear_locallyCompactSpace F (m + 1)
  let : LocallyCompactSpace σ.Extension := D.locallyCompactSpace
  let U := kpWhittakerSubgroup σ D hn
  let : MeasurableSpace U := kpWhittakerBorel σ D hn
  let : BorelSpace U := ⟨rfl⟩
  let : LocallyCompactSpace U :=
    (kpParabolicTriple σ D hn (singletons (m + 1))).closed_U.locallyCompactSpace
  let : SecondCountableTopology U := kpWhittakerSubgroup_secondCountableTopology D hn
  let I := kpIntertwiningSubgroup σ D hn g
  let : MeasurableSpace I := kpIntertwiningBorel σ D hn g
  let : BorelSpace I := ⟨rfl⟩
  let : μ.IsHaarMeasure := hμ
  let e : U ≃ₜ* I :=
    { MulEquiv.subgroupCongr (kpIntertwiningSubgroup_eq_kpWhittakerSubgroup (D := D) hn hg).symm with
      continuous_toFun := continuous_subtype_val.subtype_mk _
      continuous_invFun := continuous_subtype_val.subtype_mk _ }
  let x : leviPreimage (singletons (m + 1)) σ := (torusPermutationConj σ hg).symm η
  have hx : (x : σ.Extension) = g * η * g⁻¹ := rfl
  have hxN : (x : σ.Extension) ∈ Subgroup.normalizer (U : Set σ.Extension) :=
    (kpParabolicTriple σ D hn (singletons (m + 1))).normalizes x.property
  let c := HaarModulus.normalizerConj U ⟨x, hxN⟩
  have h1 : Integrable (fun a : I => P.scalarValue hn f (g⁻¹ * a.val * x)) (μ.map e) :=
    hconv _ inferInstance f x
  have h2 : Integrable (fun u : U => P.scalarValue hn f (g⁻¹ * u.val * x)) μ :=
    (integrable_map_equiv e.toHomeomorph.toMeasurableEquiv _).mp h1
  have h3 := integrable_comp_continuousMulEquiv μ c h2
  have hθ : AEStronglyMeasurable
      (fun u : U => starRingEnd ℂ (kpWhittakerCharacter σ D hn ψ u : ℂ)) μ :=
    (Complex.continuous_conj.comp
      (Units.continuous_val.comp (continuous_kpWhittakerCharacter σ D hn ψ))).aestronglyMeasurable
  have hb : ∀ᵐ u ∂μ, ‖starRingEnd ℂ (kpWhittakerCharacter σ D hn ψ u : ℂ)‖ ≤ 1 :=
    Filter.Eventually.of_forall fun u => by
      rw [Complex.norm_conj, kpWhittakerCharacter_apply, UnitaryAdditiveCharacter.norm_complex]
  refine (h3.bdd_mul hθ hb).congr (Filter.Eventually.of_forall fun u => ?_)
  change starRingEnd ℂ (kpWhittakerCharacter σ D hn ψ u : ℂ) *
      P.scalarValue hn f (g⁻¹ * (x * u.val * (x : σ.Extension)⁻¹) * x) =
    starRingEnd ℂ (kpWhittakerCharacter σ D hn ψ u : ℂ) * P.scalarValue hn f (η.val * g⁻¹ * u.val)
  rw [hx]
  congr 2
  group

/-! ### The Whittaker property and the translation rule -/

/-- The value of the Whittaker character times its conjugate is one. -/
theorem kpWhittakerCharacter_mul_conj (ψ : UnitaryAdditiveCharacter F)
    (y : kpWhittakerSubgroup σ D hn) :
    (kpWhittakerCharacter σ D hn ψ y : ℂ) * starRingEnd ℂ (kpWhittakerCharacter σ D hn ψ y : ℂ) =
      1 := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, kpWhittakerCharacter_apply,
    UnitaryAdditiveCharacter.norm_complex]
  simp

/-- Right translation by an element `y` of the lifted upper unipotent group multiplies the Jacquet
integral by `θ(y)`: substitute `u ↦ u y⁻¹` for the right invariant Haar measure. -/
theorem integral_kpWhittakerIntegrand_action (P : KPPrincipalSeriesCharacter σ D ε)
    (ψ : UnitaryAdditiveCharacter F) (η g : σ.Extension)
    (μ : @Measure (kpWhittakerSubgroup σ D hn) (kpWhittakerBorel σ D hn))
    (hμ : letI := D.topology; letI := kpWhittakerBorel σ D hn; μ.IsHaarMeasure)
    (y : kpWhittakerSubgroup σ D hn) (f : letI := D.topology; (P.principalSeries hn).obj) :
    letI := D.topology
    letI := kpWhittakerBorel σ D hn
    ∫ u, kpWhittakerIntegrand hn P ψ η g ((P.principalSeries hn).obj.representation y.val f) u ∂μ =
      (kpWhittakerCharacter σ D hn ψ y : ℂ) * ∫ u, kpWhittakerIntegrand hn P ψ η g f u ∂μ := by
  let : TopologicalSpace σ.Extension := D.topology
  let : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  let : MeasurableSpace (kpWhittakerSubgroup σ D hn) := kpWhittakerBorel σ D hn
  let : BorelSpace (kpWhittakerSubgroup σ D hn) := ⟨rfl⟩
  let : μ.IsMulRightInvariant := kpWhittaker_isMulRightInvariant D hn μ hμ
  have hpt : ∀ u, kpWhittakerIntegrand hn P ψ η g
      ((P.principalSeries hn).obj.representation y.val f) u =
        (kpWhittakerCharacter σ D hn ψ y : ℂ) * kpWhittakerIntegrand hn P ψ η g f (u * y) := by
    intro u
    have hy := kpWhittakerCharacter_mul_conj hn ψ y
    change starRingEnd ℂ (kpWhittakerCharacter σ D hn ψ u : ℂ) *
        P.scalarValue hn f (η * g⁻¹ * u.val * y.val) =
      (kpWhittakerCharacter σ D hn ψ y : ℂ) *
        (starRingEnd ℂ (kpWhittakerCharacter σ D hn ψ (u * y) : ℂ) *
          P.scalarValue hn f (η * g⁻¹ * (u.val * y.val)))
    rw [map_mul, Units.val_mul, map_mul, ← mul_assoc (η * g⁻¹)]
    linear_combination (-(starRingEnd ℂ (kpWhittakerCharacter σ D hn ψ u : ℂ) *
      P.scalarValue hn f (η * g⁻¹ * u.val * y.val))) * hy
  simp_rw [hpt]
  rw [integral_const_mul, integral_mul_right_eq_self (fun u => kpWhittakerIntegrand hn P ψ η g f u) y]

/-- The half modulus times the inducing character, in the order of `inducedScalar_mul`. -/
theorem kpWhittakerShiftFactor_eq (P : KPPrincipalSeriesCharacter σ D ε) (h : P.subgroup) :
    letI := D.topology
    letI : LocallyCompactSpace (GeneralLinear (m + 1) F) :=
      LocalFieldTopology.generalLinear_locallyCompactSpace F (m + 1)
    letI : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
    letI : LocallyCompactSpace σ.Extension := D.locallyCompactSpace
    kpWhittakerShiftFactor hn P h =
      ((kpParabolicTriple σ D hn (singletons (m + 1))).halfModulus
        (h : leviPreimage (singletons (m + 1)) σ) : ℂ) * (P.character h : ℂ) :=
  mul_comm _ _

/-- Left translation of `η` by an element `h` of the inducing subgroup multiplies the Jacquet
integrand by `(ω' δ^{1/2})(h)`. -/
theorem kpWhittakerIntegrand_shift (P : KPPrincipalSeriesCharacter σ D ε)
    (ψ : UnitaryAdditiveCharacter F) (g : σ.Extension) (h : P.subgroup)
    (η : leviPreimage (singletons (m + 1)) σ) (f : letI := D.topology; (P.principalSeries hn).obj)
    (u : kpWhittakerSubgroup σ D hn) :
    kpWhittakerIntegrand hn P ψ (h.val * η).val g f u =
      kpWhittakerShiftFactor hn P h * kpWhittakerIntegrand hn P ψ η.val g f u := by
  let : TopologicalSpace σ.Extension := D.topology
  let : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  let : LocallyCompactSpace (GeneralLinear (m + 1) F) :=
    LocalFieldTopology.generalLinear_locallyCompactSpace F (m + 1)
  let : LocallyCompactSpace σ.Extension := D.locallyCompactSpace
  have hmul := P.scalarValue_mul hn f h (η.val * g⁻¹ * u.val)
  have hfac : kpWhittakerShiftFactor hn P h =
      (((kpTorusHalfModulus σ D hn h : ℝ≥0) : ℝ) : ℂ) * (P.character h : ℂ) := by
    rw [kpWhittakerShiftFactor_eq, kpTorusHalfModulus_val]
    rfl
  rw [hfac]
  change starRingEnd ℂ (kpWhittakerCharacter σ D hn ψ u : ℂ) *
      P.scalarValue hn f ((h : leviPreimage (singletons (m + 1)) σ).val * η.val * g⁻¹ * u.val) =
    _ * _ * (starRingEnd ℂ (kpWhittakerCharacter σ D hn ψ u : ℂ) *
      P.scalarValue hn f (η.val * g⁻¹ * u.val))
  rw [show (h : leviPreimage (singletons (m + 1)) σ).val * η.val * g⁻¹ * u.val =
    (h : leviPreimage (singletons (m + 1)) σ).val * (η.val * g⁻¹ * u.val) by group, hmul]
  ring

end Cover

end Langlands.KazhdanPatterson
