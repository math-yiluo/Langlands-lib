import Langlands.Representation.RealReductive.Bridge.HarrisIdentityComponentRegular
import Langlands.Representation.RealReductive.CartanWeylDenominator
import Langlands.Representation.RealReductive.DiscreteSeriesIdentityComponentConstituent
import Langlands.Representation.RealReductive.EllipticCartanNormalizerComponents
import Langlands.Representation.RealReductive.IdentityComponentTestFunction
import Langlands.Representation.RealReductive.InducedCartanCharacterReductionProof
import Langlands.Representation.RealReductive.SubgroupIntegratedTrace
import Langlands.Representation.RealReductive.ZeroReductiveWeylDiscriminant

/-! # Comparison of regular characters on the identity component of `⁰G` -/

noncomputable section

open Langlands.Analysis.OperatorIdeals MeasureTheory MeasureTheory.Measure
open scoped ContDiff Manifold

set_option autoImplicit false

namespace Langlands.RealReductive.RealReductiveGroup

universe u v w

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (R : RealReductiveGroup A G)

/-- The Weyl discriminant of the identity component is the restricted ambient discriminant. -/
theorem weylDiscriminant_identityComponent (x : Subgroup.connectedComponentOfOne G) :
    R.identityComponent.weylDiscriminant x = R.weylDiscriminant (x : G) := by
  classical
  have hcoeff (y : Subgroup.connectedComponentOfOne G) (j : ℕ) :
      R.identityComponent.weylDiscriminantCoefficients y j =
        R.weylDiscriminantCoefficients (y : G) j := by
    unfold weylDiscriminantCoefficients
    rw [Bridge.charpoly_identityComponent_adjoint]
  unfold weylDiscriminant
  rw [hcoeff]
  congr 1
  apply Nat.find_congr'
  intro j
  constructor
  · rintro ⟨y, -, hy⟩
    exact ⟨y, y.property, (hcoeff y j) ▸ hy⟩
  · rintro ⟨y, hy, hj⟩
    let z : Subgroup.connectedComponentOfOne G := ⟨y, hy⟩
    have hpre : PreconnectedSpace (Subgroup.connectedComponentOfOne G) :=
      isPreconnected_iff_preconnectedSpace.mp (isPreconnected_connectedComponent (x := (1 : G)))
    refine ⟨z, ?_, (hcoeff z j).symm ▸ hj⟩
    rw [PreconnectedSpace.connectedComponent_eq_univ]
    exact Set.mem_univ _

local notation "H" => Subgroup.connectedComponentOfOne R.zeroGroup
attribute [local instance] connectedComponentNormal

/-- Regard a point of the identity component of `⁰G` as a point of its norm-one subgroup. -/
def zeroGroupIdentityComponentPoint (hI : R.IsInnerType) (x : H) :
    (R.zeroReductive hI).identityComponent.zeroGroup :=
  ⟨x, by rw [R.zeroGroup_identityComponent_zeroReductive hI]; exact Subgroup.mem_top x⟩

/-- The norm-one subgroup of the identity component of `⁰G` is the entire component. -/
def zeroGroupIdentityComponentHomeomorph (hI : R.IsInnerType) :
    (R.zeroReductive hI).identityComponent.zeroGroup ≃ₜ H where
  toEquiv :=
    { toFun := Subtype.val
      invFun := R.zeroGroupIdentityComponentPoint hI
      left_inv := fun _ => Subtype.ext rfl
      right_inv := fun _ => rfl }
  continuous_toFun := continuous_subtype_val
  continuous_invFun := Continuous.subtype_mk continuous_id _

private theorem mem_testFunction_of_splitComponent_eq_bot
    (hA : R.splitComponent = ⊥) {f : G → ℂ}
    (hs : letI := moduleNormedRing A; letI := moduleNormedAlgebra A; letI := R.expChartedSpace
      ContMDiff 𝓘(ℝ, R.lieAlgebra) 𝓘(ℝ, ℂ) ∞ f) (hc : HasCompactSupport f) :
    f ∈ TestFunction R 1 := by
  refine ⟨hs, hc.comp_isClosedEmbedding R.isClosed_zeroGroup.isClosedEmbedding_subtypeVal,
    fun a g => ?_⟩
  have ha : (a : G) = 1 := Subgroup.mem_bot.mp (hA ▸ a.property)
  simp [ha]

/-- The compressed trace identity for a coset section gives the pointwise character
identity on the regular part of the identity component of `⁰G`. -/
theorem identityComponent_character_sum_of_compressionTraceSum
    (hconn : R.IsConnectedRealPoints) (hI : R.IsInnerType)
    {δ : HilbertRepresentation.{v, w} G} {χ : R.splitComponent →* ℂˣ} (hχ : Continuous χ)
    {μ : Measure R.zeroGroup} [μ.IsHaarMeasure] {Θ : R.zeroGroup → ℂ}
    (hΘ : IsRegularCharacterFunction δ χ μ Θ)
    (C : Submodule ℂ δ.Space) (hC : IsClosed (C : Set δ.Space))
    (hstab : ∀ g ∈ H, ∀ x ∈ C, (δ.restrict R.zeroGroup).action g x ∈ C)
    (p : δ.Space →L[ℂ] C) (hpi : ∀ x : C, p x = x)
    (θ : (R.zeroReductive hI).identityComponent.zeroGroup → ℂ)
    (hθ : let S := (R.zeroReductive hI).identityComponent
      IsRegularCharacterFunction ((δ.restrict R.zeroGroup).subrepresentation H C hC hstab)
        (1 : S.splitComponent →* ℂˣ) ((R.zeroGroupIdentityComponentMeasure μ).comap
          S.zeroGroup.subtype) θ)
    (r : R.zeroGroup ⧸ H → R.zeroGroup) (c : ℂ)
    (hsum : letI := hC.completeSpace_coe
      ∀ (T : δ.Space →L[ℂ] δ.Space), IsTraceClass T →
        conjugateCompressionTraceSum (δ.restrict R.zeroGroup).action C.subtypeL p H r T =
          c * operatorTrace T) :
    ∀ x : H, R.IsRegular ((x : R.zeroGroup) : G) →
      normalSubgroupCharacterSum H r (θ ∘ R.zeroGroupIdentityComponentPoint hI) x =
        c * Θ (x : R.zeroGroup) := by
  classical
  let R₀ := R.zeroReductive hI
  let S := R₀.identityComponent
  let ρ := δ.restrict R.zeroGroup
  let σ := ρ.subrepresentation H C hC hstab
  let μH := R.zeroGroupIdentityComponentMeasure μ
  let ν := μH.comap S.zeroGroup.subtype
  let θH := θ ∘ R.zeroGroupIdentityComponentPoint hI
  have hS : S.IsInnerType := Bridge.isInnerType_identityComponent _ (R.zeroReductive_isInnerType hI)
  have htop : S.zeroGroup = ⊤ := R.zeroGroup_identityComponent_zeroReductive hI
  have hAS : S.splitComponent = ⊥ := by
    apply eq_bot_iff.mpr
    intro a ha
    apply Subgroup.mem_bot.mpr
    apply S.eq_one_of_mem_zeroGroup_of_mem_splitComponent hS _ ha
    rw [htop]
    exact Subgroup.mem_top _
  have hH := R₀.isOpen_connectedComponentOfOne
  let e : S.zeroGroup ≃ₜ H := R.zeroGroupIdentityComponentHomeomorph hI
  have hme : MeasurableEmbedding (Subtype.val : S.zeroGroup → H) :=
    e.isOpenEmbedding.measurableEmbedding
  have hνmap : MeasurePreserving (Subtype.val : S.zeroGroup → H) ν μH := by
    refine ⟨hme.measurable, ?_⟩
    change (μH.comap (Subtype.val : S.zeroGroup → H)).map Subtype.val = μH
    rw [hme.map_comap, Subtype.range_coe, htop, Subgroup.coe_top, Measure.restrict_univ]
  have hθH (y : S.zeroGroup) : θH (y : H) = θ y :=
    congrArg θ (Subtype.ext rfl)
  let : Finite (R.zeroGroup ⧸ H) := (compactCartanIdentityComponent R₀).2.2.1
  let : IsMulRightInvariant μ := R.isMulRightInvariant_zeroGroup_haar hI μ
  let : CompleteSpace C := hC.completeSpace_coe
  let : μH.IsHaarMeasure := R.isHaarMeasure_zeroGroupIdentityComponentMeasure hI μ
  let := moduleNormedRing A
  let := moduleNormedAlgebra A
  let : T2Space G := R.t2Space
  let := R.secondCountableTopology_zeroGroup
  let := R.locallyCompactSpace_zeroGroup
  let : LocallyCompactSpace H := hH.isOpenEmbedding_subtypeVal.locallyCompactSpace
  let : SecondCountableTopology H :=
    TopologicalSpace.Subtype.secondCountableTopology (H : Set R.zeroGroup)
  let := R₀.expChartedSpace
  let := R₀.lieGroup ∞
  let := S.expChartedSpace
  let := S.isManifold ∞
  let a (q : R.zeroGroup ⧸ H) := normalSubgroupConjugation H (r q)
  let Ψ (x : H) := normalSubgroupCharacterSum H r θH x
  have hχ' : Continuous (fun t : R.splitComponent => (χ t : ℂ)) :=
    Units.continuous_val.comp hχ
  have hlocΘ : LocallyIntegrable (fun x : H => Θ (x : R.zeroGroup)) μH :=
    (locallyIntegrable_comap hH.measurableSet).mpr
      ((locallyIntegrable_of_integrable_testFunction hI χ hχ' μ hΘ.2.1).locallyIntegrableOn _)
  have hlocθ : LocallyIntegrable θH μH := by
    apply (locallyIntegrable_map_homeomorph e.symm (f := θ) (μ := μH)).mp
    have hmap : Measure.map e.symm μH = ν :=
      (MeasurePreserving.symm e.toMeasurableEquiv hνmap).map_eq
    rw [hmap]
    exact locallyIntegrable_of_integrable_testFunction hS (1 : S.splitComponent →* ℂˣ)
      (by simpa only [MonoidHom.one_apply, Units.val_one] using
        (continuous_const : Continuous (fun _ : S.splitComponent => (1 : ℂ)))) ν hθ.2.1
  let : Fintype (R.zeroGroup ⧸ H) := Fintype.ofFinite _
  have hlocΨ : LocallyIntegrable Ψ μH := by
    simp only [Ψ, normalSubgroupCharacterSum, finsum_eq_sum_of_fintype]
    apply locallyIntegrable_finsetSum
    intro q _
    apply (locallyIntegrable_map_homeomorph (a q).symm (f := θH) (μ := μH)).mp
    have hpres := measurePreserving_normalSubgroupConjugation H hH.measurableSet μ (r q)
    have hmap : Measure.map (a q).symm μH = μH :=
      (MeasurePreserving.symm (a q).toMeasurableEquiv hpres).map_eq
    rw [hmap]
    exact hlocθ
  have hae : Ψ =ᵐ[μH] fun x => c * Θ (x : R.zeroGroup) := by
    apply ae_eq_of_integral_contMDiff_smul_eq 𝓘(ℝ, S.lieAlgebra) hlocΨ (hlocΘ.smul c)
    intro b hb hbc
    let bC (x : H) := (b x : ℂ)
    let f := extendIdentityComponentByZero bC
    have hbC : ContMDiff 𝓘(ℝ, S.lieAlgebra) 𝓘(ℝ, ℂ) ∞ bC :=
      Complex.ofRealCLM.contDiff.contMDiff.comp hb
    have hbcC : HasCompactSupport bC := hbc.comp_left Complex.ofReal_zero
    have hf : ContMDiff 𝓘(ℝ, R₀.lieAlgebra) 𝓘(ℝ, ℂ) ∞ f :=
      R₀.contMDiff_extendIdentityComponentByZero hbC
    have hf0 : ∀ g ∉ H, f g = 0 := fun _ hg => extendIdentityComponentByZero_of_notMem bC hg
    have hfc := hasCompactSupport_extendIdentityComponentByZero hbcC
    have hfTest : f ∈ TestFunction R₀ 1 :=
      R₀.mem_testFunction_of_splitComponent_eq_bot (R.zeroReductive_splitComponent hI) hf hfc
    let fG := R.extendTestFunction hI χ f
    have hfG := R.extendTestFunction_mem_testFunction hI χ hχ' hfTest
    have hfG_eq (g : R.zeroGroup) : fG (g : G) = f g :=
      congrFun (R.extendTestFunction_restrict hI χ f) g
    obtain ⟨T, hT, htr, hTint⟩ := hΘ.2.2 fG hfG
    have hTrep : ∀ x : δ.Space, Integrable (fun g : R.zeroGroup => f g • ρ.action g x) μ ∧
        T x = ∫ g : R.zeroGroup, f g • ρ.action g x ∂μ := by
      intro x
      have hx := hTint x
      simp only [hfG_eq] at hx
      exact hx
    have hqtr (q : R.zeroGroup ⧸ H) :
        Integrable (fun x : H => f (r q * (x : R.zeroGroup) * (r q)⁻¹) * θH x) μH ∧
        ∃ U : C →L[ℂ] C,
          operatorTrace U = (∫ x : H, f (r q * (x : R.zeroGroup) * (r q)⁻¹) * θH x ∂μH) ∧
          ∀ v : C, U v = ∫ x : H, f (r q * (x : R.zeroGroup) * (r q)⁻¹) • σ.action x v ∂μH := by
      let fq (x : H) := f (r q * (x : R.zeroGroup) * (r q)⁻¹)
      have hqeq : fq = bC ∘ a q := funext fun x => extendIdentityComponentByZero_coe bC (a q x)
      have hqs : ContMDiff 𝓘(ℝ, S.lieAlgebra) 𝓘(ℝ, ℂ) ∞ fq :=
        R₀.contMDiff_restrict_identityComponent
          (hf.comp ((contMDiff_const.mul contMDiff_id).mul contMDiff_const))
      have hqc : HasCompactSupport fq := by
        rw [hqeq]
        exact hbcC.comp_homeomorph (a q)
      have hqTest := S.mem_testFunction_of_splitComponent_eq_bot hAS hqs hqc
      have hqInt := hθ.2.1 fq hqTest
      obtain ⟨U, _, hU, hUint⟩ := hθ.2.2 fq hqTest
      refine ⟨(hνmap.integrable_comp_emb hme).mp ?_, U, hU.trans ?_, fun v => (hUint v).2.trans ?_⟩
      · change Integrable (fun x : S.zeroGroup => fq (x : H) * θH (x : H)) ν
        simp only [hθH]
        exact hqInt
      · simpa only [hθH] using hνmap.integral_comp hme (fun x : H => fq x * θH x)
      · exact hνmap.integral_comp hme (fun x : H => fq x • σ.action x v)
    have htrH : operatorTrace T = ∫ x : H, bC x * Θ (x : R.zeroGroup) ∂μH := by
      calc
        operatorTrace T = ∫ g : R.zeroGroup, f g * Θ g ∂μ := by simpa only [hfG_eq] using htr
        _ = ∫ g in (H : Set R.zeroGroup), f g * Θ g ∂μ :=
          (setIntegral_eq_integral_of_forall_compl_eq_zero fun g hg => by rw [hf0 g hg, zero_mul]).symm
        _ = _ := by
          rw [← integral_subtype_comap hH.measurableSet]
          simp only [f, extendIdentityComponentByZero_coe]
          rfl
    have hcomp := (integral_normalSubgroupCharacterSum_eq_traceSum H hH.measurableSet μ
      ρ.action σ.action C.subtypeL p hpi (fun _ _ => rfl) θH r f hf0 T hTrep hqtr).trans
      (hsum T hT)
    change (∫ x : H, f x * Ψ x ∂μH) = c * operatorTrace T at hcomp
    rw [htrH, ← integral_const_mul] at hcomp
    simpa only [f, extendIdentityComponentByZero_coe, bC, Complex.real_smul, Pi.smul_apply,
      smul_eq_mul, mul_left_comm c] using hcomp
  have hopen : IsOpen {x : H | R.IsRegular ((x : R.zeroGroup) : G)} :=
    R.isOpen_regularSet.preimage (continuous_subtype_val.comp continuous_subtype_val)
  have hcontΨ : ContinuousOn Ψ {x : H | R.IsRegular ((x : R.zeroGroup) : G)} := by
    simp only [Ψ, normalSubgroupCharacterSum, finsum_eq_sum_of_fintype]
    apply continuousOn_finsetSum
    intro q _
    have hcont : Continuous (fun x : H => R.zeroGroupIdentityComponentPoint hI ((a q).symm x)) :=
      Continuous.subtype_mk (a q).symm.continuous _
    apply hθ.1.comp hcont.continuousOn
    intro x hx
    apply (R₀.isRegular_identityComponent_iff _).mpr
    apply (R.isRegular_zeroReductive_iff hI _).mpr
    change R.IsRegular (((a q).symm x : R.zeroGroup) : G)
    have he := R.weylDiscriminant_conj hconn ((r q : R.zeroGroup) : G)⁻¹ ((x : R.zeroGroup) : G)
    simpa only [IsRegular, a, normalSubgroupConjugation_symm_coe, Subgroup.coe_mul,
      Subgroup.coe_inv, inv_inv] using he.trans_ne hx
  have hcontΘ : ContinuousOn (fun x : H => c * Θ (x : R.zeroGroup))
      {x : H | R.IsRegular ((x : R.zeroGroup) : G)} :=
    continuousOn_const.mul (hΘ.1.comp continuous_subtype_val.continuousOn (fun _ hx => hx))
  intro x hx
  exact Measure.eqOn_open_of_ae_eq (ae_restrict_of_ae hae) hopen hcontΨ hcontΘ hx

/-- In the irreducible unitary case, each nonzero closed invariant subspace gives a
character sum equal to a fixed nonzero scalar times the ambient regular character. -/
theorem exists_identityComponent_character_sum
    (hconn : R.IsConnectedRealPoints) (hI : R.IsInnerType)
    {δ : HilbertRepresentation.{v, w} G} {χ : R.splitComponent →* ℂˣ} (hχ : Continuous χ)
    {μ : Measure R.zeroGroup} [μ.IsHaarMeasure] {Θ : R.zeroGroup → ℂ}
    (hΘ : IsRegularCharacterFunction δ χ μ Θ)
    (hunit : (δ.restrict R.zeroGroup).IsUnitary) (hirr : (δ.restrict R.zeroGroup).IsIrreducible)
    (C : Submodule ℂ δ.Space) (hC : IsClosed (C : Set δ.Space)) (hne : C ≠ ⊥)
    (hstab : ∀ g ∈ H, ∀ x ∈ C, (δ.restrict R.zeroGroup).action g x ∈ C)
    (θ : (R.zeroReductive hI).identityComponent.zeroGroup → ℂ)
    (hθ : let S := (R.zeroReductive hI).identityComponent
      IsRegularCharacterFunction ((δ.restrict R.zeroGroup).subrepresentation H C hC hstab)
        (1 : S.splitComponent →* ℂˣ) ((R.zeroGroupIdentityComponentMeasure μ).comap
          S.zeroGroup.subtype) θ) :
    ∃ c : ℂ, 1 ≤ c.re ∧
      ∀ (r : R.zeroGroup ⧸ H → R.zeroGroup), (∀ q, QuotientGroup.mk (r q) = q) →
        ∀ x : H, R.IsRegular ((x : R.zeroGroup) : G) →
          (∑ᶠ q, θ (R.zeroGroupIdentityComponentPoint hI
            ((normalSubgroupConjugation H (r q)).symm x))) = c * Θ (x : R.zeroGroup) := by
  let : Finite (R.zeroGroup ⧸ H) := (compactCartanIdentityComponent (R.zeroReductive hI)).2.2.1
  let : CompleteSpace C := hC.completeSpace_coe
  obtain ⟨c, hc, hsum⟩ :=
    Langlands.Archimedean.exists_sum_conjugateCompression_trace_eq_smul (V := δ.Space)
      (δ.restrict R.zeroGroup).action C hunit hirr H hstab hne
  refine ⟨c, hc, fun r hr => ?_⟩
  exact R.identityComponent_character_sum_of_compressionTraceSum hconn hI hχ hΘ C hC
    hstab C.orthogonalProjectionOnto C.orthogonalProjectionOnto_mem_subspace_eq_self θ hθ r c
    (hsum r hr)

end Langlands.RealReductive.RealReductiveGroup
