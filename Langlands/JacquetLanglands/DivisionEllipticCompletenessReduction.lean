import Langlands.JacquetLanglands.DivisionCentralCharacterTwist
import Langlands.JacquetLanglands.DivisionDeterminantWindow
import Langlands.JacquetLanglands.DivisionEllipticCompletenessStatement
import Langlands.JacquetLanglands.DivisionEllipticOrthogonalityStatement
import Langlands.JacquetLanglands.TransportedEllipticCharacter
import Langlands.Representation.Category.CentralCharacterRegularity
import Langlands.Representation.Finite.CentralCharacterFiniteExpansion
import Langlands.Representation.Finite.CentralConjugacySaturation
import Langlands.Representation.Finite.CentralCovariantProduct
import Langlands.Topology.CompactOpen.CompactCentralNormalCore
import Langlands.Topology.LocallyProfiniteProof
import Mathlib.Algebra.GroupWithZero.Action.Center
import Mathlib.Algebra.Star.BigOperators
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! # A finite-level proof of elliptic character completeness -/

noncomputable section

namespace Langlands.JacquetLanglands

open MeasureTheory Langlands.CentralSimple Langlands.Classification Langlands.FiniteRep
open scoped Pointwise _root_.Topology

universe u uV uW

private theorem exists_scalar_eq_center_unit {F D : Type u} [Field F] [DivisionRing D]
    [Algebra F D] [Algebra.IsCentral F D] (z : Subgroup.center Dˣ) :
    ∃ a : Fˣ, Units.map (algebraMap F D : F →* D) a = (z : Dˣ) := by
  have hz : ((z : Dˣ) : D) ∈ Subalgebra.center F D := by
    change ((z : Dˣ) : D) ∈ Set.center D
    exact (Subgroup.centerUnitsEquivUnitsCenter D z).val.property
  obtain ⟨a, ha⟩ := (Algebra.IsCentral.mem_center_iff F).mp hz
  have ha₀ : a ≠ 0 := by
    rintro rfl
    simp at ha
  exact ⟨Units.mk0 a ha₀, Units.ext ha.symm⟩

private theorem re_mul_star_self (z : ℂ) : (z * star z).re = ‖z‖ ^ 2 := by
  rw [show star z = (starRingEnd ℂ) z from rfl, Complex.mul_conj', ← Complex.ofReal_pow,
    Complex.ofReal_re]

/-- Orthogonality on the compact division central quotient implies a nontrivial pairing
of a transported square-integrable character with a division character. -/
theorem divisionEllipticCompleteness_of_orthogonality
    (hO : DivisionEllipticOrthogonalityStatement.{u, uV}) :
    DivisionEllipticCompletenessStatement.{u, uV, uW} := by
  classical
  intro F _ _ _ _ _ D _ _ _ _ _ _ n hdim
  have := generalLinear_t2Space F n
  have := generalLinear_locallyCompactSpace F n
  have := generalLinear_totallyDisconnectedSpace F n
  have := units_isTopologicalGroup F D
  have := units_t2Space F D
  have := units_locallyCompactSpace F D
  have := units_totallyDisconnectedSpace F D
  let Q := Dˣ ⧸ Subgroup.center Dˣ
  let : MeasurableSpace Q := borel Q
  have : BorelSpace Q := ⟨rfl⟩
  have : CompactSpace Q := compactSpace_divisionCentralQuotient F D
  intro ν hν V _ _ ρ hρ hirr ω hω Θ hΘ
  let q : Dˣ → Q := QuotientGroup.mk
  have hdeg : reducedDegree F D = n := by
    have h := (reducedNorm_degree_spec F D).2
    rw [hdim, ← pow_two] at h
    exact (Nat.pow_left_injective two_ne_zero h).symm
  have hcorr (g' : Dˣ) (hg' : IsRegular F D g') :
      ∃ g : GeneralLinear n F, Corresponds F D g g' := by
    rw [← hdeg]
    exact exists_corresponds F D g' hg'
  obtain ⟨cρ⟩ : Nonempty (UnitaryCentralCharacter ρ) := by
    let := centralQuotientMeasurableSpace F n
    have := centralQuotientBorelSpace F n
    obtain ⟨μ, hμ⟩ := exists_isHaarMeasure_centralQuotient F n
    obtain ⟨_, c, _⟩ := hρ μ
    exact ⟨c⟩
  have : Nontrivial V := by
    have := (Representation.irreducible_iff_isSimpleModule_asModule ρ).mp hirr
    exact IsSimpleModule.nontrivial (MonoidAlgebra ℂ (GeneralLinear n F)) ρ.asModule
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  have hωeq : ω = cρ.character.comp GeneralLinear.scalarToCenter := by
    apply MonoidHom.ext
    intro a
    apply Units.ext
    exact smul_left_injective ℂ hv ((hω a v).symm.trans (cρ.acts (GeneralLinear.scalarToCenter a) v))
  have hωunit (a : Fˣ) : ‖(ω a : ℂ)‖ = 1 := by
    rw [hωeq]
    exact cρ.norm_eq_one (GeneralLinear.scalarToCenter a)
  have hωloc : IsLocallyConstant ω := by
    apply isLocallyConstant_of_isOpen_character_ker
    rw [hωeq]
    exact cρ.isOpen_ker.preimage (GeneralLinear.scalarContinuous.continuous.subtype_mk _)
  let i : Fˣ →* Dˣ := Units.map (algebraMap F D : F →* D)
  have hi (a : Fˣ) : i a ∈ Subgroup.center Dˣ :=
    Subgroup.mem_center_iff.mpr fun b =>
      Units.ext ((Algebra.commutes (a : F) (b : D)).symm)
  have hz (z : Subgroup.center Dˣ) : ∃ a : Fˣ, i a = (z : Dˣ) :=
    exists_scalar_eq_center_unit z
  let ωZ (z : Subgroup.center Dˣ) : ℂ := ω (hz z).choose
  have hωZunit (z : Subgroup.center Dˣ) : ‖ωZ z‖ = 1 := hωunit _
  have hωZi (a : Fˣ) : ωZ ⟨i a, hi a⟩ = (ω a : ℂ) := by
    have hinj : Function.Injective i := Units.map_injective (algebraMap F D).injective
    have ha := hinj (hz ⟨i a, hi a⟩).choose_spec
    simp only [ωZ, ha]
  -- Extend the transported character by zero and use orthogonality on the diagonal.
  let R : Set Dˣ := {g | IsRegular F D g}
  let θ (g : Dˣ) : ℂ :=
    if hg : IsRegular F D g then transportedEllipticCharacter hdeg Θ ⟨g, hg⟩ else 0
  have hθreg (g : Dˣ) (hg : g ∈ R) : θ g = transportedEllipticCharacter hdeg Θ ⟨g, hg⟩ :=
    dite_eq_left hg
  have hθzero (g : Dˣ) (hg : g ∉ R) : θ g = 0 := dite_eq_right hg
  have hRopen : IsOpen R := isOpen_regularDivisionUnits F D
  have hRscalar (a : Fˣ) (g : Dˣ) : i a * g ∈ R ↔ g ∈ R := by
    refine ⟨fun hg => ?_, fun hg => IsRegular.scalar_mul hg a⟩
    have hg' : IsRegular F D (i a⁻¹ * (i a * g)) := IsRegular.scalar_mul hg a⁻¹
    change IsRegular F D g
    simpa only [map_inv, inv_mul_cancel_left] using hg'
  have hRSat (z : Subgroup.center Dˣ) (g : Dˣ) : (z : Dˣ) * g ∈ R ↔ g ∈ R := by
    rw [← (hz z).choose_spec]
    exact hRscalar _ _
  have hθscalar (a : Fˣ) (g : Dˣ) : θ (i a * g) = (ω a : ℂ) * θ g := by
    by_cases hg : g ∈ R
    · rw [hθreg g hg, hθreg _ ((hRscalar a g).mpr hg)]
      exact transportedEllipticCharacter_scalar_mul hdeg hΘ ⟨g, hg⟩ a (ω a : ℂ) (hω a)
    · rw [hθzero g hg, hθzero _ (mt (hRscalar a g).mp hg), mul_zero]
  have hθcov (z : Subgroup.center Dˣ) (g : Dˣ) : θ (z * g) = ωZ z * θ g := by
    rw [← (hz z).choose_spec]
    exact hθscalar _ _
  have hθconj (a g : Dˣ) : θ (a⁻¹ * g * a) = θ g := by
    by_cases hg : IsRegular F D g
    · rw [hθreg g hg, hθreg _ (hg.conjugate a)]
      exact transportedEllipticCharacter_conjugate hdeg hΘ ⟨g, hg⟩ a
    · have hnot : ¬ IsRegular F D (a⁻¹ * g * a) := by
        intro h
        apply hg
        simpa [mul_assoc] using h.conjugate a⁻¹
      rw [hθzero _ hnot, hθzero _ hg]
  have hθloc : IsLocallyConstant (fun g : R => θ g) := by
    rw [show (fun g : R => θ g) = transportedEllipticCharacter hdeg Θ from
      funext fun g => hθreg g g.property]
    exact isLocallyConstant_transportedEllipticCharacter hdeg hΘ
  have hθcont : ContinuousOn θ R :=
    continuousOn_iff_continuous_domRestrict.mpr hθloc.continuous
  obtain ⟨p₀, hp₀, hp₀zero, hp₀int, hp₀sum⟩ :=
    hO F D n hdim ν ρ ρ hρ hρ hirr hirr cρ cρ rfl Θ Θ hΘ hΘ
  have hp₀value (g : Dˣ) : p₀ (q g) = θ g * star (θ g) := by
    by_cases hg : IsRegular F D g
    · obtain ⟨a, ha⟩ := hcorr g hg
      rw [hp₀ a g ha, hθreg g hg, transportedEllipticCharacter_eq hdeg hΘ ha]
    · rw [hp₀zero g hg, hθzero g hg, zero_mul]
  have hdiag : Integrable (centralCovariantProduct ωZ hωZunit θ θ hθcov hθcov) ν := by
    have heq : centralCovariantProduct ωZ hωZunit θ θ hθcov hθcov = p₀ := by
      funext y
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective y
      exact (hp₀value g).symm
    simpa only [heq] using hp₀int
  have hmass : 0 < (ν Set.univ).toReal :=
    ENNReal.toReal_pos (isOpen_univ.measure_ne_zero ν Set.univ_nonempty) (measure_ne_top ν _)
  rw [ite_eq_left (show Nonempty (ρ.Equiv ρ) from ⟨Representation.Equiv.refl ρ⟩)] at hp₀sum
  obtain ⟨x, hx⟩ : ∃ x, θ x ≠ 0 := by
    by_contra! hzero
    have hp₀zero' : ∀ y, p₀ y = 0 := by
      intro y
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective y
      rw [hp₀value g, hzero g, zero_mul]
    have hnorm : (∫ y, p₀ y ∂ν) = 0 := by simp only [hp₀zero', integral_zero]
    rw [hnorm] at hp₀sum
    exact hmass.ne' (Complex.ofReal_eq_zero.mp hp₀sum.symm)
  have hxR : x ∈ R := by
    by_contra hxR
    exact hx (hθzero x hxR)
  -- Choose a normal open level inside both the constant coset neighborhood and the twist kernel.
  obtain ⟨χ, hχ, hχunit, hχfin⟩ := exists_unitaryTwist_finite_range F D ω hωloc hωunit
  obtain ⟨W, hW, hxW, hWθ⟩ := hθloc.exists_open ⟨x, hxR⟩
  have hWopen : IsOpen (Subtype.val '' W) := hRopen.isOpenMap_subtype_val _ hW
  let N := ((fun g : Dˣ => x * g) ⁻¹' (Subtype.val '' W)) ∩ (χ.ker : Set Dˣ)
  have hN : N ∈ 𝓝 (1 : Dˣ) := by
    apply Filter.inter_mem
    · apply (hWopen.preimage (continuous_const.mul continuous_id)).mem_nhds
      change x * 1 ∈ Subtype.val '' W
      rw [mul_one]
      exact Set.mem_image_of_mem Subtype.val hxW
    · exact (hχ.isOpen_fiber 1).mem_nhds (map_one χ)
  obtain ⟨K, _, hKN⟩ := ((Langlands.Topology.LocallyProfiniteProof.vanDantzig Dˣ).mp
    Langlands.Topology.isLocallyProfinite_of_mathlib).2 N hN
  let U := (compactCentralNormalCore K).toSubgroup
  have : U.Normal := K.toSubgroup.normalCore_normal
  have hU : IsOpen (U : Set Dˣ) := (compactCentralNormalCore K).isOpen
  have hUN : (U : Set Dˣ) ⊆ N := fun _ hg => hKN (K.toSubgroup.normalCore_le hg)
  have hUχ (g : Dˣ) (hg : g ∈ U) : χ g = 1 := (hUN hg).2
  have hUθ (g : Dˣ) (hg : g ∈ U) : θ (x * g) = θ x := by
    obtain ⟨y, hy, hyx⟩ := (hUN hg).1
    exact (congrArg θ hyx).symm.trans (hWθ y hy)
  have : (i.range ⊔ U).FiniteIndex := by
    apply finiteIndex_of_open_of_center_le
    · exact Subgroup.isOpen_mono (show U ≤ i.range ⊔ U from le_sup_right) hU
    · intro z hz'
      exact (show i.range ≤ i.range ⊔ U from le_sup_left) (hz ⟨z, hz'⟩)
  let S := centralConjugacySaturation U x
  let f := S.indicator θ
  have hfvalue (g : Dˣ) (hg : g ∈ S) : f g = θ g := Set.indicator_of_mem hg _
  have hfzero (g : Dˣ) (hg : g ∉ S) : f g = 0 := Set.indicator_of_notMem hg _
  have hfω (a : Fˣ) (g : Dˣ) : f (i a * g) = (ω a : ℂ) * f g := by
    simpa only [hωZi] using
      indicator_centralConjugacySaturation_mul_left ωZ hθcov ⟨i a, hi a⟩ g
  obtain ⟨J, _, B, c, hB, hBloc, hBbounded, hf⟩ :=
    exists_centralCharacterFiniteExpansion.{u, u, uW} i hi ω U hU f hfω
      (indicator_centralConjugacySaturation_conj hθconj)
      (indicator_centralConjugacySaturation_mul_right ωZ hθcov hθconj hUθ)
      χ hχ hUχ hχunit hχfin
  -- Pairing with the test function restricts the nonnegative diagonal to the saturation.
  let test := (q '' S).indicator p₀
  have hqS : q ⁻¹' (q '' S) = S :=
    preimage_mk_image_eq_of_center_invariant fun z g =>
      mem_centralConjugacySaturation_mul_left_iff (g := g) z
  have htest (g : Dˣ) : test (q g) = θ g * star (f g) := by
    have hmem : q g ∈ q '' S ↔ g ∈ S := by
      change g ∈ q ⁻¹' (q '' S) ↔ g ∈ S
      rw [hqS]
    change (q '' S).indicator p₀ (q g) = θ g * star (f g)
    by_cases hg : g ∈ S
    · rw [Set.indicator_of_mem (hmem.mpr hg), hfvalue g hg, hp₀value]
    · rw [Set.indicator_of_notMem (mt hmem.mp hg), hfzero g hg, star_zero, mul_zero]
  have htestint : Integrable test ν :=
    hp₀int.indicator (QuotientGroup.isOpenMap_coe _ (isClopen_centralConjugacySaturation hU x).2).measurableSet
  have htestre (y : Q) : 0 ≤ (test y).re := by
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective y
    by_cases hg : g ∈ S
    · rw [htest, hfvalue g hg, re_mul_star_self]
      exact sq_nonneg _
    · rw [htest, hfzero g hg, star_zero, mul_zero, Complex.zero_re]
  have htestpos : 0 < ∫ y, (test y).re ∂ν := by
    apply (integral_pos_iff_support_of_nonneg htestre htestint.re).mpr
    have hsupport : q '' (x • (U : Set Dˣ)) ⊆ Function.support (fun y => (test y).re) := by
      rintro _ ⟨g, hg, rfl⟩
      have hgS : g ∈ S := leftCoset_subset_centralConjugacySaturation U x hg
      obtain ⟨u, hu, rfl⟩ := hg
      rw [Function.mem_support, htest, hfvalue _ hgS, re_mul_star_self]
      change ‖θ (x * u)‖ ^ 2 ≠ 0
      rw [hUθ u hu]
      exact pow_ne_zero _ (norm_ne_zero_iff.mpr hx)
    refine lt_of_lt_of_le (?_ : 0 < ν (q '' (x • (U : Set Dˣ)))) (measure_mono hsupport)
    exact (QuotientGroup.isOpenMap_coe _ (hU.smul x)).measure_pos ν
      (Set.Nonempty.image q ⟨x, 1, U.one_mem, mul_one x⟩)
  have htestne : (∫ y, test y ∂ν) ≠ 0 := by
    intro hzero
    have hre : (∫ y, test y ∂ν).re = ∫ y, (test y).re ∂ν :=
      (integral_re htestint).symm
    rw [hzero, Complex.zero_re] at hre
    exact htestpos.ne' hre.symm
  -- Each expanded character gives a measurable and integrable mixed product.
  let τ (j : J) (g : Dˣ) := LinearMap.trace ℂ (B j) ((B j).representation g)
  have hτcov (j : J) (z : Subgroup.center Dˣ) (g : Dˣ) : τ j (z * g) = ωZ z * τ j g := by
    let a := (hz z).choose
    have ha : i a = (z : Dˣ) := (hz z).choose_spec
    have hact : (B j).representation (i a) = (ω a : ℂ) • (1 : Module.End ℂ (B j)) := by
      ext t
      exact (hB j).2.2 a t
    dsimp only [τ]
    rw [← ha, map_mul, hact, smul_mul_assoc, one_mul, map_smul, smul_eq_mul]
  let p (j : J) := centralCovariantProduct ωZ hωZunit θ (τ j) hθcov (hτcov j)
  have hpint (j : J) : Integrable (p j) ν := by
    obtain ⟨M, hM⟩ := hBbounded j
    have hmeas : Measurable (p j) :=
      measurable_centralCovariantProduct hRopen hRSat hθcont
        (hBloc j).continuous.continuousOn hθzero
    exact integrable_centralCovariantProduct hmeas hdiag hM
  have hsum : (∫ y, test y ∂ν) = ∑ j, star (c j) * (∫ y, p j y ∂ν) := by
    calc
      (∫ y, test y ∂ν) = ∫ y, ∑ j, star (c j) * p j y ∂ν := by
        apply integral_congr_ae
        refine Filter.Eventually.of_forall fun y => ?_
        obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective y
        rw [htest g, hf g, star_sum, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        change θ g * star (c j * τ j g) = star (c j) * (θ g * star (τ j g))
        rw [star_mul', mul_left_comm]
      _ = _ := by
        rw [integral_finsetSum _ (fun j _ => (hpint j).const_mul _)]
        simp only [integral_const_mul]
  obtain ⟨j, hj⟩ : ∃ j, (∫ y, p j y ∂ν) ≠ 0 := by
    by_contra! hzero
    exact htestne (by simp only [hsum, hzero, mul_zero, Finset.sum_const_zero])
  have : FiniteDimensional ℂ (B j) := (hB j).1
  let hBAdm := isAdmissible_of_finiteDimensional (B j).isSmooth
  refine ⟨B j, hBAdm, (hB j).2.1, (hB j).2.2, τ j,
    hasCharacterValue_trace (B j).representation hBAdm, p j, ?_, ?_, hpint j, hj⟩
  · intro g g' hg
    change θ g' * star (τ j g') = _
    rw [hθreg g' hg.2.1, transportedEllipticCharacter_eq hdeg hΘ hg]
  · intro g' hg'
    change θ g' * star (τ j g') = 0
    rw [hθzero g' hg', zero_mul]

end Langlands.JacquetLanglands
