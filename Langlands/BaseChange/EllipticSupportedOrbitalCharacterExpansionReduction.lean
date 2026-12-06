import Langlands.BaseChange.CentralCharacterOrbitalIntegral
import Langlands.BaseChange.EllipticSupportedOrbitalCharacterExpansionStatement
import Langlands.ClassFieldTheory.Local.LocalDivisionAlgebraExistence
import Langlands.Group.GL.CentralQuotientMeasure
import Langlands.JacquetLanglands.CorrespondenceInputs.RegularEllipticCorrespondenceProof
import Langlands.JacquetLanglands.CorrespondenceInputs.UnitaryDivisionTransfer
import Langlands.JacquetLanglands.DivisionCentralCharacterTwist
import Langlands.JacquetLanglands.DivisionTransportedClassFunction
import Langlands.Representation.Category.CentralCharacterRegularity
import Langlands.Representation.Classification.SquareIntegrableLanglandsClassificationReduction
import Langlands.Representation.Finite.CentralCharacterFiniteExpansion
import Langlands.Representation.Smooth.Schur.Proof
import Langlands.Topology.CompactOpen.CompactCentralNormalCore
import Mathlib.Algebra.Star.BigOperators

/-!
# Elliptic character expansion of elliptically supported test functions, from the inverse
Jacquet–Langlands transfer

This module proves `EllipticSupportedOrbitalCharacterExpansionStatement` from
`UnitaryDivisionTransferExistenceStatement`. For a test function `h` on `G = GL_n(F)` supported
in the regular elliptic set and a unitary character `χ` of the centre, the `χ`-weighted orbital
integral `Λ` of `h` is a conjugation-invariant function on the regular elliptic set that
transforms under the centre by `χ⁻¹`. If `Λ` vanishes identically on the regular elliptic set,
the empty expansion works. Otherwise `χ` is smooth, and `Λ` is transported to the units of a
central division algebra `D` of dimension `n ^ 2`, where it becomes a locally constant class
function. Its complex conjugate is invariant under an open normal subgroup, so it is a finite
linear combination of traces of finite-dimensional irreducible representations of `Dˣ` with
central character `χ`. The Jacquet–Langlands partners on `G` of the constituents whose traces
do not vanish on the regular units are square-integrable with central character `χ`, and the
character relation turns the expansion on `Dˣ` into the required expansion on `G`.
-/

noncomputable section

open scoped Topology

namespace Langlands.BaseChange

open MeasureTheory HarmonicAnalysis Filter
open Langlands.JacquetLanglands Langlands.CentralSimple Langlands.Classification
open Langlands.FiniteRep

universe u uV uW

section Lemmas

/-- The carrier of an irreducible representation is nonzero. -/
private theorem nontrivial_of_isIrreducible {G : Type*} [Group G] {W : Type*} [AddCommGroup W]
    [Module ℂ W] {ρ : Representation ℂ G W} (h : ρ.IsIrreducible) : Nontrivial W := by
  have := (Representation.irreducible_iff_isSimpleModule_asModule ρ).mp h
  exact IsSimpleModule.nontrivial (MonoidAlgebra ℂ G) ρ.asModule

/-- Every element of the centre of `GL_n(F)` is a scalar matrix. -/
private theorem exists_scalarToCenter_eq {F : Type u} [Field F] {n : ℕ}
    (z : Subgroup.center (GeneralLinear n F)) :
    ∃ a : Fˣ, GeneralLinear.scalarToCenter a = z := by
  have hz : (z : GeneralLinear n F) ∈ (Matrix.GeneralLinearGroup.scalar (Fin n)).range :=
    (Matrix.GeneralLinearGroup.center_eq_range_scalar (n := Fin n) (R := F)).le z.2
  obtain ⟨a, ha⟩ := hz
  exact ⟨a, Subtype.ext ha⟩

/-- Every central unit of a central division algebra is a scalar. -/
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

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ}

/-- Some scalar of `GL_n(F)`, `0 < n`, has normalized absolute determinant different from `1`. -/
private theorem exists_determinantNorm_scalar_ne_one (hn : 0 < n) :
    ∃ a : Fˣ, ((determinantNorm F n
      (GeneralLinear.scalarToCenter (n := n) a : GeneralLinear n F) : NNReal) : ℝ) ≠ 1 := by
  obtain ⟨a, ha⟩ := Plancherel.fieldOrderUnits_surjective F (Multiplicative.ofAdd (1 : ℤ))
  refine ⟨a, fun h1 => ?_⟩
  have hdet : GeneralLinear.determinant (GeneralLinear.scalar a : GeneralLinear n F) = a ^ n := by
    ext
    simp [GeneralLinear.determinant, GeneralLinear.scalar]
  have hu : Plancherel.fieldNormUnits F (a ^ n) = 1 := by
    rw [← hdet]
    exact Units.ext (NNReal.eq h1)
  rw [Plancherel.fieldNormUnits_eq_one_iff, map_pow, ha, ← ofAdd_nsmul] at hu
  have h2 : (n • (1 : ℤ)) = 0 := ofAdd_eq_one.mp hu
  simp only [nsmul_eq_mul, mul_one, Nat.cast_eq_zero] at h2
  omega

/-- An essentially square-integrable representation of `GL_n(F)`, `0 < n`, on a nonzero space
with a unitary central character is square-integrable. -/
private theorem isSquareIntegrable_of_essential_of_unitary {V : Type uV} [AddCommGroup V]
    [Module ℂ V] [Nontrivial V] (hn : 0 < n)
    {ρ : Representation ℂ (GeneralLinear n F) V} (h : IsEssentiallySquareIntegrable ρ)
    (c : UnitaryCentralCharacter ρ) : IsSquareIntegrable ρ := by
  obtain ⟨s, hs⟩ := h
  let _ := centralQuotientMeasurableSpace F n
  have _ := centralQuotientBorelSpace F n
  obtain ⟨μ, hμ⟩ := exists_isHaarMeasure_centralQuotient F n
  obtain ⟨_, cs, _⟩ := hs μ
  have c0 : UnitaryCentralCharacter
      (realPowerTwist (determinantNorm F n) (-(0 : ℝ)) ρ) := by
    simpa only [neg_zero, realPowerTwist_zero] using c
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  obtain ⟨a, ha⟩ := exists_determinantNorm_scalar_ne_one (F := F) hn
  have hs0 : s = 0 := exponent_eq_of_unitaryCentralCharacter (determinantNorm F n) cs c0 hv
    (GeneralLinear.scalarToCenter a) ha
  simpa only [hs0, neg_zero, realPowerTwist_zero] using hs

end Lemmas

/-- The complex conjugate of the inverse of a complex number of absolute value one is the
number itself. -/
theorem star_inv_eq_self_of_norm_eq_one {w : ℂ} (hw : ‖w‖ = 1) : star w⁻¹ = w := by
  have h1 : w * star w = 1 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hw]
    simp
  rw [star_inv₀, ← inv_eq_of_mul_eq_one_right h1, inv_inv]

/-- The complement of the zero set of a test function is closed, hence compact. -/
theorem isCompact_support_schwartzBruhat {X : Type*} [TopologicalSpace X]
    (h : SchwartzBruhat X) : IsCompact (Function.support (h : X → ℂ)) := by
  have hcl : IsClosed (Function.support (h : X → ℂ)) := by
    rw [← isOpen_compl_iff, Function.compl_support]
    exact (SchwartzBruhat.locallyConstant h).isOpen_fiber 0
  exact (SchwartzBruhat.hasCompactSupport h).of_isClosed_subset hcl (subset_tsupport _)

/-- `EllipticSupportedOrbitalCharacterExpansionStatement` follows from the existence of the
inverse Jacquet–Langlands transfer for representations of `Dˣ` with unitary central character. -/
theorem ellipticSupportedOrbitalCharacterExpansion_of_unitaryDivisionTransfer
    (hE : UnitaryDivisionTransferExistenceStatement.{u, uV, uW}) :
    EllipticSupportedOrbitalCharacterExpansionStatement.{u, uV} := by
  classical
  intro F _ _ _ _ _ n hn
  let _ : MeasurableSpace (GeneralLinear n F) := borel _
  have _ : BorelSpace (GeneralLinear n F) := ⟨rfl⟩
  have := LocalFieldTopology.generalLinear_t2Space F n
  have := LocalFieldTopology.generalLinear_locallyCompactSpace F n
  have := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F n
  let _ := centralQuotientMeasurableSpace F n
  intro χ hχunit μZ _ μ _ h hsupp
  let Λ : GeneralLinear n F → ℂ := centralOrbitalIntegral χ μZ μ (h : GeneralLinear n F → ℂ)
  -- Invariance properties of the weighted orbital integral.
  have : BorelSpace (GeneralLinear n F ⧸ Subgroup.center (GeneralLinear n F)) :=
    centralQuotientBorelSpace F n
  have := LocalFieldTopology.generalLinear_secondCountableTopology F n
  have : IsClosed (Subgroup.center (GeneralLinear n F) : Set (GeneralLinear n F)) := by
    rw [Subgroup.coe_center, ← Set.centralizer_univ]
    exact Set.isClosed_centralizer _
  have : μ.Regular := inferInstance
  have : μ.IsMulRightInvariant := GeneralLinear.haar_centralQuotient_isMulRightInvariant μ
  have hconjΛ (a γ : GeneralLinear n F) : Λ (a * γ * a⁻¹) = Λ γ :=
    centralOrbitalIntegral_conj χ μZ μ _ a γ
  have hcenterΛ (z : Subgroup.center (GeneralLinear n F)) (γ : GeneralLinear n F) :
      Λ (z.val * γ) = (χ z : ℂ)⁻¹ * Λ γ :=
    centralOrbitalIntegral_center_mul χ μZ μ _ z γ
  have hlocΛ (γ : GeneralLinear n F) (hγ : IsRegularElliptic γ) :
      ∀ᶠ x in 𝓝 γ, Λ x = Λ γ :=
    centralOrbitalIntegral_eventually_eq hn χ μZ μ h hγ
  -- If the orbital integral vanishes on the regular elliptic set, the empty sum works.
  by_cases hzero : ∀ γ : GeneralLinear n F, IsRegularElliptic γ → Λ γ = 0
  · refine ⟨0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
      fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
      fun γ hγ θ _ => ?_⟩
    rw [Finset.univ_eq_empty, Finset.sum_empty]
    exact hzero γ hγ
  push Not at hzero
  obtain ⟨γ₀, hγ₀, hΛγ₀⟩ := hzero
  -- Otherwise the central character is smooth.
  have hker : IsOpen (χ.ker : Set (Subgroup.center (GeneralLinear n F))) := by
    refine Subgroup.isOpen_of_mem_nhds (g := 1) χ.ker ?_
    have ht : Tendsto (fun z : Subgroup.center (GeneralLinear n F) => z.val * γ₀) (𝓝 1)
        (𝓝 γ₀) := by
      have hc : Continuous fun z : Subgroup.center (GeneralLinear n F) => z.val * γ₀ :=
        continuous_subtype_val.mul continuous_const
      simpa using hc.tendsto 1
    filter_upwards [ht.eventually (hlocΛ γ₀ hγ₀)] with z hz
    rw [hcenterΛ] at hz
    have h1 : (χ z : ℂ)⁻¹ = 1 := mul_right_cancel₀ hΛγ₀ (hz.trans (one_mul _).symm)
    exact Units.ext (inv_eq_one.mp h1)
  let ω : Fˣ →* ℂˣ := χ.comp GeneralLinear.scalarToCenter
  have hωunit (a : Fˣ) : ‖(ω a : ℂ)‖ = 1 := hχunit _
  have hωloc : IsLocallyConstant ω :=
    isLocallyConstant_of_isOpen_character_ker ω
      (hker.preimage (GeneralLinear.scalarContinuous.continuous.subtype_mk _))
  have hcovΛ (a : Fˣ) (γ : GeneralLinear n F) :
      Λ (GeneralLinear.scalar a * γ) = (ω a : ℂ)⁻¹ * Λ γ :=
    hcenterΛ (GeneralLinear.scalarToCenter a) γ
  -- The orbital integral is supported on central translates of conjugates of a compact set of
  -- regular elliptic elements.
  let C : Set (GeneralLinear n F) := Function.support (h : GeneralLinear n F → ℂ)
  have hC : IsCompact C := isCompact_support_schwartzBruhat h
  have hCreg (c : GeneralLinear n F) (hc : c ∈ C) : IsRegularElliptic c := hsupp hc
  have hsuppΛ (γ : GeneralLinear n F) (_ : IsRegularElliptic γ) (hγ : Λ γ ≠ 0) :
      ∃ (a : Fˣ) (c : GeneralLinear n F), c ∈ C ∧
        (GeneralLinear.scalar a * γ).val.charpoly = c.val.charpoly := by
    obtain ⟨z, x, hzx⟩ := exists_ne_zero_of_centralOrbitalIntegral_ne_zero χ μZ μ hγ
    obtain ⟨a, ha⟩ := exists_scalar_of_mem_center F n z.2
    refine ⟨a, z.val * (x * γ * x⁻¹), hzx, ?_⟩
    have hc : z.val * (x * γ * x⁻¹) = x * (GeneralLinear.scalar a * γ) * x⁻¹ := by
      have hzx' : z.val * x = x * z.val := (Subgroup.mem_center_iff.mp z.2 x).symm
      rw [ha]
      simp only [mul_assoc]
      rw [← mul_assoc z.val x, hzx', mul_assoc]
    have hval : (x * (GeneralLinear.scalar a * γ) * x⁻¹).val =
        x.val * (GeneralLinear.scalar a * γ).val * (x.val)⁻¹ := by
      rw [Units.val_mul, Units.val_mul, Matrix.coe_units_inv]
    rw [hc, hval, Matrix.charpoly_units_conj x]
  -- A central division algebra of dimension `n ^ 2`.
  obtain ⟨D, _, _, _, _, hdim⟩ :=
    Langlands.ClassFieldTheory.Local.exists_centralDivisionAlgebra_finrank_eq_sq F hn
  let : TopologicalSpace D := moduleTopology F D
  have : IsModuleTopology F D := ⟨rfl⟩
  have := units_isTopologicalGroup F D
  have := units_t2Space F D
  have := units_locallyCompactSpace F D
  have := units_totallyDisconnectedSpace F D
  have : CompactSpace (Dˣ ⧸ Subgroup.center Dˣ) := compactSpace_divisionCentralQuotient F D
  have hdeg : reducedDegree F D = n := by
    have h := (reducedNorm_degree_spec F D).2
    rw [hdim, ← pow_two] at h
    exact (Nat.pow_left_injective two_ne_zero h).symm
  let i : Fˣ →* Dˣ := Units.map (algebraMap F D : F →* D)
  have hi (a : Fˣ) : i a ∈ Subgroup.center Dˣ :=
    Subgroup.mem_center_iff.mpr fun b =>
      Units.ext ((Algebra.commutes (a : F) (b : D)).symm)
  -- The complex conjugate of the transported orbital integral on `Dˣ`.
  let f : Dˣ → ℂ := fun g => star (divisionTransport hdeg Λ g)
  have hfloc : IsLocallyConstant f :=
    (isLocallyConstant_divisionTransport hdeg hconjΛ hlocΛ hC hCreg hsuppΛ).comp star
  have hfω (a : Fˣ) (g : Dˣ) : f (i a * g) = (ω a : ℂ) * f g := by
    change star (divisionTransport hdeg Λ (i a * g)) = _
    rw [divisionTransport_scalar_mul hdeg hconjΛ (fun a => (ω a : ℂ)⁻¹) hcovΛ a g, star_mul',
      star_inv_eq_self_of_norm_eq_one (hωunit a)]
  have hfconj (a g : Dˣ) : f (a⁻¹ * g * a) = f g :=
    congrArg star (divisionTransport_conj hdeg hconjΛ a g)
  -- A level and a twist for the finite expansion.
  obtain ⟨χt, hχt, hχtunit, hχtfin⟩ := exists_unitaryTwist_finite_range F D ω hωloc hωunit
  obtain ⟨U, hUnormal, hU, hUN, hUf⟩ := exists_isOpen_normal_rightInvariant F D f hfloc
    (fun a => (ω a : ℂ)) hfω (N := (χt.ker : Set Dˣ))
    ((hχt.isOpen_fiber 1).mem_nhds (map_one χt))
  have : U.Normal := hUnormal
  have hUχ (u : Dˣ) (hu : u ∈ U) : χt u = 1 := hUN hu
  have : (i.range ⊔ U).FiniteIndex := by
    apply finiteIndex_of_open_of_center_le
    · exact Subgroup.isOpen_mono (show U ≤ i.range ⊔ U from le_sup_right) hU
    · intro z hz'
      obtain ⟨a, ha⟩ := exists_scalar_eq_center_unit (F := F) ⟨z, hz'⟩
      exact (show i.range ≤ i.range ⊔ U from le_sup_left) ⟨a, ha⟩
  obtain ⟨J, _, B, c, hB, -, -, hfexp⟩ :=
    exists_centralCharacterFiniteExpansion.{u, u, uW} i hi ω U hU f hfω hfconj hUf
      χt hχt hUχ hχtunit hχtfin
  -- The Jacquet–Langlands partners of the constituents.
  have hBadm (j : J) : IsAdmissible (B j).representation := by
    have : FiniteDimensional ℂ (B j) := (hB j).1
    exact isAdmissible_of_finiteDimensional (B j).isSmooth
  have hAex (j : J) : ∃ A : SmoothRep.{0, u, uV} ℂ (GeneralLinear n F),
      IsJacquetLanglandsSmoothPair F D n A (B j) :=
    hE F D n hdim (B j) (hB j).2.1 (hBadm j) ⟨ω, (hB j).2.2, hωunit⟩
  choose A hAB using hAex
  have hpair (j : J) :
      IsJacquetLanglandsPair F D n (A j).representation (B j).representation := hAB j
  let τ (j : J) (g : Dˣ) : ℂ := LinearMap.trace ℂ (B j) ((B j).representation g)
  have hτ (j : J) (g : Dˣ) : HasCharacterValue (B j).representation (hBadm j) g (τ j g) := by
    have : FiniteDimensional ℂ (B j) := (hB j).1
    exact hasCharacterValue_trace (B j).representation (hBadm j) g
  -- The constituents whose traces do not vanish on the regular units.
  let J' : Finset J := Finset.univ.filter fun j => ∃ g' : Dˣ, IsRegular F D g' ∧ τ j g' ≠ 0
  have hcent (j : J) (hj : j ∈ J') : HasCentralCharacterRep (A j).representation χ := by
    obtain ⟨g', hg'reg, hτne⟩ := (Finset.mem_filter.mp hj).2
    obtain ⟨γ, hγ⟩ := exists_corresponds_of_reducedDegree_eq hdeg hg'reg
    obtain ⟨χ', ⟨_, hχ'⟩, _⟩ :=
      admissibleSchur_centralCharacter (A j).representation (hpair j).isAdmissible
        (hpair j).isIrreducible
    obtain ⟨b, hbA, hbB⟩ := (hpair j).2.2.2.2.2.2 γ g' hγ
    have hbne : b ≠ 0 := by rwa [hbB.unique (hτ j g')]
    have hχ'ω (a : Fˣ) : χ' (GeneralLinear.scalarToCenter a) = ω a := by
      apply Units.ext
      have heq := (hpair j).character_eq (hγ.scalar_mul a)
        (hasCharacterValue_mul_left_of_scalar hbA (hχ' (GeneralLinear.scalarToCenter a)))
        (hasCharacterValue_mul_left_of_scalar hbB ((hB j).2.2 a))
      have hsign : ((-1 : ℂ) ^ (n - 1) * b) ≠ 0 :=
        mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) hbne
      apply mul_right_cancel₀ hsign
      exact heq.trans (by ring)
    intro z v
    obtain ⟨a, rfl⟩ := exists_scalarToCenter_eq z
    rw [hχ', hχ'ω]
    rfl
  have hsq (j : J) (hj : j ∈ J') : IsSquareIntegrable (A j).representation := by
    have : Nontrivial (A j) := nontrivial_of_isIrreducible (hpair j).isIrreducible
    exact isSquareIntegrable_of_essential_of_unitary hn (hpair j).isEssentiallySquareIntegrable
      ⟨χ, hker, hχunit, hcent j hj⟩
  -- Reindex the selected constituents by `Fin k`.
  let e : Fin J'.card ≃ J' := J'.equivFin.symm
  refine ⟨J'.card, fun k => A (e k), fun k => inferInstance, fun k => inferInstance,
    fun k => (A (e k)).representation, fun k => hsq (e k) (e k).2,
    fun k => (-1) ^ (n - 1) * star (c (e k)), fun k => (hpair (e k)).isIrreducible,
    fun k => hcent (e k) (e k).2, fun γ hγ θ hθ => ?_⟩
  obtain ⟨g', hg'⟩ := regularEllipticCorrespondence F D n hdim γ hγ
  have hΛ : Λ γ = star (f g') := by
    change Λ γ = star (star (divisionTransport hdeg Λ g'))
    rw [star_star, divisionTransport_eq hdeg hconjΛ hg']
  change Λ γ = _
  rw [hΛ, hfexp g', star_sum]
  have hsel : ∑ j ∈ J', star (c j * τ j g') = ∑ j, star (c j * τ j g') := by
    apply Finset.sum_filter_of_ne
    intro j _ hj
    refine ⟨g', hg'.2.1, fun hτ0 => hj ?_⟩
    rw [hτ0, mul_zero, star_zero]
  change ∑ j, star (c j * τ j g') = _
  rw [← hsel, ← Finset.sum_coe_sort J', ← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun k _ => ?_
  obtain ⟨b, hbA, hbB⟩ := (hpair (e k)).2.2.2.2.2.2 γ g' hg'
  have hb : b = τ (e k) g' := hbB.unique (hτ (e k) g')
  have hθk : θ k = (-1) ^ (n - 1) * b := (hθ k).unique hbA
  have hs : ((-1 : ℂ) ^ (n - 1)) * (-1) ^ (n - 1) = 1 := by
    rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  rw [hθk, ← hb, star_mul', star_mul', star_pow, star_neg, star_one]
  linear_combination (-(star (c (e k)) * star b)) * hs

end Langlands.BaseChange
