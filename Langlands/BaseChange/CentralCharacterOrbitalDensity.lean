import Langlands.BaseChange.TwistedTemperedOrbitalDensity
import Langlands.BaseChange.ProperInducedVanishingOrbitalUntwisted
import Langlands.BaseChange.RegularSemisimpleOrbit
import Langlands.BaseChange.CentralQuotientWindowMeasure
import Langlands.BaseChange.TwistedCharacter.CentralFolding
import Langlands.Representation.Twist.UnitaryModCenterProof
import Langlands.Representation.Twist.SubquotientProof
import Langlands.Representation.Twist.AdmissibilityProof

/-!
# Orbital integrals of test functions killing the tempered characters of one central character

Untwisted tempered density for `GL_n(F)` (`orbitalIntegral_eq_zero_of_temperedTraces`) and its
version with a fixed unitary central character `χ`
(`centralAverage_orbitalIntegral_eq_zero_of_temperedTraces`): if the characters of the
irreducible admissible tempered representations with central character `χ` vanish at a
Schwartz–Bruhat function `φ`, then the `χ`-weighted central averages
`∫_Z χ(z) O_γ(φ(z ·)) dμZ(z)` of its orbital integrals vanish at every regular semisimple `γ`.
See the paired Markdown.
-/

noncomputable section

namespace Langlands.BaseChange

open MeasureTheory HarmonicAnalysis GeneralLinear
open Langlands.QuotientIntegration Langlands.TraceFormula Langlands.JacquetLanglands

universe u uW

open scoped Pointwise

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

/-! ## Untwisted tempered density -/

section Untwisted

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {n : ℕ}

/-- Tempered density for `GL_n(F)` (Arthur–Clozel 1989, Chapter 1, Proposition 2.7, at
`E = F`, `σ = 1`): a Schwartz–Bruhat function `φ` on `GL_n(F)`, `0 < n`, at which the character
of every irreducible admissible tempered representation (carrier in `Type uW`) vanishes has
vanishing orbital integrals at every regular semisimple `γ`, for every right Haar measure on
the centralizer of `γ` and every compatible quotient measure. -/
theorem orbitalIntegral_eq_zero_of_temperedTraces (hn : 0 < n)
    [MeasurableSpace (GeneralLinear n F)] [BorelSpace (GeneralLinear n F)]
    [T2Space (GeneralLinear n F)] [LocallyCompactSpace (GeneralLinear n F)]
    [TotallyDisconnectedSpace (GeneralLinear n F)]
    (μ : Measure (GeneralLinear n F)) [μ.IsHaarMeasure] (φ : SchwartzBruhat (GeneralLinear n F))
    (hφ : ∀ (W : Type uW) [AddCommGroup W] [Module ℂ W]
      (π : Representation ℂ (GeneralLinear n F) W) (hπ : IsAdmissible π),
      π.IsIrreducible → IsTemperedRep π → Character.distribution μ π hπ φ = 0)
    (γ : GeneralLinear n F) (hγ : IsRegularSemisimple γ)
    (μγ : Measure (glCentralizer γ)) [μγ.IsHaarMeasure] [μγ.IsMulRightInvariant]
    (νγ : Measure (LeftQuotient (glCentralizer γ)))
    (hν : IsCompatible (glCentralizer γ) μ μγ νγ) :
    orbitalIntegral γ νγ φ = 0 := by
  obtain ⟨r, rfl⟩ : ∃ r, n = r + 1 := ⟨n - 1, by omega⟩
  obtain ⟨hborel⟩ := ‹BorelSpace (GeneralLinear (r + 1) F)›
  subst hborel
  let _ : MeasurableSpace (GeneralLinear (r + 1) F) := borel _
  have _ : BorelSpace (GeneralLinear (r + 1) F) := ⟨rfl⟩
  have hσ := twistedTemperedOrbitalDensity.{u, u, uW} F F 1 1 (r + 1) isCyclicAlgebra_one hn μ φ
    (by
      intro W _ _ π hπ hirr htemp A
      obtain ⟨a, ha⟩ := exists_twistedDistribution_eq_smul_of_equiv μ
        (entrywiseAut (1 : F ≃ₐ[F] F) (r + 1)) hπ hirr hπ (Representation.Equiv.refl _)
        (sigmaIntertwinerOne (r + 1) π) A
      rw [ha, LinearMap.smul_apply, sigmaIntertwinerOne_toLinearMap, ← Module.End.one_eq_id,
        twistedDistribution_one, hφ W π hπ hirr htemp, smul_zero])
    γ ((isSigmaRegular_one_one_iff γ).2 hγ)
  exact orbitalIntegral_eq_zero_of_twist_eq_id (entrywiseAut_one_toMonoidHom (r + 1)) μ φ γ
    (by intro μδ i₁ i₂ νδ hνδ; exact @hσ μδ i₁ i₂ νδ hνδ) μγ νγ hν

end Untwisted

/-! ## The determinant degree on the centre -/

section Degree

open Plancherel

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ}

theorem isLocallyConstant_determinantOrder_toAdd :
    IsLocallyConstant fun g : GeneralLinear n F => (determinantOrder F n g).toAdd :=
  (IsLocallyConstant.iff_continuous _).mpr (continuous_determinantOrder_toAdd F n)

theorem determinantOrder_toAdd_scalar (a : Fˣ) :
    (determinantOrder F n (GeneralLinear.scalar a)).toAdd = n * (fieldOrderUnits F a).toAdd := by
  simpa using determinantOrder_scalar_mul F n a 1

/-- The determinant degree of a central element is divisible by `n`. -/
theorem dvd_determinantOrder_toAdd_center (z : Subgroup.center (GeneralLinear n F)) :
    (n : ℤ) ∣ (determinantOrder F n z).toAdd := by
  obtain ⟨a, ha⟩ := exists_scalar_of_mem_center F n z.2
  rw [← ha, determinantOrder_toAdd_scalar]
  exact dvd_mul_right _ _

/-- Some central element (the scalar matrix of a uniformizer) has determinant degree `n`. -/
theorem exists_center_determinantOrder_toAdd_eq :
    ∃ ϖ : Subgroup.center (GeneralLinear n F), (determinantOrder F n ϖ).toAdd = n := by
  obtain ⟨a, ha⟩ := fieldOrderUnits_surjective F (Multiplicative.ofAdd 1)
  refine ⟨GeneralLinear.scalarToCenter a, ?_⟩
  change (determinantOrder F n (GeneralLinear.scalar a)).toAdd = n
  rw [determinantOrder_toAdd_scalar, ha, toAdd_ofAdd, mul_one]

/-- The central elements of determinant degree zero (the scalar matrices of the units of the
valuation ring) form a compact set. -/
theorem isCompact_center_determinantOrder_eq_zero (hn : 0 < n) :
    IsCompact {z : Subgroup.center (GeneralLinear n F) |
      (determinantOrder F n z).toAdd = 0} := by
  have hK : IsCompact (GeneralLinear.scalarToCenter (n := n) '' (FML.unitGroup F : Set Fˣ)) :=
    (isCompact_unitGroup F).image (GeneralLinear.scalarContinuous.continuous.subtype_mk _)
  refine hK.of_isClosed_subset ?_ ?_
  · exact isClosed_eq ((continuous_determinantOrder_toAdd F n).comp continuous_subtype_val)
      continuous_const
  · intro z hz
    obtain ⟨a, ha⟩ := exists_scalar_of_mem_center F n z.2
    refine ⟨a, ?_, Subtype.ext ha⟩
    have h0 : (n : ℤ) * (fieldOrderUnits F a).toAdd = 0 := by
      rw [← determinantOrder_toAdd_scalar, ha]
      exact hz
    have h1 : (fieldOrderUnits F a).toAdd = 0 := by
      rcases mul_eq_zero.mp h0 with h | h
      · exact absurd h (by exact_mod_cast hn.ne')
      · exact h
    rw [SetLike.mem_coe, ← fieldOrderUnits_ker, MonoidHom.mem_ker]
    exact toAdd_eq_zero.mp h1

end Degree

/-! ## Sums over the cosets of a subgroup of finite index in the degree-zero part -/

section CosetSum

variable {C : Type*} [Group C]

/-- Let `D : C → ℤ` be a homomorphism with values in `n ℤ` and `D ϖ = n`, let `U` be a
subgroup of finite index of `C⁰ = ker D`, and let `g` be right `U`-invariant with `g z = 0`
unless `D z + j ∈ s`. Then `g` is the finite sum of its values at the points
`u ϖ^{(k - j)/n}` (`u` running over representatives of `C⁰ / U`, `k ∈ s`, `k ≡ j mod n`)
times the indicator functions of the cosets of `U` through these points. -/
theorem eq_sum_indicator_of_invariant (hcomm : ∀ a b : C, a * b = b * a)
    (D : C →* Multiplicative ℤ) {n : ℕ} (hn : 0 < n) (hdiv : ∀ z, (n : ℤ) ∣ (D z).toAdd) (ϖ : C)
    (hϖ : (D ϖ).toAdd = n) (U : Subgroup C) [Finite (D.ker ⧸ U.subgroupOf D.ker)]
    (hUZ : U ≤ D.ker) (s : Finset ℤ) (j : ℤ) (g : C → ℂ)
    (hgU : ∀ y, ∀ b ∈ U, g (y * b) = g y) (hgs : ∀ z, (D z).toAdd + j ∉ s → g z = 0)
    (z : C) :
    g z = ∑ u ∈ quotientRepresentatives D.ker U,
      ∑ k ∈ s.filter (fun k => k % (n : ℤ) = j % n),
        ((u * ϖ ^ ((k - j) / n)) • (U : Set C)).indicator
          (fun _ => g (u * ϖ ^ ((k - j) / n))) z := by
  classical
  set Q := quotientRepresentatives D.ker U with hQ
  set I := s.filter (fun k => k % (n : ℤ) = j % n) with hI
  have hDw : ∀ u ∈ Q, ∀ k ∈ I, (D (u * ϖ ^ ((k - j) / n))).toAdd = k - j := by
    intro u hu k hk
    have hdvd : (n : ℤ) ∣ k - j := Int.ModEq.dvd ((Finset.mem_filter.mp hk).2).symm
    have hu0 : D u = 1 := mem_of_mem_quotientRepresentatives hu
    rw [map_mul, map_zpow, hu0, one_mul, toAdd_zpow, hϖ, smul_eq_mul,
      Int.ediv_mul_cancel hdvd]
  obtain ⟨a, ha⟩ := hdiv z
  set z₀ : C := z * ϖ ^ (-a) with hz₀def
  have hz₀ : z₀ ∈ D.ker := by
    rw [MonoidHom.mem_ker, ← toAdd_eq_zero, hz₀def, map_mul, map_zpow, toAdd_mul, toAdd_zpow,
      ha, hϖ, smul_eq_mul]
    ring
  set q : D.ker ⧸ U.subgroupOf D.ker := QuotientGroup.mk ⟨z₀, hz₀⟩ with hqdef
  set u₀ : C := ((Quotient.out q : D.ker) : C) with hu₀def
  have hu₀Q : u₀ ∈ Q := by
    rw [hQ]
    unfold quotientRepresentatives
    exact Finset.mem_image.mpr ⟨q, @Finset.mem_univ _ (Fintype.ofFinite _) q, rfl⟩
  have hb₀ : u₀⁻¹ * z₀ ∈ U := by
    have h : (QuotientGroup.mk (Quotient.out q) : D.ker ⧸ U.subgroupOf D.ker) =
        QuotientGroup.mk ⟨z₀, hz₀⟩ := by
      rw [← hqdef]
      exact Quotient.out_eq' q
    rw [QuotientGroup.eq, Subgroup.mem_subgroupOf] at h
    exact h
  set k₀ : ℤ := j + n * a with hk₀def
  have hk₀a : (k₀ - j) / n = a := by
    rw [hk₀def, add_sub_cancel_left]
    exact Int.mul_ediv_cancel_left _ (by exact_mod_cast hn.ne')
  have hk₀mod : k₀ % (n : ℤ) = j % n := by
    rw [hk₀def, Int.add_mul_emod_self_left]
  -- `z` lies in the coset through `u₀ ϖ^a`
  have hzinv : (u₀ * ϖ ^ ((k₀ - j) / n))⁻¹ * z = u₀⁻¹ * z₀ := by
    rw [hk₀a, hz₀def]
    calc (u₀ * ϖ ^ a)⁻¹ * z = (ϖ ^ a)⁻¹ * (u₀⁻¹ * z) := by group
      _ = u₀⁻¹ * z * (ϖ ^ a)⁻¹ := hcomm _ _
      _ = u₀⁻¹ * (z * ϖ ^ (-a)) := by group
  have hzmem : z ∈ (u₀ * ϖ ^ ((k₀ - j) / n)) • (U : Set C) := by
    rw [Set.mem_smul_set_iff_inv_smul_mem, smul_eq_mul, hzinv]
    exact hb₀
  have hzmem' : (u₀ * ϖ ^ ((k₀ - j) / n))⁻¹ * z ∈ U := by
    rw [hzinv]
    exact hb₀
  -- uniqueness of the coset
  have huniq : ∀ u ∈ Q, ∀ k ∈ I, z ∈ (u * ϖ ^ ((k - j) / n)) • (U : Set C) →
      u = u₀ ∧ k = k₀ := by
    intro u hu k hk hz
    rw [Set.mem_smul_set_iff_inv_smul_mem, smul_eq_mul] at hz
    have h0 : (D ((u * ϖ ^ ((k - j) / n))⁻¹ * z)).toAdd = 0 := by
      rw [hUZ hz, toAdd_one]
    rw [map_mul, map_inv, toAdd_mul, toAdd_inv, hDw u hu k hk, ha] at h0
    have hkk : k = k₀ := by
      rw [hk₀def]
      linarith
    subst hkk
    refine ⟨?_, rfl⟩
    have h1 : u⁻¹ * u₀ ∈ U := by
      have h2 := U.mul_mem hz (U.inv_mem hzmem')
      have h3 : (u * ϖ ^ ((k₀ - j) / n))⁻¹ * z * ((u₀ * ϖ ^ ((k₀ - j) / n))⁻¹ * z)⁻¹ =
          u⁻¹ * u₀ := by
        calc (u * ϖ ^ ((k₀ - j) / n))⁻¹ * z * ((u₀ * ϖ ^ ((k₀ - j) / n))⁻¹ * z)⁻¹ =
            (ϖ ^ ((k₀ - j) / n))⁻¹ * (u⁻¹ * u₀) * ϖ ^ ((k₀ - j) / n) := by group
          _ = u⁻¹ * u₀ := by
            rw [hcomm _ (u⁻¹ * u₀), mul_assoc, inv_mul_cancel, mul_one]
      rw [← h3]
      exact h2
    obtain ⟨q', -, hq'⟩ := Finset.mem_image.mp hu
    have hqq : q' = q := by
      rw [← Quotient.out_eq' q', ← Quotient.out_eq' q]
      change (QuotientGroup.mk (Quotient.out q') : D.ker ⧸ U.subgroupOf D.ker) =
        QuotientGroup.mk (Quotient.out q)
      rw [QuotientGroup.eq, Subgroup.mem_subgroupOf]
      change ((Quotient.out q' : D.ker) : C)⁻¹ * ((Quotient.out q : D.ker) : C) ∈ U
      rw [hq', ← hu₀def]
      exact h1
    rw [← hq', hqq]
  by_cases hk₀s : k₀ ∈ s
  · have hk₀I : k₀ ∈ I := Finset.mem_filter.mpr ⟨hk₀s, hk₀mod⟩
    rw [Finset.sum_eq_single u₀, Finset.sum_eq_single k₀]
    · rw [Set.indicator_of_mem hzmem]
      have hz' : z = u₀ * ϖ ^ ((k₀ - j) / n) * ((u₀ * ϖ ^ ((k₀ - j) / n))⁻¹ * z) := by
        rw [mul_inv_cancel_left]
      conv_lhs => rw [hz']
      exact hgU _ _ (by rw [hzinv]; exact hb₀)
    · intro k hk hne
      rw [Set.indicator_of_notMem]
      intro hz
      exact hne (huniq u₀ hu₀Q k hk hz).2
    · intro h
      exact absurd hk₀I h
    · intro u hu hne
      refine Finset.sum_eq_zero fun k hk => ?_
      rw [Set.indicator_of_notMem]
      intro hz
      exact hne (huniq u hu k hk hz).1
    · intro h
      exact absurd hu₀Q h
  · rw [hgs z (by rw [ha]; convert hk₀s using 1; rw [hk₀def]; ring_nf)]
    symm
    refine Finset.sum_eq_zero fun u hu => Finset.sum_eq_zero fun k hk => ?_
    rw [Set.indicator_of_notMem]
    intro hz
    have hkk := (huniq u hu k hk hz).2
    subst hkk
    exact hk₀s (Finset.mem_filter.mp hk).1

end CosetSum

/-! ## Integrals of functions that are invariant under an open subgroup of the degree-zero part -/

section CosetIntegral

variable {C : Type*} [Group C] [TopologicalSpace C] [IsTopologicalGroup C] [MeasurableSpace C]
  [BorelSpace C]

/-- In the situation of `eq_sum_indicator_of_invariant`, if moreover `U` is open of finite
measure for a left-invariant measure `μ`, then `g` is integrable and its integral is
`μ(U)` times the sum of its values at the points `u ϖ^{(k - j)/n}`. -/
theorem integrable_and_integral_eq_of_invariant (μ : Measure C) [μ.IsMulLeftInvariant]
    (hcomm : ∀ a b : C, a * b = b * a)
    (D : C →* Multiplicative ℤ) {n : ℕ} (hn : 0 < n) (hdiv : ∀ z, (n : ℤ) ∣ (D z).toAdd) (ϖ : C)
    (hϖ : (D ϖ).toAdd = n) (U : Subgroup C) [Finite (D.ker ⧸ U.subgroupOf D.ker)]
    (hUZ : U ≤ D.ker) (hUo : IsOpen (U : Set C)) (hUμ : μ U ≠ ⊤) (s : Finset ℤ) (j : ℤ)
    (g : C → ℂ) (hgU : ∀ y, ∀ b ∈ U, g (y * b) = g y)
    (hgs : ∀ z, (D z).toAdd + j ∉ s → g z = 0) :
    Integrable g μ ∧ ∫ z, g z ∂μ = (μ.real (U : Set C) : ℂ) *
      ∑ u ∈ quotientRepresentatives D.ker U,
        ∑ k ∈ s.filter (fun k => k % (n : ℤ) = j % n), g (u * ϖ ^ ((k - j) / n)) := by
  have hg : g = fun z => ∑ u ∈ quotientRepresentatives D.ker U,
      ∑ k ∈ s.filter (fun k => k % (n : ℤ) = j % n),
        ((u * ϖ ^ ((k - j) / n)) • (U : Set C)).indicator
          (fun _ => g (u * ϖ ^ ((k - j) / n))) z :=
    funext (eq_sum_indicator_of_invariant hcomm D hn hdiv ϖ hϖ U hUZ s j g hgU hgs)
  have hmeas : ∀ w : C, MeasurableSet (w • (U : Set C)) := fun w => (hUo.smul w).measurableSet
  have hvol : ∀ w : C, μ (w • (U : Set C)) = μ U := fun w => measure_smul μ w _
  have hint : ∀ w : C, ∀ c : ℂ, Integrable ((w • (U : Set C)).indicator (fun _ => c)) μ := by
    intro w c
    refine IntegrableOn.integrable_indicator ?_ (hmeas w)
    exact integrableOn_const (by rw [hvol]; exact hUμ)
  refine ⟨?_, ?_⟩
  · rw [hg]
    exact integrable_finsetSum _ fun u _ => integrable_finsetSum _ fun k _ => hint _ _
  · conv_lhs => rw [hg]
    rw [integral_finsetSum _ fun u _ => integrable_finsetSum _ fun k _ => hint _ _,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [integral_finsetSum _ fun k _ => hint _ _, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [integral_indicator_const _ (hmeas _), Complex.real_smul, measureReal_def,
      measureReal_def, hvol]

end CosetIntegral

/-! ## Orbital integrals of central translates and of central folds -/

section Fold

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ}

/-- Evaluation of a finite sum of Schwartz–Bruhat functions. -/
theorem schwartzBruhat_sum_apply {X : Type*} [TopologicalSpace X] {ι : Type*} (s : Finset ι)
    (f : ι → SchwartzBruhat X) (x : X) : (∑ i ∈ s, f i) x = ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, ← ih]
    rfl

/-- The determinant degree is a class function. -/
theorem determinantOrder_toAdd_conj (g x : GeneralLinear n F) :
    (determinantOrder F n (x⁻¹ * g * x)).toAdd = (determinantOrder F n g).toAdd := by
  simp only [map_mul, map_inv, toAdd_mul, toAdd_inv]
  ring

theorem determinantOrder_toAdd_mul (g x : GeneralLinear n F) :
    (determinantOrder F n (g * x)).toAdd =
      (determinantOrder F n g).toAdd + (determinantOrder F n x).toAdd := by
  rw [map_mul, toAdd_mul]

/-- The central elements of degree zero are the kernel of the determinant degree on the
centre. -/
theorem mem_ker_center_determinantOrder_iff (z : Subgroup.center (GeneralLinear n F)) :
    z ∈ ((determinantOrder F n).comp (Subgroup.center (GeneralLinear n F)).subtype).ker ↔
      (determinantOrder F n z).toAdd = 0 := by
  rw [MonoidHom.mem_ker, toAdd_eq_zero]
  rfl

/-- The ordinary orbital integrand at a regular semisimple `γ` of a continuous compactly
supported function is integrable for every measure on `G_γ \ G` that is finite on compacts. -/
theorem integrable_orbitFunction (γ : GeneralLinear n F) (hγ : IsRegularSemisimple γ)
    (νγ : Measure (LeftQuotient (glCentralizer γ))) [IsFiniteMeasureOnCompacts νγ]
    {f : GeneralLinear n F → ℂ} (hf : Continuous f) (hfc : HasCompactSupport f) :
    Integrable (twistedOrbitFunction (MonoidHom.id (GeneralLinear n F)) γ f) νγ := by
  have : T2Space F := LocalFieldTopology.t2Space F
  have := LocalFieldTopology.generalLinear_locallyCompactSpace F n
  have := LocalFieldTopology.generalLinear_sigmaCompactSpace F n
  have hcont : Continuous (twistedOrbitFunction (MonoidHom.id (GeneralLinear n F)) γ f) := by
    rw [regularSemisimpleOrbitFunction_eq_comp γ hγ]
    exact hf.comp
      (continuous_subtype_val.comp (regularSemisimpleOrbitHomeomorph γ hγ).continuous)
  exact hcont.integrable_of_hasCompactSupport
    (hasCompactSupport_regularSemisimpleOrbitFunction γ hγ hfc)

/-- The orbital integrand of a left translate of a Schwartz–Bruhat function is integrable. -/
theorem integrable_orbitFunction_translate (γ : GeneralLinear n F)
    (hγ : IsRegularSemisimple γ) (νγ : Measure (LeftQuotient (glCentralizer γ)))
    [IsFiniteMeasureOnCompacts νγ] (φ : SchwartzBruhat (GeneralLinear n F))
    (w : GeneralLinear n F) :
    Integrable (twistedOrbitFunction (MonoidHom.id (GeneralLinear n F)) γ
      (fun x => φ (w * x))) νγ :=
  integrable_orbitFunction γ hγ νγ (φ.continuous.comp (continuous_const.mul continuous_id))
    (φ.hasCompactSupport.comp_homeomorph (Homeomorph.mulLeft w))

/-- Orbital integrals are additive on Schwartz–Bruhat functions translated by `w`. -/
theorem orbitalIntegral_translate_sub (γ : GeneralLinear n F)
    (hγ : IsRegularSemisimple γ) (νγ : Measure (LeftQuotient (glCentralizer γ)))
    [IsFiniteMeasureOnCompacts νγ] (φ₁ φ₂ : SchwartzBruhat (GeneralLinear n F))
    (w : GeneralLinear n F) :
    orbitalIntegral γ νγ (fun x => (φ₁ - φ₂) (w * x)) =
      orbitalIntegral γ νγ (fun x => φ₁ (w * x)) -
        orbitalIntegral γ νγ (fun x => φ₂ (w * x)) := by
  change ∫ q, twistedOrbitFunction (MonoidHom.id (GeneralLinear n F)) γ _ q ∂νγ =
    ∫ q, twistedOrbitFunction (MonoidHom.id (GeneralLinear n F)) γ _ q ∂νγ -
      ∫ q, twistedOrbitFunction (MonoidHom.id (GeneralLinear n F)) γ _ q ∂νγ
  rw [← integral_sub (integrable_orbitFunction_translate γ hγ νγ φ₁ w)
    (integrable_orbitFunction_translate γ hγ νγ φ₂ w)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun q => ?_)
  induction q using Quotient.inductionOn with
  | h x => rfl

/-- **Central averages as orbital integrals of a central fold.** Let `Z⁰` be the central
elements of determinant degree zero, `U ≤ Z⁰` an open subgroup on which `χ` is trivial and
under whose left translations `φ` is invariant, `s` a finite set of degrees outside of which
`φ` vanishes, and `ϖ` central of degree `n`. Then for a regular semisimple `γ`,
`z ↦ χ(z) O_γ(φ(z ·))` is integrable on the centre and its integral is `μZ(U)` times the
orbital integral at `γ` of the central fold of `φ` with residue `ord det γ`. -/
theorem integrable_and_integral_centralAverage_eq_centralFold (hn : 0 < n)
    [MeasurableSpace (GeneralLinear n F)] [BorelSpace (GeneralLinear n F)]
    (χ : Subgroup.center (GeneralLinear n F) →* ℂˣ) (φ : SchwartzBruhat (GeneralLinear n F))
    (U : Subgroup (Subgroup.center (GeneralLinear n F)))
    [Finite (((determinantOrder F n).comp (Subgroup.center (GeneralLinear n F)).subtype).ker ⧸
      U.subgroupOf ((determinantOrder F n).comp (Subgroup.center (GeneralLinear n F)).subtype).ker)]
    (hUZ : U ≤ ((determinantOrder F n).comp (Subgroup.center (GeneralLinear n F)).subtype).ker)
    (hUo : IsOpen (U : Set (Subgroup.center (GeneralLinear n F))))
    (hχU : ∀ u ∈ U, χ u = 1)
    (hφU : ∀ u ∈ U, ∀ x, φ ((u : GeneralLinear n F)⁻¹ * x) = φ x)
    (s : Finset ℤ)
    (hs0 : ∀ k ∉ s, sliceTest (fun g : GeneralLinear n F => (determinantOrder F n g).toAdd)
      isLocallyConstant_determinantOrder_toAdd k φ = 0)
    (ϖ : Subgroup.center (GeneralLinear n F)) (hϖ : (determinantOrder F n ϖ).toAdd = n)
    (μZ : Measure (Subgroup.center (GeneralLinear n F))) [μZ.IsMulLeftInvariant]
    (hUμ : μZ U ≠ ⊤) (γ : GeneralLinear n F) (hγ : IsRegularSemisimple γ)
    (νγ : Measure (LeftQuotient (glCentralizer γ))) [IsFiniteMeasureOnCompacts νγ] :
    Integrable (fun z => (χ z : ℂ) * orbitalIntegral γ νγ (fun x => φ (z.val * x))) μZ ∧
      ∫ z, (χ z : ℂ) * orbitalIntegral γ νγ (fun x => φ (z.val * x)) ∂μZ =
        (μZ.real (U : Set (Subgroup.center (GeneralLinear n F))) : ℂ) *
          orbitalIntegral γ νγ
            (centralFold (fun g : GeneralLinear n F => (determinantOrder F n g).toAdd)
              isLocallyConstant_determinantOrder_toAdd n
              (quotientRepresentatives
                ((determinantOrder F n).comp (Subgroup.center (GeneralLinear n F)).subtype).ker U)
              ϖ χ s (determinantOrder F n γ).toAdd φ) := by
  classical
  set d : GeneralLinear n F → ℤ := fun g => (determinantOrder F n g).toAdd with hd_def
  set D := (determinantOrder F n).comp (Subgroup.center (GeneralLinear n F)).subtype with hD
  set g : Subgroup.center (GeneralLinear n F) → ℂ :=
    fun z => (χ z : ℂ) * orbitalIntegral γ νγ (fun x => φ (z.val * x)) with hg
  have hsupp : ∀ x, d x ∉ s → φ x = 0 := by
    intro x hx
    have h : sliceTest d isLocallyConstant_determinantOrder_toAdd (d x) φ x = 0 := by
      rw [hs0 (d x) hx]
      rfl
    rw [sliceTest_apply] at h
    simpa using h
  have horb0 : ∀ z : Subgroup.center (GeneralLinear n F), d z + d γ ∉ s →
      orbitalIntegral γ νγ (fun x => φ (z.val * x)) = 0 := by
    intro z hz
    have h0 : twistedOrbitFunction (MonoidHom.id (GeneralLinear n F)) γ
        (fun x => φ (z.val * x)) = 0 := by
      funext q
      induction q using Quotient.inductionOn with
      | h x =>
        rw [twistedOrbitFunction_mk, Pi.zero_apply, MonoidHom.id_apply]
        apply hsupp
        change (determinantOrder F n (z.val * (x⁻¹ * γ * x))).toAdd ∉ s
        rw [determinantOrder_toAdd_mul, determinantOrder_toAdd_conj]
        exact hz
    change ∫ q, twistedOrbitFunction (MonoidHom.id (GeneralLinear n F)) γ _ q ∂νγ = 0
    simp only [h0, Pi.zero_apply, integral_zero]
  have hcomm : ∀ a b : Subgroup.center (GeneralLinear n F), a * b = b * a :=
    fun a b => Subtype.ext (Subgroup.mem_center_iff.mp b.2 a)
  have hgU : ∀ y, ∀ b ∈ U, g (y * b) = g y := by
    intro y b hb
    have hfun : (fun x => φ ((y * b : Subgroup.center (GeneralLinear n F)).val * x)) =
        fun x => φ (y.val * x) := by
      funext x
      have h1 : ((y * b : Subgroup.center (GeneralLinear n F)) : GeneralLinear n F) * x =
          (((b⁻¹ : Subgroup.center (GeneralLinear n F)) : GeneralLinear n F))⁻¹ *
            ((y : GeneralLinear n F) * x) := by
        rw [Subgroup.coe_mul, InvMemClass.coe_inv, inv_inv,
          Subgroup.mem_center_iff.mp b.2 (y : GeneralLinear n F), mul_assoc]
      rw [h1, hφU _ (U.inv_mem hb)]
    simp only [g]
    rw [hfun, map_mul, Units.val_mul, hχU b hb, Units.val_one, mul_one]
  have hgs : ∀ z, (D z).toAdd + d γ ∉ s → g z = 0 := by
    intro z hz
    simp only [g]
    rw [horb0 z hz, mul_zero]
  obtain ⟨hint, heq⟩ := integrable_and_integral_eq_of_invariant μZ hcomm D hn
    (fun z => dvd_determinantOrder_toAdd_center z) ϖ hϖ U hUZ hUo hUμ s (d γ) g hgU hgs
  refine ⟨hint, heq.trans ?_⟩
  congr 1
  set Q := quotientRepresentatives D.ker U with hQ
  set I := s.filter (fun k => k % (n : ℤ) = d γ % n) with hI
  have hfold : ∀ q, twistedOrbitFunction (MonoidHom.id (GeneralLinear n F)) γ
      ⇑(centralFold d isLocallyConstant_determinantOrder_toAdd n Q ϖ χ s (d γ) φ) q =
      ∑ u ∈ Q, ∑ k ∈ I, (χ (u * ϖ ^ ((k - d γ) / n)) : ℂ) *
        twistedOrbitFunction (MonoidHom.id (GeneralLinear n F)) γ
          (fun x => φ ((u * ϖ ^ ((k - d γ) / n) : Subgroup.center (GeneralLinear n F)).val * x))
          q := by
    intro q
    induction q using Quotient.inductionOn with
    | h x =>
      simp only [twistedOrbitFunction_mk, MonoidHom.id_apply]
      unfold centralFold
      rw [schwartzBruhat_sum_apply]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [schwartzBruhat_sum_apply]
      refine Finset.sum_congr rfl fun k _ => ?_
      change (χ _ : ℂ) * sliceTest d isLocallyConstant_determinantOrder_toAdd (d γ)
        (Hecke.TestFunction.leftTranslate _ φ) (x⁻¹ * γ * x) = _
      rw [sliceTest_apply, ite_eq_left_of_eq_true _ _ (eq_true (determinantOrder_toAdd_conj γ x)),
        Hecke.TestFunction.leftTranslate_apply, InvMemClass.coe_inv, inv_inv]
  have hint' : ∀ w : Subgroup.center (GeneralLinear n F), Integrable
      (twistedOrbitFunction (MonoidHom.id (GeneralLinear n F)) γ (fun x => φ (w.val * x))) νγ :=
    fun w => integrable_orbitFunction_translate γ hγ νγ φ w.val
  change _ = ∫ q, twistedOrbitFunction (MonoidHom.id (GeneralLinear n F)) γ _ q ∂νγ
  rw [integral_congr_ae (Filter.Eventually.of_forall hfold),
    integral_finsetSum _ fun u _ => integrable_finsetSum _ fun k _ => (hint' _).const_mul _]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [integral_finsetSum _ fun k _ => (hint' _).const_mul _]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [integral_const_mul]
  rfl

end Fold

/-! ## Tempered traces of the central folds -/

section FoldTraces

/-- Every subgroup of a subgroup of the centre is normal in it. -/
theorem subgroupOf_center_normal {G : Type*} [Group G] (Z₀ U : Subgroup (Subgroup.center G)) :
    (U.subgroupOf Z₀).Normal := by
  refine ⟨fun a ha b => ?_⟩
  have hab : b * a * b⁻¹ = a := by
    have h : b * a = a * b :=
      Subtype.ext (Subtype.ext (Subgroup.mem_center_iff.mp a.1.2 (b : Subgroup.center G)))
    rw [h, mul_inv_cancel_right]
  rw [hab]
  exact ha

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ}

/-- **The central folds of `φ` have vanishing tempered traces.** Let `χ` be a unitary
character of the centre of `GL_n(F)` and let `φ` be a Schwartz–Bruhat function at which the
character of every irreducible admissible tempered representation with central character `χ`
vanishes. Let `U` be a subgroup of finite index of the degree-zero central elements `Z⁰` on
which `χ` is trivial and under whose left translations `φ` is invariant, let `φ` be the sum of
its degree slices over `s`, and let `ϖ` be central of degree `n`. Then the character of every
irreducible admissible tempered representation (whatever its central character) vanishes at
every central fold of `φ`. -/
theorem character_centralFold_eq_zero_of_temperedTraces (hn : 0 < n)
    [MeasurableSpace (GeneralLinear n F)] [BorelSpace (GeneralLinear n F)]
    [T2Space (GeneralLinear n F)] [LocallyCompactSpace (GeneralLinear n F)]
    [TotallyDisconnectedSpace (GeneralLinear n F)]
    (μ : Measure (GeneralLinear n F)) [μ.IsHaarMeasure]
    (χ : Subgroup.center (GeneralLinear n F) →* ℂˣ) (hχ1 : ∀ z, ‖(χ z : ℂ)‖ = 1)
    (φ : SchwartzBruhat (GeneralLinear n F))
    (hφ : ∀ (W : Type uW) [AddCommGroup W] [Module ℂ W]
      (π : Representation ℂ (GeneralLinear n F) W) (hπ : IsAdmissible π),
      π.IsIrreducible → IsTemperedRep π → HasCentralCharacterRep π χ →
        Character.distribution μ π hπ φ = 0)
    (U : Subgroup (Subgroup.center (GeneralLinear n F)))
    [Finite (((determinantOrder F n).comp (Subgroup.center (GeneralLinear n F)).subtype).ker ⧸
      U.subgroupOf ((determinantOrder F n).comp (Subgroup.center (GeneralLinear n F)).subtype).ker)]
    (hUZ : U ≤ ((determinantOrder F n).comp (Subgroup.center (GeneralLinear n F)).subtype).ker)
    (hχU : ∀ u ∈ U, χ u = 1)
    (hφU : ∀ u ∈ U, ∀ x, φ ((u : GeneralLinear n F)⁻¹ * x) = φ x)
    (s : Finset ℤ)
    (hs : φ = ∑ k ∈ s, sliceTest (fun g : GeneralLinear n F => (determinantOrder F n g).toAdd)
      isLocallyConstant_determinantOrder_toAdd k φ)
    (ϖ : Subgroup.center (GeneralLinear n F)) (hϖ : (determinantOrder F n ϖ).toAdd = n) (j : ℤ)
    (W : Type uW) [AddCommGroup W] [Module ℂ W] (π : Representation ℂ (GeneralLinear n F) W)
    (hπ : IsAdmissible π) (hirr : π.IsIrreducible) (htemp : IsTemperedRep π) :
    Character.distribution μ π hπ
      (centralFold (fun g : GeneralLinear n F => (determinantOrder F n g).toAdd)
        isLocallyConstant_determinantOrder_toAdd n
        (quotientRepresentatives
          ((determinantOrder F n).comp (Subgroup.center (GeneralLinear n F)).subtype).ker U)
        ϖ χ s j φ) = 0 := by
  classical
  set d : GeneralLinear n F → ℤ := fun g => (determinantOrder F n g).toAdd with hd_def
  set Z₀ := ((determinantOrder F n).comp (Subgroup.center (GeneralLinear n F)).subtype).ker
    with hZ₀_def
  have := subgroupOf_center_normal Z₀ U
  have hdmul : ∀ (z : Subgroup.center (GeneralLinear n F)) (x : GeneralLinear n F),
      d ((z : GeneralLinear n F) * x) = d z + d x := fun z x => determinantOrder_toAdd_mul _ _
  have hZ₀ : ∀ z ∈ Z₀, d z = 0 := fun z hz => (mem_ker_center_determinantOrder_iff z).mp hz
  by_contra hne
  -- the unitary central character of `π`
  obtain ⟨c⟩ : Nonempty (UnitaryCentralCharacter π) := by
    let _ : MeasurableSpace (GeneralLinear n F ⧸ Subgroup.center (GeneralLinear n F)) := borel _
    have _ : BorelSpace (GeneralLinear n F ⧸ Subgroup.center (GeneralLinear n F)) := ⟨rfl⟩
    obtain ⟨-, c, -⟩ := htemp (Measure.haarMeasure (Classical.arbitrary _))
    exact ⟨c⟩
  have hne' : twistedDistribution μ π hπ 1
      (centralFold d isLocallyConstant_determinantOrder_toAdd n
        (quotientRepresentatives Z₀ U) ϖ χ s j φ) ≠ 0 := by
    rwa [twistedDistribution_one]
  obtain ⟨hωZ, hx⟩ := centralFold_consequences μ d isLocallyConstant_determinantOrder_toAdd hdmul
    ϖ hϖ Z₀ U hZ₀ χ φ s π hπ 1 c.acts hUZ hχU hφU j hne'
  -- an `n`-th root of `χ(ϖ) ω(ϖ)⁻¹`, of absolute value one
  set y : ℂ := (χ ϖ : ℂ) * (c.character ϖ⁻¹ : ℂ) with hy
  have hy1 : ‖y‖ = 1 := by rw [hy, norm_mul, hχ1, c.norm_eq_one, one_mul]
  obtain ⟨x, hxn⟩ := IsAlgClosed.exists_pow_nat_eq y hn
  have hx1 : ‖x‖ = 1 := by
    have h : ‖x‖ ^ n = 1 := by rw [← norm_pow, hxn, hy1]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hn.ne').mp h
  have hx0 : x ≠ 0 := by
    intro h
    rw [h, norm_zero] at hx1
    exact zero_ne_one hx1
  have hζ := Complex.isPrimitiveRoot_exp n hn.ne'
  obtain ⟨m, -, hsum⟩ := exists_rootOfUnity_twist_sum_ne_zero hn hζ x s
    (fun k => twistedDistribution μ π hπ 1 (sliceTest d isLocallyConstant_determinantOrder_toAdd k φ))
    j (hx x hx0 hxn)
  -- the twisting character `g ↦ t ^ (ord det g)`
  set t : ℂ := x * (Complex.exp (2 * Real.pi * Complex.I / n) ^ m)⁻¹ with ht
  have ht1 : ‖t‖ = 1 := by
    rw [ht, norm_mul, norm_inv, norm_pow, hζ.norm'_eq_one hn.ne', one_pow, inv_one, mul_one, hx1]
  have ht0 : t ≠ 0 := by
    intro h
    rw [h, norm_zero] at ht1
    exact zero_ne_one ht1
  have htn : t ^ n = (χ ϖ : ℂ) * (c.character ϖ⁻¹ : ℂ) := by
    rw [ht, mul_pow, inv_pow, ← pow_mul, mul_comm m n, pow_mul, hζ.pow_eq_one, one_pow, inv_one,
      mul_one, hxn]
  let η : GeneralLinear n F →* ℂˣ :=
    (zpowersHom ℂˣ (Units.mk0 t ht0)).comp (determinantOrder F n)
  have hη : ∀ g, (η g : ℂ) = t ^ d g := by
    intro g
    simp only [η, d, MonoidHom.comp_apply, zpowersHom_apply, Units.val_zpow_eq_zpow_val,
      Units.val_mk0]
  have hker := isOpen_ker_of_degree d isLocallyConstant_determinantOrder_toAdd η t hη
  have hη1 : ∀ g, ‖(η g : ℂ)‖ = 1 := by
    intro g
    rw [hη, norm_zpow, ht1, one_zpow]
  -- the twist `π ⊗ η` is irreducible, admissible, tempered, with central character `χ`
  have hτ : IsAdmissible (Langlands.twist η π) := (isAdmissible_twist_iff η π hker).mpr hπ
  have hτirr : (Langlands.twist η π).IsIrreducible := (isIrreducible_twist_iff η π).mpr hirr
  have hτtemp : IsTemperedRep (Langlands.twist η π) := by
    let _ : MeasurableSpace (GeneralLinear n F ⧸ Subgroup.center (GeneralLinear n F)) := borel _
    have _ : BorelSpace (GeneralLinear n F ⧸ Subgroup.center (GeneralLinear n F)) := ⟨rfl⟩
    intro μ' _
    exact isTemperedModCenter_unitaryTwist η hker hη1 μ' (htemp μ')
  have hτχ : HasCentralCharacterRep (Langlands.twist η π) χ :=
    hasCentralCharacterRep_twist_of_degree d hdmul ϖ hϖ Z₀
      (fun z hz => (mem_ker_center_determinantOrder_iff z).mpr hz)
      (fun z => dvd_determinantOrder_toAdd_center z) π c.acts hωZ η t hη htn
  have h0 := hφ W (Langlands.twist η π) hτ hτirr hτtemp hτχ
  have hne2 := twistedDistribution_twist_ne_zero_of_degree μ π hπ 1 d
    isLocallyConstant_determinantOrder_toAdd η t hη φ hs hsum hτ
  rw [twistedDistribution_one] at hne2
  exact hne2 h0

end FoldTraces

/-! ## Density with a fixed central character -/

section FixedCentralCharacter

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ}

/-- **A folding subgroup.** For a character `χ` of the centre of `GL_n(F)` with open kernel and
a Schwartz–Bruhat function `φ`, there is an open subgroup `U` of finite index in the
degree-zero central elements `Z⁰` on which `χ` is trivial and under whose left translations `φ`
is invariant. -/
theorem exists_foldingSubgroup (hn : 0 < n)
    [T2Space (GeneralLinear n F)] [LocallyCompactSpace (GeneralLinear n F)]
    [TotallyDisconnectedSpace (GeneralLinear n F)]
    (χ : Subgroup.center (GeneralLinear n F) →* ℂˣ)
    (hχo : IsOpen (χ.ker : Set (Subgroup.center (GeneralLinear n F))))
    (φ : SchwartzBruhat (GeneralLinear n F)) :
    ∃ U : Subgroup (Subgroup.center (GeneralLinear n F)),
      U ≤ ((determinantOrder F n).comp (Subgroup.center (GeneralLinear n F)).subtype).ker ∧
      IsOpen (U : Set (Subgroup.center (GeneralLinear n F))) ∧
      Finite (((determinantOrder F n).comp (Subgroup.center (GeneralLinear n F)).subtype).ker ⧸
        U.subgroupOf
          ((determinantOrder F n).comp (Subgroup.center (GeneralLinear n F)).subtype).ker) ∧
      (∀ u ∈ U, χ u = 1) ∧ ∀ u ∈ U, ∀ x, φ ((u : GeneralLinear n F)⁻¹ * x) = φ x := by
  obtain ⟨K₀, hK₀⟩ := exists_openSubgroup_leftTranslate_eq φ
  set Z₀ := ((determinantOrder F n).comp (Subgroup.center (GeneralLinear n F)).subtype).ker
    with hZ₀_def
  have hZ₀set : (Z₀ : Set (Subgroup.center (GeneralLinear n F))) =
      {z : Subgroup.center (GeneralLinear n F) | (determinantOrder F n z).toAdd = 0} := by
    ext z
    exact mem_ker_center_determinantOrder_iff z
  let U : Subgroup (Subgroup.center (GeneralLinear n F)) :=
    K₀.toSubgroup.comap (Subgroup.center (GeneralLinear n F)).subtype ⊓ χ.ker ⊓ Z₀
  have hZ₀open : IsOpen (Z₀ : Set (Subgroup.center (GeneralLinear n F))) := by
    rw [hZ₀set]
    exact (isLocallyConstant_determinantOrder_toAdd.isOpen_fiber 0).preimage
      continuous_subtype_val
  have hUopen : IsOpen (U : Set (Subgroup.center (GeneralLinear n F))) := by
    simp only [U, Subgroup.coe_inf, Subgroup.coe_comap]
    exact ((K₀.isOpen.preimage continuous_subtype_val).inter hχo).inter hZ₀open
  have hcpt : CompactSpace Z₀ := by
    have h : IsCompact (Z₀ : Set (Subgroup.center (GeneralLinear n F))) := by
      rw [hZ₀set]
      exact isCompact_center_determinantOrder_eq_zero hn
    exact isCompact_iff_compactSpace.mp h
  exact ⟨U, inf_le_right, hUopen,
    Subgroup.quotient_finite_of_isOpen _ (hUopen.preimage continuous_subtype_val),
    fun u hu => hu.1.2, fun u hu x => hK₀ ⟨u, hu.1.1⟩ x⟩

/-- **Central averages as orbital integrals of a central fold, with the folding data.** For a
character `χ` of the centre with open kernel, a Schwartz–Bruhat function `φ`, a Haar measure
`μZ` on the centre and a regular semisimple `γ`, there are folding data `U`, `s`, `ϖ` (as in
`integrable_and_integral_centralAverage_eq_centralFold`) such that
`z ↦ χ(z) O_γ(φ(z ·))` is `μZ`-integrable with integral `μZ(U) O_γ(ψ)`, `ψ` the central fold
of `φ` with residue `ord det γ`. -/
theorem exists_centralAverage_eq_centralFold (hn : 0 < n)
    [MeasurableSpace (GeneralLinear n F)] [BorelSpace (GeneralLinear n F)]
    [T2Space (GeneralLinear n F)] [LocallyCompactSpace (GeneralLinear n F)]
    [TotallyDisconnectedSpace (GeneralLinear n F)]
    (χ : Subgroup.center (GeneralLinear n F) →* ℂˣ)
    (hχo : IsOpen (χ.ker : Set (Subgroup.center (GeneralLinear n F))))
    (φ : SchwartzBruhat (GeneralLinear n F))
    (μZ : Measure (Subgroup.center (GeneralLinear n F))) [μZ.IsHaarMeasure]
    (γ : GeneralLinear n F) (hγ : IsRegularSemisimple γ)
    (νγ : Measure (LeftQuotient (glCentralizer γ))) [IsFiniteMeasureOnCompacts νγ] :
    ∃ (U : Subgroup (Subgroup.center (GeneralLinear n F)))
      (_ : Finite (((determinantOrder F n).comp (Subgroup.center (GeneralLinear n F)).subtype).ker ⧸
        U.subgroupOf
          ((determinantOrder F n).comp (Subgroup.center (GeneralLinear n F)).subtype).ker))
      (s : Finset ℤ) (ϖ : Subgroup.center (GeneralLinear n F)),
      U ≤ ((determinantOrder F n).comp (Subgroup.center (GeneralLinear n F)).subtype).ker ∧
      (∀ u ∈ U, χ u = 1) ∧ (∀ u ∈ U, ∀ x, φ ((u : GeneralLinear n F)⁻¹ * x) = φ x) ∧
      φ = ∑ k ∈ s, sliceTest (fun g : GeneralLinear n F => (determinantOrder F n g).toAdd)
        isLocallyConstant_determinantOrder_toAdd k φ ∧
      (determinantOrder F n ϖ).toAdd = n ∧
      Integrable (fun z => (χ z : ℂ) * orbitalIntegral γ νγ (fun x => φ (z.val * x))) μZ ∧
      ∫ z, (χ z : ℂ) * orbitalIntegral γ νγ (fun x => φ (z.val * x)) ∂μZ =
        (μZ.real (U : Set (Subgroup.center (GeneralLinear n F))) : ℂ) *
          orbitalIntegral γ νγ
            (centralFold (fun g : GeneralLinear n F => (determinantOrder F n g).toAdd)
              isLocallyConstant_determinantOrder_toAdd n
              (quotientRepresentatives
                ((determinantOrder F n).comp (Subgroup.center (GeneralLinear n F)).subtype).ker U)
              ϖ χ s (determinantOrder F n γ).toAdd φ) := by
  obtain ⟨U, hUZ, hUo, hfin, hχU, hφU⟩ := exists_foldingSubgroup hn χ hχo φ
  obtain ⟨s, hs0, hs⟩ := exists_finset_sliceTest
    (fun g : GeneralLinear n F => (determinantOrder F n g).toAdd)
    isLocallyConstant_determinantOrder_toAdd φ
  obtain ⟨ϖ, hϖ⟩ := exists_center_determinantOrder_toAdd_eq (F := F) (n := n)
  have hUμ : μZ U ≠ ⊤ := by
    refine ((measure_mono hUZ).trans_lt ?_).ne
    have hZ₀set : (((determinantOrder F n).comp
        (Subgroup.center (GeneralLinear n F)).subtype).ker :
          Set (Subgroup.center (GeneralLinear n F))) =
        {z : Subgroup.center (GeneralLinear n F) | (determinantOrder F n z).toAdd = 0} := by
      ext z
      exact mem_ker_center_determinantOrder_iff z
    rw [hZ₀set]
    exact (isCompact_center_determinantOrder_eq_zero hn).measure_lt_top
  obtain ⟨hint, heq⟩ := integrable_and_integral_centralAverage_eq_centralFold hn χ φ U hUZ hUo hχU
    hφU s hs0 ϖ hϖ μZ hUμ γ hγ νγ
  exact ⟨U, hfin, s, ϖ, hUZ, hχU, hφU, hs, hϖ, hint, heq⟩

/-- The `χ`-weighted central average of the orbital integrals of a Schwartz–Bruhat function
at a regular semisimple `γ` is integrable on the centre, for a character `χ` with open
kernel. -/
theorem integrable_centralAverage_orbitalIntegral (hn : 0 < n)
    [MeasurableSpace (GeneralLinear n F)] [BorelSpace (GeneralLinear n F)]
    [T2Space (GeneralLinear n F)] [LocallyCompactSpace (GeneralLinear n F)]
    [TotallyDisconnectedSpace (GeneralLinear n F)]
    (χ : Subgroup.center (GeneralLinear n F) →* ℂˣ)
    (hχo : IsOpen (χ.ker : Set (Subgroup.center (GeneralLinear n F))))
    (φ : SchwartzBruhat (GeneralLinear n F))
    (μZ : Measure (Subgroup.center (GeneralLinear n F))) [μZ.IsHaarMeasure]
    (γ : GeneralLinear n F) (hγ : IsRegularSemisimple γ)
    (νγ : Measure (LeftQuotient (glCentralizer γ))) [IsFiniteMeasureOnCompacts νγ] :
    Integrable (fun z => (χ z : ℂ) * orbitalIntegral γ νγ (fun x => φ (z.val * x))) μZ := by
  obtain ⟨-, -, -, -, -, -, -, -, -, hint, -⟩ :=
    exists_centralAverage_eq_centralFold hn χ hχo φ μZ γ hγ νγ
  exact hint

/-- **Tempered density with a fixed central character** (Henniart–Lemaire 2011, II.5.14,
Proposition 1 (2), at `E = F`, `σ = 1`, applied to the central average `φ^χ`; Kazhdan 1986,
Theorem 0, is the untwisted analogue for a group with compact centre). Let `χ` be a unitary
character with open kernel of the centre of `GL_n(F)`, `0 < n`, and let `φ` be a Schwartz–Bruhat
function at which
the character of every irreducible admissible tempered representation with central character
`χ` (carrier in `Type uW`) vanishes. Then for every Haar measure `μZ` on the centre, every
regular semisimple `γ`, every right Haar measure `μγ` on the centralizer of `γ` and every
compatible quotient measure `νγ`, the `χ`-weighted central average
`∫_Z χ(z) O_γ(φ(z ·)) dμZ(z)` vanishes. -/
theorem centralAverage_orbitalIntegral_eq_zero_of_temperedTraces [CharZero F] (hn : 0 < n)
    [MeasurableSpace (GeneralLinear n F)] [BorelSpace (GeneralLinear n F)]
    [T2Space (GeneralLinear n F)] [LocallyCompactSpace (GeneralLinear n F)]
    [TotallyDisconnectedSpace (GeneralLinear n F)]
    (μ : Measure (GeneralLinear n F)) [μ.IsHaarMeasure]
    (χ : Subgroup.center (GeneralLinear n F) →* ℂˣ)
    (hχo : IsOpen (χ.ker : Set (Subgroup.center (GeneralLinear n F))))
    (hχ1 : ∀ z, ‖(χ z : ℂ)‖ = 1) (φ : SchwartzBruhat (GeneralLinear n F))
    (hφ : ∀ (W : Type uW) [AddCommGroup W] [Module ℂ W]
      (π : Representation ℂ (GeneralLinear n F) W) (hπ : IsAdmissible π),
      π.IsIrreducible → IsTemperedRep π → HasCentralCharacterRep π χ →
        Character.distribution μ π hπ φ = 0)
    (μZ : Measure (Subgroup.center (GeneralLinear n F))) [μZ.IsHaarMeasure]
    (γ : GeneralLinear n F) (hγ : IsRegularSemisimple γ)
    (μγ : Measure (glCentralizer γ)) [μγ.IsHaarMeasure] [μγ.IsMulRightInvariant]
    (νγ : Measure (LeftQuotient (glCentralizer γ)))
    (hν : IsCompatible (glCentralizer γ) μ μγ νγ) :
    ∫ z, (χ z : ℂ) * orbitalIntegral γ νγ (fun x => φ (z.val * x)) ∂μZ = 0 := by
  have : νγ.Regular := hν.regular
  obtain ⟨U, hfin, s, ϖ, hUZ, hχU, hφU, hs, hϖ, -, heq⟩ :=
    exists_centralAverage_eq_centralFold hn χ hχo φ μZ γ hγ νγ
  rw [heq, orbitalIntegral_eq_zero_of_temperedTraces.{u, uW} hn μ _
    (fun W _ _ π hπ hirr htemp => character_centralFold_eq_zero_of_temperedTraces hn μ χ hχ1 φ hφ
      U hUZ hχU hφU s hs ϖ hϖ _ W π hπ hirr htemp) γ hγ μγ νγ hν, mul_zero]

/-- **Equal tempered traces give equal central averages.** If the characters of the irreducible
admissible tempered representations with central character `χ` take the same values at two
Schwartz–Bruhat functions `φ₁` and `φ₂`, then the `χ`-weighted central averages of their
orbital integrals agree at every regular semisimple `γ`. -/
theorem centralAverage_orbitalIntegral_eq_of_temperedTraces [CharZero F] (hn : 0 < n)
    [MeasurableSpace (GeneralLinear n F)] [BorelSpace (GeneralLinear n F)]
    [T2Space (GeneralLinear n F)] [LocallyCompactSpace (GeneralLinear n F)]
    [TotallyDisconnectedSpace (GeneralLinear n F)]
    (μ : Measure (GeneralLinear n F)) [μ.IsHaarMeasure]
    (χ : Subgroup.center (GeneralLinear n F) →* ℂˣ)
    (hχo : IsOpen (χ.ker : Set (Subgroup.center (GeneralLinear n F))))
    (hχ1 : ∀ z, ‖(χ z : ℂ)‖ = 1) (φ₁ φ₂ : SchwartzBruhat (GeneralLinear n F))
    (hφ : ∀ (W : Type uW) [AddCommGroup W] [Module ℂ W]
      (π : Representation ℂ (GeneralLinear n F) W) (hπ : IsAdmissible π),
      π.IsIrreducible → IsTemperedRep π → HasCentralCharacterRep π χ →
        Character.distribution μ π hπ φ₁ = Character.distribution μ π hπ φ₂)
    (μZ : Measure (Subgroup.center (GeneralLinear n F))) [μZ.IsHaarMeasure]
    (γ : GeneralLinear n F) (hγ : IsRegularSemisimple γ)
    (μγ : Measure (glCentralizer γ)) [μγ.IsHaarMeasure] [μγ.IsMulRightInvariant]
    (νγ : Measure (LeftQuotient (glCentralizer γ)))
    (hν : IsCompatible (glCentralizer γ) μ μγ νγ) :
    ∫ z, (χ z : ℂ) * orbitalIntegral γ νγ (fun x => φ₁ (z.val * x)) ∂μZ =
      ∫ z, (χ z : ℂ) * orbitalIntegral γ νγ (fun x => φ₂ (z.val * x)) ∂μZ := by
  have : νγ.Regular := hν.regular
  have h0 := centralAverage_orbitalIntegral_eq_zero_of_temperedTraces.{u, uW} hn μ χ hχo hχ1
    (φ₁ - φ₂)
    (fun W _ _ π hπ hirr htemp hχ => by rw [map_sub, hφ W π hπ hirr htemp hχ, sub_self])
    μZ γ hγ μγ νγ hν
  have hsub : (fun z : Subgroup.center (GeneralLinear n F) =>
      (χ z : ℂ) * orbitalIntegral γ νγ (fun x => (φ₁ - φ₂) (z.val * x))) =
      fun z => (χ z : ℂ) * orbitalIntegral γ νγ (fun x => φ₁ (z.val * x)) -
        (χ z : ℂ) * orbitalIntegral γ νγ (fun x => φ₂ (z.val * x)) := by
    funext z
    rw [orbitalIntegral_translate_sub γ hγ νγ φ₁ φ₂ z.val, mul_sub]
  rw [hsub, integral_sub (integrable_centralAverage_orbitalIntegral hn χ hχo φ₁ μZ γ hγ νγ)
    (integrable_centralAverage_orbitalIntegral hn χ hχo φ₂ μZ γ hγ νγ), sub_eq_zero] at h0
  exact h0

end FixedCentralCharacter

end Langlands.BaseChange
