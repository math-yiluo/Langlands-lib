import Langlands.Representation.RealReductive.CoefficientAsymptoticsStatement
import Langlands.Representation.RealReductive.MinimalIwasawaCurve
import Langlands.Representation.RealReductive.MinimalParabolicSimpleRoots
import Langlands.Representation.RealReductive.NilradicalDeterminant

/-! # Root directions in the infinitesimal Cartan decomposition -/

noncomputable section

open Langlands.Shimura
open scoped BigOperators

set_option autoImplicit false

attribute [local instance 100] LieRing.ofAssociativeRing

namespace Langlands.RealReductive.ParabolicPair

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} (P : ParabolicPair R)

/-- The point with simple-root coordinates `exp (-α H)`. -/
def simpleRootExponential (H : P.splitPart) : P.simpleRestrictedRoots → ℂ :=
  fun i => (Real.exp (-(i : Module.Dual ℝ P.splitPart) H) : ℂ)

/-- One set of nonnegative simple-root multiplicities expressing the given positive root. -/
def simpleRootMultiplicity (α : P.positiveRoots) : P.simpleRestrictedRoots → ℕ :=
  (P.exists_sum_simpleRestrictedRoots α.property).choose

theorem sum_simpleRootMultiplicity (α : P.positiveRoots) :
    (α : Module.Dual ℝ P.splitPart) =
      ∑ i, P.simpleRootMultiplicity α i • (i : Module.Dual ℝ P.splitPart) :=
  (P.exists_sum_simpleRestrictedRoots α.property).choose_spec

/-- A positive-root exponential written as a monomial in the simple-root exponentials. -/
def radialRootMonomial (α : P.positiveRoots) (z : P.simpleRestrictedRoots → ℂ) : ℂ :=
  ∏ i, z i ^ P.simpleRootMultiplicity α i

@[simp]
theorem radialRootMonomial_simpleRootExponential (α : P.positiveRoots) (H : P.splitPart) :
    P.radialRootMonomial α (P.simpleRootExponential H) =
      (Real.exp (-(α : Module.Dual ℝ P.splitPart) H) : ℂ) := by
  have h := DFunLike.congr_fun (P.sum_simpleRootMultiplicity α) H
  simp only [LinearMap.sum_apply, ← Nat.cast_smul_eq_nsmul ℝ, LinearMap.smul_apply,
    smul_eq_mul] at h
  simp only [radialRootMonomial, simpleRootExponential, ← Complex.ofReal_pow, ← Complex.ofReal_prod,
    ← Real.exp_nat_mul, ← Real.exp_sum, mul_neg, Finset.sum_neg_distrib, ← h]

theorem norm_simpleRootExponential_lt_one {H : P.splitPart} (hH : H ∈ P.openPositiveChamber) :
    ‖P.simpleRootExponential H‖ < 1 := by
  apply (pi_norm_lt_iff zero_lt_one).mpr
  intro i
  rw [simpleRootExponential, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
    Real.exp_lt_one_iff]
  exact neg_lt_zero.mpr (hH i i.property.1)

theorem norm_radialRootMonomial_le (α : P.positiveRoots) {r : ℝ} (hr : r ≤ 1)
    {z : P.simpleRestrictedRoots → ℂ} (hz : ‖z‖ ≤ r) :
    ‖P.radialRootMonomial α z‖ ≤ r := by
  classical
  have hsome : ∃ i, P.simpleRootMultiplicity α i ≠ 0 := by
    by_contra! h
    exact α.property.1.1 (by simpa only [h, zero_nsmul, Finset.sum_const_zero] using
      P.sum_simpleRootMultiplicity α)
  obtain ⟨i, hi⟩ := hsome
  have hzle (j : P.simpleRestrictedRoots) : ‖z j‖ ≤ r := (norm_le_pi_norm z j).trans hz
  have hpow (j : P.simpleRestrictedRoots) (n : ℕ) : ‖z j‖ ^ n ≤ 1 :=
    pow_le_one₀ (norm_nonneg _) ((hzle j).trans hr)
  have hi' : ‖z i‖ ^ P.simpleRootMultiplicity α i ≤ r := by
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hi
    rw [hm, pow_succ]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hpow i m)).trans (hzle i)
  rw [radialRootMonomial, Complex.norm_prod]
  simp only [norm_pow]
  calc
    ∏ j, ‖z j‖ ^ P.simpleRootMultiplicity α j ≤ ∏ j, if j = i then r else 1 := by
      apply Finset.prod_le_prod₀ (fun _ _ => by positivity)
      intro j _
      by_cases hj : j = i
      · subst j
        simpa using hi'
      · simpa only [ite_eq_right hj] using hpow j (P.simpleRootMultiplicity α j)
    _ = r := by simp

theorem differentiable_radialRootMonomial (α : P.positiveRoots) :
    Differentiable ℂ (P.radialRootMonomial α) := by
  unfold radialRootMonomial
  classical
  have h (s : Finset P.simpleRestrictedRoots) :
      Differentiable ℂ (fun z : P.simpleRestrictedRoots → ℂ =>
        ∏ i ∈ s, z i ^ P.simpleRootMultiplicity α i) := by
    induction s using Finset.induction_on with
    | empty => simpa only [Finset.prod_empty] using differentiable_const (c := (1 : ℂ))
    | insert i s hi hs =>
      simp only [Finset.prod_insert hi]
      exact ((differentiable_apply i).fun_pow (P.simpleRootMultiplicity α i)).fun_mul hs
  exact h Finset.univ

/-- The inverse denominator `1 / (1 - qα²)` in the radial reduction, in exponential
coordinates. -/
def radialRootInverse (α : P.positiveRoots) (z : P.simpleRestrictedRoots → ℂ) : ℂ :=
  (1 - P.radialRootMonomial α z ^ 2)⁻¹

/-- The domain of the simple-root exponentials on which every radial denominator
is nonzero. -/
def radialRootRegularDomain : Set (P.simpleRestrictedRoots → ℂ) :=
  {z | ∀ α : P.positiveRoots, 1 - P.radialRootMonomial α z ^ 2 ≠ 0}

theorem isOpen_radialRootRegularDomain : IsOpen P.radialRootRegularDomain := by
  let : Fintype P.positiveRoots := P.positiveRoots_finite.fintype
  rw [show P.radialRootRegularDomain =
    ⋂ α : P.positiveRoots, {z | 1 - P.radialRootMonomial α z ^ 2 ≠ 0} by
      ext z
      simp [radialRootRegularDomain]]
  exact isOpen_iInter_of_finite fun α =>
    isOpen_ne_fun
      (continuous_const.sub ((P.differentiable_radialRootMonomial α).continuous.pow 2))
      continuous_const

theorem radialRootDenominator_ne_zero (α : P.positiveRoots) {z : P.simpleRestrictedRoots → ℂ}
    (hz : ‖z‖ < 1) : 1 - P.radialRootMonomial α z ^ 2 ≠ 0 := by
  have hq := (P.norm_radialRootMonomial_le α hz.le le_rfl).trans_lt hz
  intro hzero
  have he := congrArg norm (sub_eq_zero.mp hzero)
  rw [norm_one, norm_pow] at he
  have hlt := pow_lt_one₀ (norm_nonneg _) hq (by decide : (2 : ℕ) ≠ 0)
  exact hlt.ne he.symm

theorem unitPolydisc_subset_radialRootRegularDomain :
    {z : P.simpleRestrictedRoots → ℂ | ‖z‖ < 1} ⊆ P.radialRootRegularDomain :=
  fun _ hz α => P.radialRootDenominator_ne_zero α hz

theorem differentiableOn_radialRootInverse_regularDomain (α : P.positiveRoots) :
    DifferentiableOn ℂ (P.radialRootInverse α) P.radialRootRegularDomain := by
  have hconst : DifferentiableOn ℂ (fun _ : P.simpleRestrictedRoots → ℂ => (1 : ℂ))
      P.radialRootRegularDomain := differentiableOn_const _
  exact (hconst.sub ((P.differentiable_radialRootMonomial α).differentiableOn.pow 2)).inv
    fun _ hz => hz α

theorem differentiableOn_radialRootInverse (α : P.positiveRoots) :
    DifferentiableOn ℂ (P.radialRootInverse α) {z | ‖z‖ < 1} :=
  (P.differentiableOn_radialRootInverse_regularDomain α).mono
    P.unitPolydisc_subset_radialRootRegularDomain

theorem norm_radialRootInverse_le (α : P.positiveRoots) {r : ℝ} (hr : r < 1)
    {z : P.simpleRestrictedRoots → ℂ} (hz : ‖z‖ ≤ r) :
    ‖P.radialRootInverse α z‖ ≤ (1 - r ^ 2)⁻¹ := by
  have hr0 := (norm_nonneg z).trans hz
  have hq := P.norm_radialRootMonomial_le α hr.le hz
  have hs : ‖P.radialRootMonomial α z ^ 2‖ ≤ r ^ 2 := by
    rw [norm_pow]
    gcongr
  have htri := norm_add_le (1 - P.radialRootMonomial α z ^ 2) (P.radialRootMonomial α z ^ 2)
  rw [sub_add_cancel, norm_one] at htri
  rw [radialRootInverse, norm_inv]
  apply inv_anti₀ (sub_pos.mpr (pow_lt_one₀ hr0 hr (by decide)))
  linarith

/-- The skew vector associated to a real root vector `X` is `X - X†`. -/
def compactRootDirection {α : Module.Dual ℝ P.splitPart} (X : P.rootSpace α) :
    R.realKAlgebra := by
  let Y : R.lieAlgebra := ⟨X, (P.mem_rootSpace.mp X.property).1⟩
  refine ⟨Y - R.daggerLie Y, R.mem_realKAlgebra.mpr ?_⟩
  change R.dagger ((X : 𝔸) - R.dagger X) = -((X : 𝔸) - R.dagger X)
  rw [R.dagger.linear.map_sub, R.dagger.apply_apply, neg_sub]

@[simp]
theorem coe_compactRootDirection {α : Module.Dual ℝ P.splitPart} (X : P.rootSpace α) :
    ((P.compactRootDirection X : R.lieAlgebra) : 𝔸) = (X : 𝔸) - R.dagger X :=
  rfl

/-- With `q = exp (-α H)` and `U = X - X†`, the root vector is
`(1 - q²)⁻¹ • (U - q • Ad(exp (-H)) U)`. -/
theorem rootVector_eq_compact_directions {H : P.splitPart} (hH : H ∈ P.openPositiveChamber)
    (α : P.positiveRoots) (X : P.rootSpace α.val) :
    let q := Real.exp (-α.val H)
    let U := (P.compactRootDirection X : R.lieAlgebra)
    (X : 𝔸) = (1 - q ^ 2)⁻¹ • ((U : 𝔸) - q • R.ad (P.splitPartExp (-H) : G) U) := by
  let q := Real.exp (-α.val H)
  let a := (P.splitPartExp (-H) : G)
  let U := (P.compactRootDirection X : R.lieAlgebra)
  change (X : 𝔸) = (1 - q ^ 2)⁻¹ • ((U : 𝔸) - q • R.ad a U)
  have hq : q < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (hH α α.property))
  have hqden : 1 - q ^ 2 ≠ 0 :=
    (sub_pos.mpr (pow_lt_one₀ (Real.exp_pos _).le hq (by decide))).ne'
  have hU : (U : 𝔸) = (X : 𝔸) - R.dagger X := coe_compactRootDirection P X
  have hAd : R.ad a U = q • (X : 𝔸) - Real.exp (α.val H) • R.dagger X := by
    rw [hU, map_sub]
    have hX := P.ad_splitPartExp_of_mem_rootSpace (-H) X.property
    have hXd := P.ad_splitPartExp_of_mem_rootSpace (-H) (P.dagger_mem_rootSpace X.property)
    simp only [a, hX, hXd, map_neg, LinearMap.neg_apply, neg_neg, q]
  have hmul : q * Real.exp (α.val H) = 1 := by
    rw [show q = Real.exp (-α.val H) from rfl, ← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have he : (U : 𝔸) - q • R.ad a U = (1 - q ^ 2) • (X : 𝔸) := by
    rw [hAd, hU, smul_sub, smul_smul, smul_smul, hmul, one_smul,
      sub_smul, one_smul, pow_two]
    abel
  rw [he, inv_smul_smul₀ hqden]

/-- At an open-chamber point of a minimal pair the conjugated compact, split, and
compact directions span the Lie algebra. -/
theorem exists_eq_ad_compact_add_split_add_compact (hP : P.IsMinimal)
    {H : P.splitPart} (hH : H ∈ P.openPositiveChamber) (W : R.lieAlgebra) :
    ∃ U ∈ R.compactLieAlgebra, ∃ T ∈ P.splitPart, ∃ V ∈ R.compactLieAlgebra,
      (W : 𝔸) = R.ad (P.splitPartExp (-H) : G) U + T + V := by
  let a := (P.splitPartExp (-H) : G)
  let K := R.compactLieAlgebra
  let L := K.map (R.ad a)
  have hnil : P.nilradical ≤ L ⊔ K := by
    refine iSup₂_le fun α ha X hX => ?_
    let U := (P.compactRootDirection (⟨X, hX⟩ : P.rootSpace α) : R.lieAlgebra)
    have hU : (U : 𝔸) ∈ K := by
      rw [show K = R.compactLieAlgebra from rfl, R.compactLieAlgebra_eq_map_realKAlgebra]
      exact ⟨U, (P.compactRootDirection (⟨X, hX⟩ : P.rootSpace α)).property, rfl⟩
    have hL : R.ad a U ∈ L := ⟨U, hU, rfl⟩
    have he := P.rootVector_eq_compact_directions hH ⟨α, ha⟩ ⟨X, hX⟩
    change X = (1 - (Real.exp (-α H)) ^ 2)⁻¹ • ((U : 𝔸) -
      Real.exp (-α H) • R.ad a U) at he
    rw [he]
    exact (L ⊔ K).smul_mem _ ((L ⊔ K).sub_mem (Submodule.mem_sup_right hU)
      ((L ⊔ K).smul_mem _ (Submodule.mem_sup_left hL)))
  obtain ⟨Z, hZ, T, hT, N, hN, hW⟩ := P.exists_eq_add_add hP W
  obtain ⟨Y, ⟨U, hU, rfl⟩, V, hV, he⟩ := Submodule.mem_sup.mp (hnil hN)
  refine ⟨U, hU, T, hT, Z + V, K.add_mem hZ hV, ?_⟩
  rw [hW, ← he]
  abel

end Langlands.RealReductive.ParabolicPair
