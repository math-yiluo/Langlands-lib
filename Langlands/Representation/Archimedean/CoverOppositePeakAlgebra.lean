import Langlands.Representation.Archimedean.CoverOppositeCell
import Langlands.Representation.RealReductive.SplitComponentWeightCharacters

/-!
# A complementary subalgebra for the opposite contraction

The sign decomposition of the regular commutator separates the opposite
contracting directions from the directions with a limit under inverse conjugation.
-/

set_option autoImplicit false

noncomputable section

namespace Langlands.RealReductive

open Filter Langlands.LinearLieGroup Langlands.Shimura NormedSpace
open scoped Topology

section NormedAlgebra

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]

/-- The elements of the ambient algebra whose inverse conjugation iterates converge. -/
def convergentConjugationSubalgebra (q : 𝔸ˣ) : Subalgebra ℝ 𝔸 where
  carrier := {x | ∃ z, Tendsto (fun m : ℕ => unitConjugation (q ^ m)⁻¹ x) atTop (𝓝 z)}
  mul_mem' {x y} hx hy := by
    change (∃ z, Tendsto _ _ (𝓝 z)) at hx hy ⊢
    obtain ⟨z, hz⟩ := hx
    obtain ⟨w, hw⟩ := hy
    exact ⟨z * w, by simpa only [unitConjugation_mul] using hz.mul hw⟩
  add_mem' {x y} hx hy := by
    change (∃ z, Tendsto _ _ (𝓝 z)) at hx hy ⊢
    obtain ⟨z, hz⟩ := hx
    obtain ⟨w, hw⟩ := hy
    exact ⟨z + w, by simpa only [map_add] using hz.add hw⟩
  algebraMap_mem' r := by
    refine ⟨algebraMap ℝ 𝔸 r, ?_⟩
    simpa only [unitConjugation_eq_self (Algebra.commute_algebraMap_right _ _)] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => algebraMap ℝ 𝔸 r) atTop
        (𝓝 (algebraMap ℝ 𝔸 r)))

theorem mem_convergentConjugationSubalgebra {q : 𝔸ˣ} {x : 𝔸} :
    x ∈ convergentConjugationSubalgebra q ↔
      ∃ z, Tendsto (fun m : ℕ => unitConjugation (q ^ m)⁻¹ x) atTop (𝓝 z) :=
  Iff.rfl

theorem mem_convergentConjugationSubalgebra_of_commute {q : 𝔸ˣ} {x : 𝔸}
    (hx : Commute (q : 𝔸) x) : x ∈ convergentConjugationSubalgebra q := by
  have he (m : ℕ) : unitConjugation (q ^ m)⁻¹ x = x := by
    have hc : Commute ((q ^ m : 𝔸ˣ) : 𝔸) x := by simpa using hx.pow_left m
    exact unitConjugation_eq_self hc.units_inv_left
  exact ⟨x, by simpa only [he] using (tendsto_const_nhds :
    Tendsto (fun _ : ℕ => x) atTop (𝓝 x))⟩

theorem contractionSpace_le_convergentConjugationSubalgebra (q : 𝔸ˣ) :
    contractionSpace q ≤ (convergentConjugationSubalgebra q).toSubmodule :=
  fun _ hx => ⟨0, mem_contractionSpace.mp hx⟩

/-- The product of two vectors contracted by the same conjugations is contracted. -/
theorem contractionSpace_mul_mem {q : 𝔸ˣ} {x y : 𝔸}
    (hx : x ∈ contractionSpace q) (hy : y ∈ contractionSpace q) :
    x * y ∈ contractionSpace q := by
  simpa only [mem_contractionSpace, unitConjugation_mul, mul_zero] using
    (mem_contractionSpace.mp hx).mul (mem_contractionSpace.mp hy)

/-- Adding a contracting vector to the identity gives an invertible element. -/
theorem isUnit_one_add_of_mem_contractionSpace [CompleteSpace 𝔸] {q : 𝔸ˣ} {x : 𝔸}
    (hx : x ∈ contractionSpace q) : IsUnit (1 + x) := by
  have hlim : Tendsto (fun m : ℕ => 1 + unitConjugation (q ^ m)⁻¹ x) atTop (𝓝 1) := by
    simpa only [add_zero] using (mem_contractionSpace.mp hx).const_add (1 : 𝔸)
  obtain ⟨m, hm⟩ := (hlim.eventually (Units.nhds (1 : 𝔸ˣ))).exists
  have hu : IsUnit (unitConjugation (q ^ m) (1 + unitConjugation (q ^ m)⁻¹ x)) :=
    ((q ^ m).isUnit.mul hm).mul ((q ^ m)⁻¹ : 𝔸ˣ).isUnit
  simpa only [map_add, unitConjugation_one, unitConjugation_apply_inv] using hu

/-- The positive and inverse conjugation iterates have constant trace pairing
when the conjugating unit is self-adjoint. -/
theorem involutionTraceForm_opposite_conjugations (σ : AlgebraInvolution ℝ 𝔸)
    {q : 𝔸ˣ} (hq : σ (q : 𝔸) = q) (x y : 𝔸) :
    involutionTraceForm σ (unitConjugation q x) (unitConjugation q⁻¹ y) =
      involutionTraceForm σ x y := by
  have hqin : σ ((q⁻¹ : 𝔸ˣ) : 𝔸) = q⁻¹ := by
    rw [← AlgebraInvolution.units_val, σ.units_inv, show σ.units q = q from Units.ext hq]
  have h (z : 𝔸) : involutionTraceForm σ (unitConjugation q x) z =
      involutionTraceForm σ x (unitConjugation q z) := by
    rw [unitConjugation_apply, involutionTraceForm_mul_right, hqin,
      involutionTraceForm_mul_left, hq, unitConjugation_apply, mul_assoc]
  rw [h, unitConjugation_apply_inv]

variable [FiniteDimensional ℝ 𝔸]

/-- The inverse of an ambient unit in the convergent subalgebra also belongs
to that subalgebra. -/
theorem unit_inv_mem_convergentConjugationSubalgebra {q u : 𝔸ˣ}
    (hu : (u : 𝔸) ∈ convergentConjugationSubalgebra q) :
    (↑u⁻¹ : 𝔸) ∈ convergentConjugationSubalgebra q := by
  let B := convergentConjugationSubalgebra q
  let L : B →ₗ[ℝ] B := LinearMap.mulLeft ℝ (⟨u, hu⟩ : B)
  have hi : Function.Injective L := by
    intro x y he
    exact Subtype.ext (u.isUnit.mul_left_cancel (congrArg Subtype.val he))
  obtain ⟨y, hy⟩ := LinearMap.surjective_of_injective hi (1 : B)
  have h := congrArg (fun z : B => (↑u⁻¹ : 𝔸) * (z : 𝔸)) hy
  change (↑u⁻¹ : 𝔸) * ((u : 𝔸) * (y : 𝔸)) = (↑u⁻¹ : 𝔸) * 1 at h
  rw [← mul_assoc, Units.inv_mul, one_mul, mul_one] at h
  exact h ▸ y.property

/-- The opposite contracting directions are orthogonal to the convergent
subalgebra for a self-adjoint unit. -/
theorem involutionTraceForm_eq_zero_of_opposite_contraction_of_convergent
    (σ : AlgebraInvolution ℝ 𝔸) {q : 𝔸ˣ} (hq : σ (q : 𝔸) = q) {x y : 𝔸}
    (hx : x ∈ contractionSpace q⁻¹) (hy : y ∈ convergentConjugationSubalgebra q) :
    involutionTraceForm σ x y = 0 := by
  obtain ⟨w, hw⟩ := mem_convergentConjugationSubalgebra.mp hy
  have hpos : Tendsto (fun m : ℕ => unitConjugation (q ^ m) x) atTop (𝓝 0) := by
    simpa only [inv_pow, inv_inv] using mem_contractionSpace.mp hx
  have hσ := σ.linear.continuous_of_finiteDimensional
  have ht := (regularTrace 𝔸).continuous_of_finiteDimensional
  have hB : Continuous (fun p : 𝔸 × 𝔸 => involutionTraceForm σ p.1 p.2) :=
    (ht.comp ((hσ.comp continuous_fst).mul continuous_snd)).add
      (ht.comp ((hσ.comp continuous_snd).mul continuous_fst))
  have he (m : ℕ) : involutionTraceForm σ (unitConjugation (q ^ m) x)
      (unitConjugation (q ^ m)⁻¹ y) = involutionTraceForm σ x y :=
    involutionTraceForm_opposite_conjugations σ
      (by rw [Units.val_pow_eq_pow_val, involution_apply_pow, hq]) x y
  have hlim := (hB.tendsto (0, w)).comp (hpos.prodMk_nhds hw)
  have hz : Tendsto (fun _ : ℕ => involutionTraceForm σ x y) atTop (𝓝 0) := by
    simpa only [Function.comp_def, he, map_zero, LinearMap.zero_apply] using hlim
  exact tendsto_nhds_unique tendsto_const_nhds hz

/-- If both conjugation sequences converge, a self-adjoint conjugating unit
already fixes the vector. -/
theorem unitConjugation_eq_self_of_convergent_both (σ : AlgebraInvolution ℝ 𝔸)
    (hσ : σ.IsPositive)
    {q : 𝔸ˣ} (hq : σ (q : 𝔸) = q) {x : 𝔸}
    (hx : x ∈ convergentConjugationSubalgebra q)
    (hx' : x ∈ convergentConjugationSubalgebra q⁻¹) :
    unitConjugation q x = x := by
  obtain ⟨z, hz⟩ := mem_convergentConjugationSubalgebra.mp hx
  have hshift : Tendsto (fun m : ℕ => unitConjugation (q ^ (m + 1))⁻¹ x) atTop (𝓝 z) :=
    (tendsto_add_atTop_iff_nat 1).2 hz
  have hzc : unitConjugation q⁻¹ z = z := by
    apply tendsto_nhds_unique _ hshift
    simpa only [Function.comp_def, unitConjugation_comp, pow_succ, mul_inv_rev] using
      ((unitConjugation q⁻¹).continuous_of_finiteDimensional.tendsto z).comp hz
  have hfix : unitConjugation q z = z := by
    calc
      unitConjugation q z = unitConjugation q (unitConjugation q⁻¹ z) := congrArg _ hzc.symm
      _ = z := unitConjugation_apply_inv q z
  have hcomm : Commute (q : 𝔸) z := by
    calc
      (q : 𝔸) * z = unitConjugation q z * (q : 𝔸) := by
        rw [unitConjugation_apply, mul_assoc ((q : 𝔸) * z), Units.inv_mul, mul_one]
      _ = z * (q : 𝔸) := by rw [hfix]
  have hz' : z ∈ convergentConjugationSubalgebra q⁻¹ :=
    mem_convergentConjugationSubalgebra_of_commute hcomm.units_inv_left
  have hdiff : x - z ∈ contractionSpace q := by
    rw [mem_contractionSpace]
    have he (m : ℕ) : unitConjugation (q ^ m)⁻¹ z = z := by
      apply unitConjugation_eq_self
      have hpow : Commute ((q ^ m : 𝔸ˣ) : 𝔸) z := by simpa using hcomm.pow_left m
      exact hpow.units_inv_left
    simpa only [map_sub, he, sub_self] using hz.sub (tendsto_const_nhds (x := z))
  have hinv : σ ((q⁻¹ : 𝔸ˣ) : 𝔸) = (q⁻¹ : 𝔸ˣ) := by
    rw [← AlgebraInvolution.units_val, σ.units_inv, show σ.units q = q from Units.ext hq]
  have hB : involutionTraceForm σ (x - z) (x - z) = 0 :=
    involutionTraceForm_eq_zero_of_opposite_contraction_of_convergent σ
      (q := q⁻¹) hinv (by simpa only [inv_inv] using hdiff) (sub_mem hx' hz')
  have hEq : x = z := by
    by_contra hn
    exact (involutionTraceForm_self_pos hσ (sub_ne_zero.mpr hn)).ne' hB
  rwa [hEq]

omit [FiniteDimensional ℝ 𝔸] in
private theorem tendsto_exp_nat_mul_smul_zero {r : ℝ} (hr : r < 0) (x : 𝔸) :
    Tendsto (fun m : ℕ => Real.exp ((m : ℝ) * r) • x) atTop (𝓝 0) := by
  have ht := (tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop_of_neg hr
  simpa only [Function.comp_def, mul_comm r, zero_smul] using
    (Real.tendsto_exp_atBot.comp ht).smul_const x

end NormedAlgebra

namespace ParabolicPair

variable {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} (P : ParabolicPair R)

private theorem iSup_eigenspace_regularCommutator_eq_top :
    (⨆ μ : ℝ, Module.End.eigenspace (LinearMap.mulLeft ℝ P.regular -
      LinearMap.mulRight ℝ P.regular) μ)
      = ⊤ := by
  let c := traceInnerProductCore R.dagger R.dagger_isPositive
  let := c.toNormedAddCommGroup
  let := InnerProductSpace.ofCore (inferInstance : PreInnerProductSpace.Core ℝ 𝔸)
  have hs : LinearMap.IsSymmetric (𝕜 := ℝ) (E := 𝔸) (LinearMap.mulLeft ℝ P.regular -
      LinearMap.mulRight ℝ P.regular) := by
    intro x y
    change involutionTraceForm R.dagger (P.regular * x - x * P.regular) y =
      involutionTraceForm R.dagger x (P.regular * y - y * P.regular)
    rw [map_sub, LinearMap.sub_apply, map_sub,
      involutionTraceForm_mul_left R.dagger P.regular x y,
      involutionTraceForm_mul_right R.dagger P.regular x y, P.dagger_regular]
  exact Submodule.orthogonal_eq_bot_iff.mp hs.orthogonalComplement_iSup_eigenspaces_eq_bot

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

private theorem regularUnit_pow (m : ℕ) :
    P.regularUnit ^ m = expUnit 𝔸 ((m : ℝ) • P.regular) := by
  let : NormedAlgebra ℚ 𝔸 := .restrictScalars ℚ ℝ 𝔸
  apply Units.ext
  rw [Units.val_pow_eq_pow_val, P.coe_regularUnit, coe_expUnit, Nat.cast_smul_eq_nsmul ℝ,
    exp_nsmul]

private theorem regularUnit_inv_pow (m : ℕ) :
    (P.regularUnit ^ m)⁻¹ = expUnit 𝔸 (-(m : ℝ) • P.regular) := by
  apply Units.ext
  rw [P.regularUnit_pow, coe_expUnit_inv, coe_expUnit, neg_smul]

/-- The opposite contracting space and the convergent conjugation subalgebra
are complementary. Their orthogonality is for the involution trace form. -/
theorem isCompl_oppositeContraction_convergentConjugation :
    IsCompl (contractionSpace P.regularUnit⁻¹)
      (convergentConjugationSubalgebra P.regularUnit).toSubmodule := by
  refine ⟨Submodule.disjoint_def.mpr ?_, ?_⟩
  · intro x hx hy
    by_contra hn
    exact (involutionTraceForm_self_pos R.dagger_isPositive hn).ne'
      (involutionTraceForm_eq_zero_of_opposite_contraction_of_convergent R.dagger
        P.dagger_coe_regularUnit hx hy)
  · rw [codisjoint_iff]
    apply top_unique
    rw [← P.iSup_eigenspace_regularCommutator_eq_top]
    refine iSup_le fun μ x hx => ?_
    have hcomm : P.regular * x - x * P.regular = μ • x :=
      Module.End.mem_eigenspace_iff.mp hx
    rcases lt_trichotomy μ 0 with hμ | rfl | hμ
    · apply Submodule.mem_sup_left
      rw [mem_contractionSpace]
      simpa only [inv_pow, inv_inv, P.regularUnit_pow,
        unitConjugation_expUnit_of_commutator hcomm] using tendsto_exp_nat_mul_smul_zero hμ x
    · apply Submodule.mem_sup_right
      refine ⟨x, ?_⟩
      simpa only [P.regularUnit_inv_pow, unitConjugation_expUnit_of_commutator hcomm,
        mul_zero, Real.exp_zero, one_smul] using
        (tendsto_const_nhds : Tendsto (fun _ : ℕ => x) atTop (𝓝 x))
    · apply Submodule.mem_sup_right
      refine ⟨0, ?_⟩
      simpa only [P.regularUnit_inv_pow, unitConjugation_expUnit_of_commutator hcomm,
        neg_mul, mul_neg] using tendsto_exp_nat_mul_smul_zero (neg_neg_of_pos hμ) x

end ParabolicPair

end Langlands.RealReductive
