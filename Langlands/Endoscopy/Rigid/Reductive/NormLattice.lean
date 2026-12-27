import Langlands.Endoscopy.Rigid.PairingKernelProof
import Langlands.Algebra.CoinvariantsNormTorsion

/-! # Norm kernels for the rigid lattice quotient -/

noncomputable section

namespace Langlands.Endoscopy.Rigid.ReductiveLattice

open GroupScheme.AlgebraicFundamentalGroup PairingKernel Representation

universe u

variable {F K : Type u} [Field F] [Field K] [Algebra F K] [IsSepClosure F K]
  {M : Type*} [AddCommGroup M] (ρ : Representation ℤ (K ≃ₐ[F] K) M)

/-- Norm kernels at splitting levels are increasing under refinement. -/
theorem levelNorm_zero_refine {i j : Level F K} (hle : i ≤ j)
    (hi : ∀ σ ∈ (i.subgroup : Subgroup (K ≃ₐ[F] K)), ∀ x, ρ σ x = x)
    {x : M} (hx : levelNorm ρ i x = 0) : levelNorm ρ j x = 0 := by
  rw [levelNorm_of_le ρ i j hle.1 x (fun σ hσ => hi σ hσ x), hx, smul_zero]

/-- Union of the norm kernels over the levels splitting a representation. -/
def normKernel (hs : ∃ i : Level F K,
    ∀ σ ∈ (i.subgroup : Subgroup (K ≃ₐ[F] K)), ∀ x, ρ σ x = x) : Submodule ℤ M where
  carrier := {x | ∃ i : Level F K,
    (∀ σ ∈ (i.subgroup : Subgroup (K ≃ₐ[F] K)), ∀ y, ρ σ y = y) ∧ levelNorm ρ i x = 0}
  zero_mem' := ⟨hs.choose, hs.choose_spec, map_zero _⟩
  add_mem' := by
    rintro x y ⟨i, hi, hx⟩ ⟨j, hj, hy⟩
    refine ⟨i.sup j, fun σ hσ => hi σ ((Level.le_sup_left i j).1 hσ), ?_⟩
    rw [map_add, levelNorm_zero_refine ρ (Level.le_sup_left i j) hi hx,
      levelNorm_zero_refine ρ (Level.le_sup_right i j) hj hy, add_zero]
  smul_mem' := by
    rintro a x ⟨i, hi, hx⟩
    exact ⟨i, hi, by rw [map_smul, hx, smul_zero]⟩

/-- A norm-zero element of a permutation lattice vanishes in the coinvariants. -/
theorem mem_coinvariants_ker {I : Type*} (b : Module.Basis I ℤ M)
    (hb : ∀ (σ : K ≃ₐ[F] K) (i : I), ∃ j, ρ σ (b i) = b j)
    {i : Level F K} {x : M} (hx : levelNorm ρ i x = 0) : x ∈ Coinvariants.ker ρ := by
  apply (Coinvariants.mk_eq_zero ρ).mp
  apply CoinvariantsNorm.eq_zero_of_smul_eq_zero_of_permuted ρ b hb
    (Fintype.card_ne_zero (α := i.Quot))
  have h := congrArg (Coinvariants.mk ρ) hx
  simpa only [levelNorm_apply, map_sum, Coinvariants.mk_self_apply, Finset.sum_const,
    Finset.card_univ, map_zero] using h

theorem levelNorm_fixed (i : Level F K)
    (hi : ∀ σ ∈ (i.subgroup : Subgroup (K ≃ₐ[F] K)), ∀ x, ρ σ x = x)
    (σ : K ≃ₐ[F] K) (x : M) : ρ σ (levelNorm ρ i x) = levelNorm ρ i x := by
  rw [levelNorm_apply, map_sum]
  refine Fintype.sum_equiv (Equiv.mulLeft (σ : i.Quot)) _ _ (fun t => ?_)
  rw [Equiv.coe_mulLeft, ← Module.End.mul_apply, ← map_mul]
  have hmem : (σ * Quotient.out t)⁻¹ * Quotient.out ((σ : i.Quot) * t) ∈
      (i.subgroup : Subgroup (K ≃ₐ[F] K)) := by
    rw [← QuotientGroup.eq, QuotientGroup.mk_mul, QuotientGroup.out_eq', QuotientGroup.out_eq']
  exact (congrArg (ρ (σ * Quotient.out t)) (hi _ hmem x).symm).trans
    (by rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel_left])

section Exact

variable {ρ} {B P : Type*} [AddCommGroup B] [AddCommGroup P]
  {β : Representation ℤ (K ≃ₐ[F] K) B} {π : Representation ℤ (K ≃ₐ[F] K) P}

theorem map_levelNorm (f : IntertwiningMap ρ β) (i : Level F K) (x : M) :
    f (levelNorm ρ i x) = levelNorm β i (f x) := by
  simp only [levelNorm_apply, map_sum, f.isIntertwining]

variable [Module.IsTorsionFree ℤ M] (a : IntertwiningMap ρ β) (p : IntertwiningMap β π)
  (ha : Function.Injective a) (he : LinearMap.range a.toLinearMap = LinearMap.ker p.toLinearMap)

include ha he in
/-- If the kernel is torsion-free and the middle action factors through a finite
quotient, a splitting level for both outer terms splits the middle term. -/
theorem split_middle (i j : Level F K)
    (hM : ∀ σ ∈ (i.subgroup : Subgroup (K ≃ₐ[F] K)), ∀ x, ρ σ x = x)
    (hP : ∀ σ ∈ (i.subgroup : Subgroup (K ≃ₐ[F] K)), ∀ x, π σ x = x)
    (hB : ∀ σ ∈ (j.subgroup : Subgroup (K ≃ₐ[F] K)), ∀ x, β σ x = x)
    (σ : K ≃ₐ[F] K) (hσ : σ ∈ (i.subgroup : Subgroup (K ≃ₐ[F] K))) (y : B) :
    β σ y = y := by
  have hd : β σ y - y ∈ LinearMap.range a.toLinearMap := by
    rw [he, LinearMap.mem_ker]
    change p (_ - _) = 0
    rw [map_sub, p.isIntertwining, hP σ hσ, sub_self]
  obtain ⟨x, hx⟩ := hd
  change a x = β σ y - y at hx
  have hpow (n : ℕ) : a (n • x) = β (σ ^ n) y - y := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', map_mul, Module.End.mul_apply, succ_nsmul, map_add,
        ← hM σ hσ (n • x), a.isIntertwining, ih, map_sub, hx]
      abel
  let n := orderOf (σ : j.Quot)
  have hn : σ ^ n ∈ (j.subgroup : Subgroup (K ≃ₐ[F] K)) := by
    rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_pow]
    exact pow_orderOf_eq_one _
  have hv : (n : ℤ) • x = 0 := by
    apply ha
    rw [Nat.cast_smul_eq_nsmul ℤ, hpow, hB _ hn, sub_self, map_zero]
  have hn' : (n : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (orderOf_pos (σ : j.Quot)).ne'
  rw [(smul_eq_zero_iff_right hn').mp hv, map_zero] at hx
  exact sub_eq_zero.mp hx.symm

include ha he in
/-- Correct a lift by a kernel element whose norm accounts for the defect. -/
theorem lift_norm_zero (hp : Function.Surjective p) (i j : Level F K)
    (hM : ∀ σ ∈ (i.subgroup : Subgroup (K ≃ₐ[F] K)), ∀ x, ρ σ x = x)
    (hP : ∀ σ ∈ (i.subgroup : Subgroup (K ≃ₐ[F] K)), ∀ x, π σ x = x)
    (hB : ∀ σ ∈ (j.subgroup : Subgroup (K ≃ₐ[F] K)), ∀ x, β σ x = x)
    (hn : ∀ x, (∀ σ, ρ σ x = x) → ∃ z, levelNorm ρ i z = x)
    (x : P) (hx : levelNorm π i x = 0) :
    (∀ σ ∈ (i.subgroup : Subgroup (K ≃ₐ[F] K)), ∀ y, β σ y = y) ∧
      ∃ y, p y = x ∧ levelNorm β i y = 0 := by
  have hi := split_middle a p ha he i j hM hP hB
  refine ⟨hi, ?_⟩
  obtain ⟨y, rfl⟩ := hp x
  have hd : levelNorm β i y ∈ LinearMap.range a.toLinearMap := by
    rw [he, LinearMap.mem_ker]
    exact (map_levelNorm p i y).trans hx
  obtain ⟨w, hw⟩ := hd
  change a w = levelNorm β i y at hw
  obtain ⟨z, hz⟩ := hn w fun σ => ha (by
    rw [a.isIntertwining, hw, levelNorm_fixed β i hi])
  have hzero : p (a z) = 0 := by
    change a z ∈ LinearMap.ker p.toLinearMap
    rw [← he]
    exact ⟨z, rfl⟩
  exact ⟨y - a z, by rw [map_sub, hzero, sub_zero],
    by rw [map_sub, ← map_levelNorm a, hz, hw, sub_self]⟩

end Exact

variable {X : ReductiveObject F} (hX : X.IsValid K)

local notation "τ" => (fundamentalGroupGalois F X.Gbar K hX.reductive_bar)

/-- Every representative of a class in the span of norm kernels has norm zero at
some splitting level, including after changing the representative by augmentation. -/
theorem isNormZero_iff {x : fundamentalGroup F X.Gbar K hX.reductive_bar} :
    IsNormZero hX x ↔ Submodule.Quotient.mk x ∈ YbarPlusTorRed hX := by
  refine ⟨fun hx => Submodule.subset_span ⟨x, hx, rfl⟩, fun hx => ?_⟩
  let U := normKernel τ (exists_trivial_level hX)
  have hmem (y : fundamentalGroup F X.Gbar K hX.reductive_bar) :
      y ∈ U ↔ IsNormZero hX y := by
    change (∃ i : Level F K, _ ∧ levelNorm τ i y = 0) ↔ _
    simp only [IsNormZero, levelNorm_apply]
  have hle : YbarPlusTorRed hX ≤ U.map (augmentationImageRed hX).mkQ := by
    rw [YbarPlusTorRed, Submodule.span_le]
    rintro _ ⟨y, hy, rfl⟩
    exact ⟨y, (hmem y).mpr hy, rfl⟩
  obtain ⟨y, hy, he⟩ := hle hx
  have hyx : y - x ∈ augmentationImageRed hX := (Submodule.Quotient.eq _).mp he
  obtain ⟨i, hi⟩ := exists_trivial_level hX
  have hdiff : y - x ∈ U := ⟨i, hi, levelNorm_augmentation hX i hi hyx⟩
  exact (hmem x).mp (by simpa only [sub_sub_cancel] using U.sub_mem hy hdiff)

end Langlands.Endoscopy.Rigid.ReductiveLattice
