import Langlands.AbelianScheme.Tate.TwistPrimeComparisonProof
import Langlands.AbelianScheme.Tate.TwistRationalPrimeScalars
import Mathlib.LinearAlgebra.TensorProduct.Prod

/-! # Splitting the Tate twist at one prime -/

open scoped TensorProduct

noncomputable section

namespace Langlands.TateTwist.Divisibility

universe u v

variable (R : Type u) [CommRing R] (p : ℕ) [Fact p.Prime]

local instance primeFactAtIndex (q : Nat.Primes) : Fact (q : ℕ).Prime := ⟨q.property⟩

private theorem eq_prime_of_not_coprime (q : Nat.Primes) (hq : ¬ (q : ℕ).Coprime p) :
    q = (⟨p, Fact.out⟩ : Nat.Primes) :=
  Subtype.ext ((Nat.prime_dvd_prime_iff_eq q.property (Fact.out : p.Prime)).mp
    (not_not.mp (mt q.property.coprime_iff_not_dvd.mpr hq)))

/-- Split the full integral twist into the prime-adic twist and its away part. -/
def integralPrimeAwayEquiv : Full R ≃+ TateTwist.Integral R p × Away R p := by
  let ef := (fullPrimeProductComparison R).choose
  let ea := (awayPrimeProductComparison R p).choose
  have hf (x : Full R) : ef x = toPrimeProduct R x :=
    DFunLike.congr_fun (fullPrimeProductComparison R).choose_spec.1 x
  have ha (x : Full R) : ea (restrictAway R p x) = primeProductRestrict R p (ef x) := by
    rw [hf, ← toPrimeProduct_restrictAway]
    exact DFunLike.congr_fun (awayPrimeProductComparison R p).choose_spec.1 _
  refine AddEquiv.ofBijective ((fullToPrime R p).prod (restrictAway R p)) ⟨?_, ?_⟩
  · intro x y he
    apply ef.injective
    funext q
    by_cases hq : (q : ℕ).Coprime p
    · have hxy : restrictAway R p x = restrictAway R p y := congrArg Prod.snd he
      exact congrFun ((ha x).symm.trans ((congrArg ea hxy).trans (ha y))) ⟨q, hq⟩
    · rw [eq_prime_of_not_coprime p q hq, hf, hf]
      exact congrArg Prod.fst he
  · intro z
    let c : PrimeProduct R := fun q =>
      if hq : (q : ℕ).Coprime p then ea z.2 ⟨q, hq⟩
      else (eq_prime_of_not_coprime p q hq).symm ▸ z.1
    refine ⟨ef.symm c, Prod.ext ?_ ?_⟩
    · change fullToPrime R p (ef.symm c) = z.1
      have he := congrFun (hf (ef.symm c)) (⟨p, Fact.out⟩ : Nat.Primes)
      rw [ef.apply_symm_apply] at he
      have hn : ¬ p.Coprime p := fun h =>
        (Fact.out : p.Prime).coprime_iff_not_dvd.mp h dvd_rfl
      exact he.symm.trans (by simp [c, hn])
    · apply ea.injective
      change ea (restrictAway R p (ef.symm c)) = ea z.2
      rw [ha, ef.apply_symm_apply]
      funext q
      change c q.val = ea z.2 q
      exact dite_eq_left q.property

private theorem padicTensor_isLocalizedModule (M : Type v) [AddCommGroup M] [Module ℤ_[p] M] :
    IsLocalizedModule (nonZeroDivisors ℤ)
      ((TensorProduct.mk ℤ_[p] ℚ_[p] M 1).restrictScalars ℤ) := by
  let f := TensorProduct.mk ℤ_[p] ℚ_[p] M 1
  have : IsLocalizedModule (nonZeroDivisors ℤ_[p]) f :=
    IsLocalization.tensorProduct_isLocalizedModule (nonZeroDivisors ℤ_[p]) ℚ_[p]
  constructor
  · intro s
    have hs : IsUnit ((s : ℤ) : ℚ) :=
      isUnit_iff_ne_zero.mpr (Int.cast_ne_zero.mpr (nonZeroDivisors.coe_ne_zero s))
    let l : ℚ →ₐ[ℤ] Module.End ℤ (ℚ_[p] ⊗[ℤ_[p]] M) := Algebra.lsmul ℤ ℤ _
    rw [← l.commutes (s : ℤ)]
    exact hs.map l
  · intro y
    obtain ⟨⟨x, d⟩, hd⟩ := IsLocalizedModule.surj (nonZeroDivisors ℤ_[p]) f y
    obtain ⟨u, k, hk⟩ : ∃ (u : ℤ_[p]ˣ) (k : ℕ), (d : ℤ_[p]) = ↑u * (p : ℤ_[p]) ^ k :=
      ⟨_, _, PadicInt.unitCoeff_spec (nonZeroDivisors.coe_ne_zero d)⟩
    have hpos : (p : ℤ) ^ k ≠ 0 := pow_ne_zero k
      (Int.natCast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
    refine ⟨⟨(↑(u⁻¹) : ℤ_[p]) • x, ⟨(p : ℤ) ^ k, mem_nonZeroDivisors_iff_ne_zero.mpr hpos⟩⟩, ?_⟩
    change (p : ℤ) ^ k • y = f ((↑(u⁻¹) : ℤ_[p]) • x)
    rw [map_smul, ← hd]
    change (p : ℤ) ^ k • y = (↑(u⁻¹) : ℤ_[p]) • ((d : ℤ_[p]) • y)
    rw [hk, smul_smul, ← mul_assoc, Units.inv_mul, one_mul, ← Int.cast_smul_eq_zsmul ℤ_[p]]
    push_cast
    rfl
  · intro x y h
    have he : f x = f y := h
    obtain ⟨d, hd⟩ := IsLocalizedModule.exists_of_eq (S := nonZeroDivisors ℤ_[p]) he
    obtain ⟨u, k, hk⟩ : ∃ (u : ℤ_[p]ˣ) (k : ℕ), (d : ℤ_[p]) = ↑u * (p : ℤ_[p]) ^ k :=
      ⟨_, _, PadicInt.unitCoeff_spec (nonZeroDivisors.coe_ne_zero d)⟩
    have hpos : (p : ℤ) ^ k ≠ 0 := pow_ne_zero k
      (Int.natCast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
    refine ⟨⟨(p : ℤ) ^ k, mem_nonZeroDivisors_iff_ne_zero.mpr hpos⟩, ?_⟩
    change (d : ℤ_[p]) • x = (d : ℤ_[p]) • y at hd
    rw [hk, mul_smul, mul_smul, ← Units.smul_def, ← Units.smul_def] at hd
    have hxy := (MulAction.injective u) hd
    change (p : ℤ) ^ k • x = (p : ℤ) ^ k • y
    rw [← Int.cast_smul_eq_zsmul ℤ_[p], ← Int.cast_smul_eq_zsmul ℤ_[p]]
    push_cast
    exact hxy

private def padicTensorEquiv (M : Type v) [AddCommGroup M] [Module ℤ_[p] M] :
    ℚ ⊗[ℤ] M ≃ₗ[ℚ] ℚ_[p] ⊗[ℤ_[p]] M := by
  haveI := padicTensor_isLocalizedModule p M
  haveI : IsLocalizedModule (nonZeroDivisors ℤ) (TensorProduct.mk ℤ ℚ M 1) :=
    IsLocalization.tensorProduct_isLocalizedModule (nonZeroDivisors ℤ) ℚ
  let e := IsLocalizedModule.linearEquiv (nonZeroDivisors ℤ) (TensorProduct.mk ℤ ℚ M 1)
    ((TensorProduct.mk ℤ_[p] ℚ_[p] M 1).restrictScalars ℤ)
  exact { e.toAddEquiv with map_smul' := map_rat_smul e }

private theorem padicTensorEquiv_tmul (M : Type v) [AddCommGroup M] [Module ℤ_[p] M]
    (q : ℚ) (x : M) :
    padicTensorEquiv p M (q ⊗ₜ[ℤ] x) = (q : ℚ_[p]) ⊗ₜ[ℤ_[p]] x := by
  have he : padicTensorEquiv p M ((1 : ℚ) ⊗ₜ[ℤ] x) = (1 : ℚ_[p]) ⊗ₜ[ℤ_[p]] x := by
    have := padicTensor_isLocalizedModule p M
    apply IsLocalizedModule.linearEquiv_apply
  calc
    _ = padicTensorEquiv p M (q • ((1 : ℚ) ⊗ₜ[ℤ] x)) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    _ = _ := by
      rw [map_smul, he, TensorProduct.smul_tmul']
      simp

/-- Split the rational twist using the actual extraction and restriction maps. -/
def rationalPrimeAwayEquiv :
    RationalFull R ≃ₗ[ℚ] TateTwist.Rational R p × RationalAway R p := by
  let e : Full R ≃ₗ[ℤ] TateTwist.Integral R p × Away R p :=
    (integralPrimeAwayEquiv R p).toIntLinearEquiv
  let f := (e.baseChange ℤ ℚ _ _).trans
    ((TensorProduct.prodRight ℤ ℚ ℚ _ _).trans
      (LinearEquiv.prodCongr (padicTensorEquiv p (TateTwist.Integral R p))
        (LinearEquiv.refl ℚ (RationalAway R p))))
  have hf : f.toLinearMap = (rationalFullToPrime R p).prod (rationalRestrictAway R p) := by
    apply TensorProduct.AlgebraTensorModule.ext
    intro q x
    change (padicTensorEquiv p _ (q ⊗ₜ[ℤ] fullToPrime R p x),
      q ⊗ₜ[ℤ] restrictAway R p x) = _
    rw [padicTensorEquiv_tmul]
    exact Prod.ext (rationalFullToPrime_tmul R p q x).symm rfl
  refine LinearEquiv.ofBijective ((rationalFullToPrime R p).prod (rationalRestrictAway R p)) ?_
  rw [← hf]
  exact f.bijective

@[simp] theorem rationalPrimeAwayEquiv_fst (x : RationalFull R) :
    (rationalPrimeAwayEquiv R p x).1 = rationalFullToPrime R p x := rfl

@[simp] theorem rationalPrimeAwayEquiv_snd (x : RationalFull R) :
    (rationalPrimeAwayEquiv R p x).2 = rationalRestrictAway R p x := rfl

/-- The two factors carry the prime projection and the away restriction of the
rationalized residue scalars. -/
theorem rationalPrimeAwayEquiv_scalarAction
    (a : ℚ ⊗[ℤ] Global.ProfiniteIntegerRing) (x : RationalFull R) :
    rationalPrimeAwayEquiv R p (rationalScalarAction R (fun _ => True) a x) =
      (Global.ProfiniteIntegerRing.rationalToPadic p a • (rationalPrimeAwayEquiv R p x).1,
        rationalAwayScalarAction R p (GroupScheme.Tate.rationalScalarRestrictAway p a)
          (rationalPrimeAwayEquiv R p x).2) :=
  Prod.ext (rationalFullToPrime_scalarAction R p a x)
    (rationalRestrictAway_scalarAction R p a x)

end Langlands.TateTwist.Divisibility
