import Langlands.BaseChange.Unitary.SimilitudeTwistedCentralizerDescent

/-! # Descent of the commutant of an ordered norm -/

open scoped TensorProduct

namespace Langlands.BaseChange.Unitary

section Adjoint

variable {F A : Type*} [Field F] [Ring A] [Algebra F A]
  (τ : A ≃ₐ[F] A) (y : Aˣ)

local notation "α" => cyclicTwistedAdjoint τ y
local notation "θ" => Units.mapEquiv τ.toMulEquiv
local notation "N[" m "]" => orderedNorm θ m y

private theorem cyclicTwistedAdjoint_apply (x : A) :
    α x = (y : A) * τ x * (y⁻¹ : Aˣ).val := rfl

private theorem units_mapEquiv_pow_apply (m : ℕ) (x : Aˣ) :
    ((θ ^ m) x).val = (τ ^ m) x.val := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [pow_succ' θ, MulAut.mul_apply, pow_succ' τ, AlgEquiv.mul_apply]
    change τ (((θ ^ m) x).val) = _
    rw [ih]

private theorem adjoint_pow (m : ℕ) (x : A) :
    (α ^ m) x = (N[m]).val * (τ ^ m) x * (N[m]⁻¹).val := by
  induction m generalizing x with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, AlgEquiv.mul_apply, ih, cyclicTwistedAdjoint_apply, map_mul, map_mul,
      orderedNorm_succ, mul_inv_rev, Units.val_mul, Units.val_mul, pow_succ,
      AlgEquiv.mul_apply, units_mapEquiv_pow_apply]
    have h := units_mapEquiv_pow_apply τ m y⁻¹
    rw [map_inv] at h
    simp only [h, mul_assoc]

private theorem adjoint_fixes_norm (l : ℕ) (hτ : τ ^ l = 1) :
    α (N[l]).val = (N[l]).val := by
  have h := apply_orderedNorm θ l y
  have hfix : (θ ^ l) y = y := Units.ext (by rw [units_mapEquiv_pow_apply, hτ]; rfl)
  rw [hfix] at h
  change (y * θ (N[l]) * y⁻¹).val = _
  rw [h]
  congr 1
  group

end Adjoint

section Descent

variable {F E A : Type*} [Field F] [Field E] [Algebra F E]
  [Ring A] [Algebra F A] [Algebra E A] [IsScalarTower F E A]
  (τ : A ≃ₐ[F] A) (l : ℕ) (y : Aˣ)

local notation "α" => cyclicTwistedAdjoint τ y
local notation "N" => orderedNorm (Units.mapEquiv τ.toMulEquiv) l y
local notation "C" => Subalgebra.centralizer E {Units.val N}

omit [Algebra F E] [IsScalarTower F E A] in
private theorem mem_normCommutant_iff (hτ : τ ^ l = 1) (x : A) :
    x ∈ C ↔ (α ^ l) x = x := by
  simp only [adjoint_pow, hτ, AlgEquiv.one_apply, Subalgebra.mem_centralizer_iff,
    Set.mem_singleton_iff, forall_eq]
  constructor
  · intro hx
    rw [hx, mul_assoc, Units.mul_inv, mul_one]
  · intro hx
    have h := congrArg (· * (N).val) hx
    rw [mul_assoc, Units.inv_mul, mul_one] at h
    exact h

private theorem fixed_of_fixed (x : adjointFixedAlgebra α) (m : ℕ) :
    (α ^ m) x.val = x.val := by
  induction m with
  | zero => rfl
  | succ m ih => rw [pow_succ', AlgEquiv.mul_apply, ih]; exact x.property

private theorem twistedCentralizerDescent
    {σ : E ≃ₐ[F] E} (hσ : IsCyclicAlgebra σ l) (hτ : τ ^ l = 1)
    (hsemi : ∀ (r : E) (x : A), τ (r • x) = σ r • τ x) :
    ∃ e : E ⊗[F] adjointFixedAlgebra α ≃ₐ[E] C,
      ∀ r x, (e (r ⊗ₜ[F] x)).val = r • (x : A) := by
  let C₀ := (C).restrictScalars F
  let : Algebra E C₀ := (inferInstance : Algebra E C)
  let : IsScalarTower F E C₀ := (inferInstance : IsScalarTower F E C)
  have hmem (x : A) : x ∈ C₀ ↔ (α ^ l) x = x := mem_normCommutant_iff τ l y hτ x
  have hpow (x : A) : (α ^ l) (α x) = α ((α ^ l) x) :=
    congrArg (fun e : A ≃ₐ[F] A => e x) ((Commute.refl α).pow_left l).eq
  let f : C₀ →ₐ[F] C₀ := ((α).toAlgHom.comp C₀.val).codRestrict C₀ fun x =>
    (hmem _).2 (by rw [AlgHom.comp_apply]; exact (hpow x.val).trans (congrArg α ((hmem _).1 x.property)))
  let β : C₀ ≃ₐ[F] C₀ := AlgEquiv.ofBijective f ⟨
    fun _ _ h => Subtype.ext ((α).injective (congrArg Subtype.val h)),
    fun x => by
      have hx : (α).symm x.val ∈ C₀ := (hmem _).2 ((α).injective (by
        rw [← hpow, AlgEquiv.apply_symm_apply, (hmem _).1 x.property]))
      exact ⟨⟨(α).symm x.val, hx⟩, Subtype.ext ((α).apply_symm_apply _)⟩⟩
  have hβ (x : C₀) : (β x).val = α x.val := rfl
  have hβpow (m : ℕ) (x : C₀) : ((β ^ m) x).val = (α ^ m) x.val := by
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [pow_succ' β, pow_succ' α, AlgEquiv.mul_apply, AlgEquiv.mul_apply, hβ, ih]
  have hβl : β ^ l = 1 := AlgEquiv.ext fun x => Subtype.ext
    ((hβpow l x).trans ((hmem _).1 x.property))
  have hβsemi (r : E) (x : C₀) : β (r • x) = σ r • β x := Subtype.ext (by
    change α (r • x.val) = σ r • α x.val
    simp only [cyclicTwistedAdjoint_apply, hsemi, mul_smul_comm, smul_mul_assoc])
  let fix : adjointFixedAlgebra α ≃ₐ[F] adjointFixedAlgebra β :=
    { toFun := fun x => ⟨⟨x.val, (hmem _).2 (fixed_of_fixed τ y x l)⟩,
        Subtype.ext x.property⟩
      invFun := fun x => ⟨x.val.val, congrArg Subtype.val x.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl
      map_add' := fun _ _ => rfl
      commutes' := fun _ => rfl }
  refine ⟨(Algebra.TensorProduct.congr (AlgEquiv.refl : E ≃ₐ[E] E) fix).trans
    (cyclicFixedAlgEquiv hσ β hβl hβsemi), ?_⟩
  intro r x
  change (cyclicFixedAlgEquiv hσ β hβl hβsemi
    (Algebra.TensorProduct.congr (AlgEquiv.refl : E ≃ₐ[E] E) fix (r ⊗ₜ[F] x))).val = _
  simp only [Algebra.TensorProduct.congr_apply, Algebra.TensorProduct.map_tmul,
    AlgEquiv.coe_toAlgHom, cyclicFixedAlgEquiv_tmul]
  rfl

end Descent

/-- The cyclic fixed-algebra description of the norm commutant. -/
theorem cyclicTwistedCentralizerDescent : CyclicTwistedCentralizerDescentStatement := by
  intro F E A _ _ _ _ _ _ _ σ l hσ τ hτ hsemi y
  exact ⟨adjoint_fixes_norm τ y l hτ, twistedCentralizerDescent τ l y hσ hτ hsemi⟩

end Langlands.BaseChange.Unitary
