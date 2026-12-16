import Mathlib.RingTheory.Discriminant
import Mathlib.RingTheory.Finiteness.Cardinality
import Mathlib.Algebra.Module.Projective

/-! # The discriminant bound for finite projective over-algebras -/

open Module Matrix

namespace Langlands.AlgebraicGeometry.NormalizationModuli

variable {R B C ι : Type*} [CommRing R] [CommRing B] [CommRing C]
  [Algebra R B] [Algebra R C]

variable [Module.Finite R C] [Module.Projective R C]

/-- Compute traces on a finite free module containing `C` as a summand.
For any multiplier taking `C` into `B`, the trace can instead be computed on `B`. -/
theorem exists_trace_on_overalgebra [Module.Free R B] [Module.Finite R B]
    (f : B →ₐ[R] C) (hf : Function.Injective f) :
    ∃ τ : C →ₗ[R] R, ∀ b : B, (∀ c : C, f b * c ∈ Set.range f) →
      τ (f b) = Algebra.trace R B b := by
  obtain ⟨n, p, hp⟩ := Module.Finite.exists_fin' R C
  obtain ⟨i, hi⟩ := p.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hp)
  let τ : C →ₗ[R] R :=
    { toFun := fun c => LinearMap.trace R (Fin n → R) (i ∘ₗ Algebra.lmul R C c ∘ₗ p)
      map_add' := by intros; simp [LinearMap.add_comp, LinearMap.comp_add]
      map_smul' := by intros; simp [LinearMap.smul_comp, LinearMap.comp_smul] }
  refine ⟨τ, fun b hb => ?_⟩
  let g : C →ₗ[R] B := (LinearEquiv.ofInjective f.toLinearMap hf).symm.toLinearMap ∘ₗ
    (Algebra.lmul R C (f b)).codRestrict (LinearMap.range f.toLinearMap) hb
  have hg (c : C) : f (g c) = f b * c :=
    LinearEquiv.ofInjective_symm_apply f.toLinearMap (h := hf) ⟨f b * c, hb c⟩
  have e₁ : (i ∘ₗ f.toLinearMap) ∘ₗ (g ∘ₗ p) = i ∘ₗ Algebra.lmul R C (f b) ∘ₗ p := by
    apply LinearMap.ext
    intro x
    exact congrArg i (hg (p x))
  have e₂ : (g ∘ₗ p) ∘ₗ (i ∘ₗ f.toLinearMap) = Algebra.lmul R B b := by
    rw [LinearMap.comp_assoc, ← LinearMap.comp_assoc f.toLinearMap, hi, LinearMap.id_comp]
    apply LinearMap.ext
    intro x
    apply hf
    exact (hg (f x)).trans (map_mul f b x).symm
  rw [Algebra.trace_apply, ← e₂, LinearMap.trace_comp_comm', e₁]
  rfl

variable [Fintype ι] [DecidableEq ι]

/-- If the scalar annihilator of `C / B` has the property
that its common kernel vanishes, then the discriminant of `B` carries `C`
into `B`. The base ring can have nilpotents. -/
theorem discr_smul_mem_range (e : Basis ι R B) (f : B →ₐ[R] C) (hf : Function.Injective f)
    (hsep : ∀ x y : C, (∀ r : R, (∀ c : C, r • c ∈ Set.range f) → r • x = r • y) → x = y)
    (z : C) : Algebra.discr R e • z ∈ Set.range f := by
  classical
  let : Module.Free R B := Module.Free.of_basis e
  let : Module.Finite R B := Module.Finite.of_basis e
  obtain ⟨τ, hτ⟩ := exists_trace_on_overalgebra f hf
  let v : ι → R := fun j => τ (z * f (e j))
  let M := Algebra.traceMatrix R e
  refine ⟨e.equivFun.symm (M.cramer v), hsep _ _ fun r hr => ?_⟩
  obtain ⟨b, hb⟩ := hr z
  have hv : r • v = M *ᵥ e.equivFun b := by
    rw [Algebra.traceMatrix_of_basis_mulVec]
    funext j
    change r • τ (z * f (e j)) = _
    rw [← map_smul, ← smul_mul_assoc, ← hb, ← map_mul]
    apply hτ
    intro c
    rw [map_mul, hb, smul_mul_assoc, smul_mul_assoc]
    exact hr _
  rw [← map_smul, ← map_smul, ← map_smul, hv, Matrix.cramer_eq_adjugate_mulVec,
    Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec,
    map_smul, LinearEquiv.symm_apply_apply, map_smul, hb, smul_comm]
  rfl

section Numerators

variable {D : Type*} [CommRing D]

/-- The elements of `B` which become divisible by `d` in the extension. -/
def numeratorIdeal (f : B →+* C) (d : B) : Ideal B :=
  Ideal.comap f (Ideal.span {f d})

theorem mem_numeratorIdeal {f : B →+* C} {d x : B} :
    x ∈ numeratorIdeal f d ↔ ∃ c : C, f x = f d * c :=
  Ideal.mem_span_singleton

theorem mem_numeratorIdeal_self (f : B →+* C) (d : B) : d ∈ numeratorIdeal f d :=
  mem_numeratorIdeal.mpr ⟨1, (mul_one _).symm⟩

/-- Multiplicative closure expressed using only ideal arithmetic in `B`. -/
theorem numeratorIdeal_sq (f : B →+* C) (hf : Function.Injective f) (d : B)
    (h : ∀ c : C, f d * c ∈ Set.range f) :
    numeratorIdeal f d ^ 2 = Ideal.span {d} * numeratorIdeal f d := by
  rw [sq]
  apply le_antisymm
  · refine Ideal.mul_le.mpr fun a ha b hb => ?_
    obtain ⟨x, hx⟩ := mem_numeratorIdeal.mp ha
    obtain ⟨y, hy⟩ := mem_numeratorIdeal.mp hb
    obtain ⟨z, hz⟩ := h (x * y)
    refine Ideal.mem_span_singleton_mul.mpr ⟨z, mem_numeratorIdeal.mpr ⟨_, hz⟩, hf ?_⟩
    rw [map_mul, map_mul, hx, hy, hz]
    ac_rfl
  · exact mul_le_mul_left (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr
      (mem_numeratorIdeal_self f d))) _

/-- A homomorphism over `B` exists uniquely exactly when the numerator
ideals are nested. Multiplication by `d` must be injective in the target. -/
theorem existsUnique_lift_iff (f : B →+* C) (hf : Function.Injective f) (g : B →+* D)
    (d : B) (h : ∀ c : C, f d * c ∈ Set.range f) (hd : IsLeftRegular (g d)) :
    (∃! φ : C →+* D, φ.comp f = g) ↔ numeratorIdeal f d ≤ numeratorIdeal g d := by
  constructor
  · rintro ⟨φ, rfl, -⟩ a ha
    obtain ⟨x, hx⟩ := mem_numeratorIdeal.mp ha
    exact mem_numeratorIdeal.mpr ⟨φ x, (congrArg φ hx).trans (map_mul φ _ _)⟩
  intro hle
  choose b hb using h
  have hex (x : C) : ∃ y : D, g (b x) = g d * y :=
    mem_numeratorIdeal.mp (hle (mem_numeratorIdeal.mpr ⟨x, hb x⟩))
  choose φ hφ using hex
  have ha (x y : C) : b (x + y) = b x + b y := by
    apply hf
    rw [hb, map_add, hb, hb, mul_add]
  have hm (x y : C) : d * b (x * y) = b x * b y := by
    apply hf
    rw [map_mul, map_mul, hb, hb, hb]
    ac_rfl
  have hc (x : B) : φ (f x) = g x := by
    apply hd
    change g d * φ (f x) = g d * g x
    rw [← hφ, ← map_mul, hf (show f (b (f x)) = f (d * x) by rw [hb, map_mul])]
  let F : C →+* D :=
    { toFun := φ
      map_zero' := by simpa using hc 0
      map_one' := by simpa using hc 1
      map_add' := fun x y => hd (show g d * φ (x + y) = g d * (φ x + φ y) by
        rw [← hφ, ha, map_add, hφ, hφ, mul_add])
      map_mul' := fun x y => hd (hd (show g d * (g d * φ (x * y)) = g d * (g d * (φ x * φ y)) by
        rw [← hφ, ← map_mul, hm, map_mul, hφ, hφ]
        ac_rfl)) }
  refine ⟨F, RingHom.ext hc, ?_⟩
  intro ψ hψ
  have hψ' (x : B) : ψ (f x) = g x := DFunLike.congr_fun hψ x
  apply RingHom.ext
  intro x
  apply hd
  change g d * ψ x = g d * φ x
  rw [← hφ, ← hψ', ← hψ', ← map_mul, hb]

end Numerators

theorem discr_mul_mem_range (e : Basis ι R B) (f : B →ₐ[R] C) (hf : Function.Injective f)
    (hsep : ∀ x y : C, (∀ r : R, (∀ c : C, r • c ∈ Set.range f) → r • x = r • y) → x = y)
    (z : C) : f (algebraMap R B (Algebra.discr R e)) * z ∈ Set.range f := by
  rw [f.commutes, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
  exact discr_smul_mem_range e f hf hsep z

end Langlands.AlgebraicGeometry.NormalizationModuli
