import Langlands.Ngo.ToralDifferentialProof
import Langlands.Ngo.ToralInvariantForms
import Langlands.Ngo.ToralFormDiscriminantProof
import Langlands.Ngo.ToralJacobianProof
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed

/-! # A basis of invariant forms by Cramer's rule -/

set_option autoImplicit false
noncomputable section
open Module Matrix

universe u v w z

namespace Langlands.Ngo

section Cramer

variable {R : Type*} [CommRing R] [IsDomain R] {M : Type*} [AddCommGroup M] [Module R M]
  {n : ℕ} (B : Basis (Fin n) R M) (f : Fin n → M) (x : M)

private theorem existsUnique_sum_of_dvd
    (A : Matrix (Fin n) (Fin n) R) (hA : ∀ i j, A i j = B.repr (f i) j)
    (hdet : A.det ≠ 0)
    (hd : ∀ i, A.det ∣ (A.updateRow i (fun j => B.repr x j)).det) :
    ∃! c : Fin n → R, ∑ i, c i • f i = x := by
  let b : Fin n → R := fun j => B.repr x j
  have hcoord (c : Fin n → R) : ∑ i, c i • f i = x ↔ Aᵀ *ᵥ c = b := by
    rw [← B.repr.injective.eq_iff, Finsupp.ext_iff, funext_iff (f := Aᵀ *ᵥ c)]
    simp only [map_sum, Finsupp.finsetSum_apply, map_smul, Finsupp.smul_apply, smul_eq_mul,
      mulVec, dotProduct, transpose_apply, hA, b, mul_comm]
  have hd' (i) : A.det ∣ Aᵀ.cramer b i := by
    rw [cramer_transpose_apply]
    exact hd i
  choose c hc using hd'
  have hcr : Aᵀ.cramer b = A.det • c := funext hc
  have he := Matrix.mulVec_cramer Aᵀ b
  rw [hcr, Matrix.mulVec_smul, Matrix.det_transpose] at he
  have hcb : Aᵀ *ᵥ c = b := by
    ext i
    exact mul_left_cancel₀ hdet (congrFun he i)
  refine ⟨c, (hcoord c).mpr hcb, fun d hd => ?_⟩
  apply Matrix.mulVec_injective_of_det_ne_zero (M := Aᵀ) (by rwa [det_transpose])
  exact ((hcoord d).mp hd).trans hcb.symm

end Cramer

variable (k : Type u) [Field k] {ι : Type v} {X : Type w} {Y : Type z}
  [AddCommGroup X] [AddCommGroup Y] (P : RootDatum ι X Y)

private theorem basis_of_sum {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {n : ℕ} (f : Fin n → M)
    (hli : ∀ c : Fin n → R, ∑ i, c i • f i = 0 → ∀ i, c i = 0)
    (hsp : ∀ x : M, ∃ c : Fin n → R, ∑ i, c i • f i = x) :
    ∃ d : Basis (Fin n) R M, ∀ i, d i = f i := by
  have hli' : LinearIndependent R f := Fintype.linearIndependent_iff.mpr hli
  have hsp' : ⊤ ≤ Submodule.span R (Set.range f) := fun x _ =>
    (Submodule.mem_span_range_iff_exists_fun R).mpr (hsp x)
  exact ⟨Basis.mk hli' hsp', Basis.mk_apply _ _⟩

set_option synthInstance.maxHeartbeats 80000 in
/-- An expansion over the polynomial ring of a fixed form in fixed rows descends by
uniqueness, including uniqueness for expansions of zero. -/
private theorem basis_of_unique_expansion {n : ℕ}
    (ω : Fin n → toralForms k X (toralAlgebra k X))
    (hω : ∀ i, ω i ∈ toralInvariantForms k P)
    (h : ∀ x : toralInvariantForms k P, ∃! c : Fin n → toralAlgebra k X,
      ∑ i, c i • ω i = x.val) :
    ∃ d : Basis (Fin n) (toralInvariants k P) (toralInvariantForms k P),
      ∀ i, (d i).val = ω i := by
  let f : Fin n → toralInvariantForms k P := fun i => ⟨ω i, hω i⟩
  have he (c : Fin n → toralInvariants k P) :
      (∑ i, c i • f i).val = ∑ i, (c i).val • ω i := by
    rw [Submodule.coe_sum]
    rfl
  have hli : ∀ c : Fin n → toralInvariants k P, ∑ i, c i • f i = 0 → ∀ i, c i = 0 := by
    intro c hc i
    have h0 : (fun j => (c j).val) = (0 : Fin n → toralAlgebra k X) :=
      (h 0).unique (by rw [← he, hc]) (by simp)
    apply Subtype.ext
    exact congrFun h0 i
  have hsp : ∀ x : toralInvariantForms k P, ∃ c : Fin n → toralInvariants k P,
      ∑ i, c i • f i = x := by
    intro x
    obtain ⟨c, hc, hu⟩ := h x
    have hc' (g : P.weylGroup) : (fun i => toralAction k P g (c i)) = c := by
      apply hu
      calc
        _ = toralFormAction k P g (∑ i, c i • ω i) := by
          rw [map_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [toralFormAction_smul, hω i g]
        _ = x.val := by rw [hc, x.property g]
    let c' : Fin n → toralInvariants k P := fun i => ⟨c i, fun g => congrFun (hc' g) i⟩
    exact ⟨c', Subtype.ext ((he c').trans hc)⟩
  obtain ⟨d, hd⟩ := basis_of_sum (R := toralInvariants k P) f hli hsp
  exact ⟨d, fun i => by rw [hd]⟩

/-- A nonzero determinant whose square divides the discriminant gives a basis
whenever the discriminant divides all squares of invariant row determinants. -/
theorem toralInvariantForms_basis_of_det [Finite ι] {n : ℕ} (L : Basis (Fin n) ℤ X)
    (ω : Fin n → toralForms k X (toralAlgebra k X)) (hω : ∀ i, ω i ∈ toralInvariantForms k P)
    (hne : (toralFormRows k L ω).det ≠ 0)
    (hdet : (toralFormRows k L ω).det ^ 2 ∣ (rootDiscriminant k P).val)
    (hd : ∀ v : Fin n → toralForms k X (toralAlgebra k X), (∀ i, v i ∈ toralInvariantForms k P) →
      (rootDiscriminant k P).val ∣ (toralFormRows k L v).det ^ 2) :
    ∃ d : Basis (Fin n) (toralInvariants k P) (toralInvariantForms k P),
      ∀ i, (d i).val = ω i := by
  have : IsIntegrallyClosed (toralAlgebra k X) :=
    IsIntegrallyClosed.of_equiv (toralCoordinates k L).symm.toRingEquiv
  apply basis_of_unique_expansion k P ω hω
  intro x
  let B := (L.baseChange k).baseChange (toralAlgebra k X)
  refine existsUnique_sum_of_dvd B ω x.val (toralFormRows k L ω) (fun _ _ => rfl) hne ?_
  intro i
  let v := Function.update ω i x.val
  have hv (j) : v j ∈ toralInvariantForms k P := by
    by_cases h : j = i
    · subst j
      simp [v]
    · simpa [v, h] using hω j
  have he : (toralFormRows k L ω).updateRow i (fun j => B.repr x.val j) = toralFormRows k L v := by
    ext l j
    by_cases h : l = i <;> simp [toralFormRows, Matrix.updateRow_apply, h, v, B]
  rw [he]
  exact (IsIntegrallyClosed.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp (hdet.trans (hd v hv))

variable [Module.Free ℤ X] [Module.Finite ℤ X] {k P}

/-- In the chosen polynomial coordinates the determinant of the differential rows is
precisely the Jacobian of the generators. -/
theorem ToralGenerators.map_det_differential (F : ToralGenerators k P)
    (L : Basis (Fin (finrank ℤ X)) ℤ X) :
    toralCoordinates k L (toralFormRows k L F.differential).det = F.jacobian L := by
  rw [AlgEquiv.map_det]
  unfold jacobian polynomialJacobian
  apply congrArg Matrix.det
  apply Matrix.ext
  intro i j
  exact (toralDifferential_spec k ι X Y P F i).2 L j

/-- Use the squared Jacobian formula in the polynomial coordinates and transport only
its unit factor back to the symmetric algebra. -/
theorem ToralGenerators.det_differential_sq [Finite ι] (F : ToralGenerators k P)
    (L : Basis (Fin (finrank ℤ X)) ℤ X)
    (hJ : ∃ c : kˣ, F.jacobian L ^ 2 =
      MvPolynomial.C (c : k) * toralCoordinates k L (rootDiscriminant k P).val) :
    ∃ u : (toralAlgebra k X)ˣ, (toralFormRows k L F.differential).det ^ 2 =
      u.val * (rootDiscriminant k P).val := by
  obtain ⟨c, hc⟩ := hJ
  refine ⟨Units.map (algebraMap k (toralAlgebra k X)) c, ?_⟩
  apply (toralCoordinates k L).injective
  change toralCoordinates k L _ = toralCoordinates k L
    (algebraMap k (toralAlgebra k X) (c : k) * _)
  rw [map_pow, F.map_det_differential, map_mul, AlgEquiv.commutes]
  exact hc

/-- Reduction to the root primes and the squared Jacobian identity. -/
theorem toralInvariantForms_basis_of_rootPrime_jacobian
    (hp : ToralRootPrimeStatement.{u,v,w,z}) (hJ : ToralJacobianStatement.{u,v,w,z}) :
    ToralInvariantFormsStatement.{u,v,w,z} := by
  intro K _ I _ M N _ _ _ _ _ _ Q _ b h F
  let L := Module.finBasis ℤ M
  obtain ⟨a, ha⟩ := F.det_differential_sq L (hJ K I M N Q b h F L)
  have hD : (rootDiscriminant K Q).val ≠ 0 := by
    let := Fintype.ofFinite I
    rw [rootDiscriminant_val]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => ((hp K I M N Q b h).1 i).ne_zero
  have hne : (toralFormRows K L F.differential).det ≠ 0 := by
    intro he
    rw [he, zero_pow (by decide)] at ha
    exact (mul_ne_zero a.ne_zero hD) ha.symm
  have hd : (toralFormRows K L F.differential).det ^ 2 ∣ (rootDiscriminant K Q).val := by
    rw [ha]
    exact ⟨↑(a⁻¹), by rw [mul_comm _ (rootDiscriminant K Q).val, mul_assoc,
      Units.mul_inv, mul_one]⟩
  exact toralInvariantForms_basis_of_det K Q L F.differential
    (fun i => (toralDifferential_spec K I M N Q F i).1) hne hd
    (toralFormDiscriminant_of_rootPrime hp K I M N Q b h _ L)

/-- The basic differentials form a basis over the invariant ring. -/
theorem toralInvariantForms_basis : ToralInvariantFormsStatement.{u,v,w,z} :=
  toralInvariantForms_basis_of_rootPrime_jacobian toralRootPrime toralJacobian

end Langlands.Ngo
