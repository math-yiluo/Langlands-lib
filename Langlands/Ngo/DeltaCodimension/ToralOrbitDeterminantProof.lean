import Langlands.Ngo.DeltaCodimension.ToralOrbit
import Langlands.Ngo.ToralWeylFreeProof
import Langlands.Ngo.ToralCoverFreeProof
import Mathlib.LinearAlgebra.SymmetricAlgebra.Basis
import Mathlib.LinearAlgebra.Matrix.Nonsingular

/-! # An orbit determinant supported on the root hyperplanes -/

set_option autoImplicit false
noncomputable section

namespace Langlands.Ngo.DeltaCodimension

/-- Distinct homomorphisms to a domain agreeing on the scalars are linearly independent
already on a basis. -/
private theorem independent_on_basis {R A S I : Type*} [CommRing R] [CommRing A]
    [Algebra R A] [CommRing S] [IsDomain S] [Fintype I]
    (e : Module.Basis I R A) (σ : I → A →+* S) (hinj : Function.Injective σ)
    (c : R →+* S) (hc : ∀ i r, σ i (algebraMap R A r) = c r) :
    LinearIndependent S (fun i j => σ i (e j)) := by
  have hσ : LinearIndependent S (fun i a => σ i a) := by
    refine (linearIndependent_monoidHom A S).comp (fun i => (σ i).toMonoidHom) ?_
    intro i j h
    exact hinj (RingHom.ext fun a => DFunLike.congr_fun h a)
  rw [Fintype.linearIndependent_iff] at hσ ⊢
  intro d hd
  apply hσ d
  funext a
  have hz (j : I) : ∑ i, d i * σ i (e j) = 0 := by
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using congrFun hd j
  have he (i : I) : σ i a = ∑ j, c (e.repr a j) * σ i (e j) := by
    simpa only [map_sum, Algebra.smul_def, map_mul, hc] using congrArg (σ i) (e.sum_repr a).symm
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, he, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun j _ => ?_
  simp_rw [mul_left_comm (d _) (c _), ← Finset.mul_sum, hz, mul_zero]

variable {k ι X Y : Type*} [Field k] [AddCommGroup X] [AddCommGroup Y]
    (P : RootDatum ι X Y) [Fintype P.weylGroup] [DecidableEq P.weylGroup]

private theorem orbit_det_sq_fixed (f : P.weylGroup → toralAlgebra k X) (w : P.weylGroup) :
    toralAction k P w ((orbitMatrix P f).det ^ 2) = (orbitMatrix P f).det ^ 2 := by
  have hm : (toralAction k P w).mapMatrix (orbitMatrix P f) =
      (orbitMatrix P f).submatrix id (Equiv.mulLeft w) := by
    ext i g
    change toralAction k P w (toralAction k P g (f i)) = toralAction k P (w * g) (f i)
    rw [map_mul]
    rfl
  rw [map_pow, AlgHom.map_det, hm, Matrix.det_permute', mul_pow, ← Int.cast_pow,
    ← Units.val_pow_eq_pow_val, Int.units_sq, Units.val_one, Int.cast_one, one_mul]

variable [Finite ι]

omit [Fintype P.weylGroup] [DecidableEq P.weylGroup] in
/-- Any collision of translates modulo an ideal puts the discriminant in that ideal. -/
private theorem orbit_injective_mod
    (hfree : ∀ w : P.weylGroup, w ≠ 1 → ∃ i : ι, toralLinear k (P.root i) ∈
      Ideal.span (Set.range fun a : toralAlgebra k X => toralAction k P w a - a))
    (J : Ideal (toralAlgebra k X)) (hJ : (rootDiscriminant k P).val ∉ J) :
    Function.Injective (fun w => (Ideal.Quotient.mk J).comp (toralAction k P w).toRingHom) := by
  intro g h heq
  by_contra hne
  obtain ⟨i, hi⟩ := hfree (g * h⁻¹) (mt mul_inv_eq_one.mp hne)
  have hle : Ideal.span (Set.range fun a : toralAlgebra k X =>
      toralAction k P (g * h⁻¹) a - a) ≤ J := by
    apply Ideal.span_le.mpr
    rintro _ ⟨a, rfl⟩
    apply (Ideal.Quotient.eq_zero_iff_mem (I := J)).mp
    rw [map_sub, sub_eq_zero]
    have H := DFunLike.congr_fun heq (toralAction k P h⁻¹ a)
    change Ideal.Quotient.mk J ((toralAction k P g * toralAction k P h⁻¹) a) =
      Ideal.Quotient.mk J ((toralAction k P h * toralAction k P h⁻¹) a) at H
    rw [← map_mul, ← map_mul, mul_inv_cancel, map_one] at H
    exact H
  apply hJ
  let _ := Fintype.ofFinite ι
  rw [rootDiscriminant_val]
  exact J.mem_of_dvd (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)) (hle hi)

private theorem discriminant_mem_radical
    (hfree : ∀ w : P.weylGroup, w ≠ 1 → ∃ i : ι, toralLinear k (P.root i) ∈
      Ideal.span (Set.range fun a : toralAlgebra k X => toralAction k P w a - a))
    (e : Module.Basis P.weylGroup (toralInvariants k P) (toralAlgebra k X)) :
    (rootDiscriminant k P).val ∈
      (Ideal.span {(orbitMatrix P e).det ^ 2}).radical := by
  rw [Ideal.radical_eq_sInf, Ideal.mem_sInf]
  rintro J ⟨hle, hprime⟩
  by_contra hJ
  let π := Ideal.Quotient.mk J
  have hdet : π (orbitMatrix P e).det ≠ 0 := by
    rw [RingHom.map_det, ← Matrix.nonsingular_iff_det_ne_zero]
    apply Matrix.Nonsingular.of_linearIndependent_col
    have H := independent_on_basis e (fun w => π.comp (toralAction k P w).toRingHom)
      (orbit_injective_mod P hfree J hJ) (π.comp (toralInvariants k P).val.toRingHom)
      (fun w r => congrArg π (r.property w))
    exact H
  apply pow_ne_zero 2 hdet
  rw [← map_pow]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (hle (Ideal.subset_span (Set.mem_singleton _)))

omit [Fintype P.weylGroup] [DecidableEq P.weylGroup] [Finite ι] in
/-- Descend divisibility of invariants by cancellation in the toral algebra. -/
private theorem invariant_dvd {q d : toralInvariants k P} (h : q.val ∣ d.val) : q ∣ d := by
  obtain ⟨r, hr⟩ := h
  by_cases hq : q.val = 0
  · refine ⟨0, Subtype.ext ?_⟩
    change d.val = q.val * 0
    rw [hr, hq, zero_mul, zero_mul]
  refine ⟨⟨r, fun w => ?_⟩, Subtype.ext hr⟩
  apply mul_left_cancel₀ hq
  have H := congrArg (toralAction k P w) hr
  rw [d.property w, map_mul, q.property w, hr] at H
  exact H.symm

/-- The square of a basis orbit determinant divides a power of the full discriminant
in the invariant ring. -/
theorem toralOrbitDeterminant : ToralOrbitDeterminantStatement := by
  intro k ι X Y _ _ _ _ _ _ _ _ _ P _ _ _ b hk
  obtain ⟨e₀⟩ := toralCoverFree k ι X Y P b hk
  let e := e₀.reindex (Finite.equivFin P.weylGroup).symm
  obtain ⟨n, hn⟩ := discriminant_mem_radical P (toralWeylFree k ι X Y P b hk) e
  let q : toralInvariants k P := ⟨(orbitMatrix P e).det ^ 2, orbit_det_sq_fixed P e⟩
  refine ⟨e, q, n, rfl, invariant_dvd P ?_⟩
  exact Ideal.mem_span_singleton.mp hn

end Langlands.Ngo.DeltaCodimension
