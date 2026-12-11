import Langlands.Shimura.Coefficients.SimilitudeIdempotentTorus
import Langlands.Shimura.Unitary.SimilitudeScalarProduct
import Mathlib.Data.Finset.NoncommProd
import Mathlib.LinearAlgebra.Eigenspace.Semisimple
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.RingTheory.Adjoin.Polynomial.Basic

/-! # Spectral factorization of a complex similitude -/

noncomputable section

open Polynomial Module.End
open scoped TensorProduct Function

namespace Langlands.Shimura.AlgebraInvolution

private theorem ext_on_eigenspaces {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] {T F G : Module.End ℂ V} (hT : T.IsSemisimple)
    (h : ∀ i : T.Eigenvalues, ∀ x ∈ T.eigenspace i, F x = G x) : F = G := by
  apply sub_eq_zero.mp
  apply LinearMap.ker_eq_top.mp
  rw [eq_top_iff, ← hT.iSup_eigenspace_eq_top, iSup_le_iff]
  intro a x hx
  by_cases ha : T.HasEigenvalue a
  · exact LinearMap.mem_ker.mpr (sub_eq_zero.mpr (h ⟨a, ha⟩ x hx))
  · have hbot : T.eigenspace a = ⊥ := not_ne_iff.mp (mt hasEigenvalue_iff.mpr ha)
    rw [hbot] at hx
    have : x = 0 := by simpa using hx
    simp [this]

private theorem commute_aeval_of_commute {B : Type*} [Ring B] [Algebra ℂ B]
    {a b : B} (h : Commute a b) (p r : ℂ[X]) :
    Commute (aeval a p) (aeval b r) :=
  Algebra.commute_of_mem_adjoin_singleton_of_commute (aeval_mem_adjoin_singleton ℂ (p := r) b)
    (Algebra.commute_of_mem_adjoin_singleton_of_commute
      (aeval_mem_adjoin_singleton ℂ (p := p) a) h.symm).symm

private theorem involution_aeval {B : Type*} [Ring B] [Algebra ℂ B]
    (τ : AlgebraInvolution ℂ B) (a : B) (p : ℂ[X]) :
    τ (aeval a p) = aeval (τ a) p := by
  have hpow (n : ℕ) : τ (a ^ n) = τ a ^ n := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, τ.apply_mul, ih, pow_succ']
  induction p using Polynomial.induction_on' with
  | add p r hp hr => simp [hp, hr]
  | monomial n t =>
    simp only [aeval_monomial, τ.apply_mul, τ.apply_algebraMap, hpow]
    exact (Algebra.commutes t _).symm

private theorem commute_one_add_smul {B : Type*} [Ring B] [Algebra ℂ B]
    {P Q : B} (h : Commute P Q) (t u : ℂ) :
    Commute (1 + t • P) (1 + u • Q) :=
  (Commute.one_left _).add_left
    ((Commute.one_right _).add_right ((h.smul_left t).smul_right u))

section Normalization

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
  (σ : AlgebraInvolution R A)

/-- Multiply the square of a similitude by the inverse of its multiplier
viewed as a central scalar. -/
def multiplierOneNormalization (g : σ.similitudes) : σ.similitudes :=
  σ.scalarSimilitude (σ.multiplier g)⁻¹ * g ^ 2

@[simp] theorem multiplier_multiplierOneNormalization (g : σ.similitudes) :
    σ.multiplier (σ.multiplierOneNormalization g) = 1 := by
  rw [multiplierOneNormalization, _root_.map_mul, multiplier_scalarSimilitude, map_pow,
    inv_pow, inv_mul_cancel]

end Normalization

variable {K A : Type} [Field K] [Algebra K ℂ] [Ring A] [Algebra K A]
variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

local notation "B" => ℂ ⊗[K] A

set_option maxHeartbeats 800000 in
/-- The square of the multiplier-one normalization of a semisimple complex
similitude is a product of commuting paired idempotent points. The parameters
are the squares of the eigenvalues divided by the multiplier. -/
theorem exists_pairedIdempotentFactorization (σ : AlgebraInvolution K A)
    (φ : B →ₐ[ℂ] Module.End ℂ V) (hφ : Function.Injective φ)
    (g : (σ.baseChange ℂ).similitudes)
    (hT : (φ (g.val.1 : B)).IsSemisimple) :
    let m := (σ.baseChange ℂ).multiplier g
    let I := (φ (g.val.1 : B)).Eigenvalues
    ∃ (P : I → B) (hP : ∀ i, P i * P i = P i)
        (hPQ : ∀ i, Commute (P i) (σ.baseChange ℂ (P i))) (u : I → ℂˣ),
      (∀ i, (u i : ℂ) = (i : ℂ) ^ 2 * (m : ℂ)⁻¹) ∧
      (∀ i j, Commute ((σ.pairedIdempotentPoint (P i) (hP i) (hPQ i) (u i)) :
          (σ.baseChange ℂ).similitudes)
        (σ.pairedIdempotentPoint (P j) (hP j) (hPQ j) (u j))) ∧
      ((σ.baseChange ℂ).multiplierOneNormalization g) ^ 2 ∈
        Submonoid.closure (Set.range fun i =>
          σ.pairedIdempotentPoint (P i) (hP i) (hPQ i) (u i)) := by
  classical
  dsimp only
  let τ := σ.baseChange ℂ
  let a := τ.underlyingUnit g
  let m := τ.multiplier g
  let b := τ.multiplierOneNormalization g
  let T := φ (a : B)
  let I := T.Eigenvalues
  let s : Finset I := Finset.univ
  have ha : a * τ.units a = scalarUnits m := (τ.mem_similitudes_iff_units _).mp g.property
  have hat : Commute (a : B) (τ (a : B)) := by
    have ht : τ.units a = a⁻¹ * scalarUnits m := by
      rw [← ha, inv_mul_cancel_left]
    have hc : Commute a (τ.units a) := by
      rw [ht]
      exact (Commute.refl a).inv_right.mul_right (scalarUnits_commute m a).symm
    exact hc.map (Units.coeHom B)
  let p (i : I) := Lagrange.basis s (fun j => (j : ℂ)) i
  let P (i : I) := aeval (a : B) (p i)
  have hPx (i j : I) (x : V) (hx : x ∈ T.eigenspace j) :
      φ (P i) x = if i = j then x else 0 := by
    have hv := aeval_apply_of_mem_apply_eq_smul (p := p i) (mem_eigenspace_iff.mp hx)
    rw [aeval_algHom_apply] at hv
    change φ (P i) x = (p i).eval (j : ℂ) • x at hv
    rw [hv]
    split_ifs with h
    · subst j
      have hval : (p i).eval (i : ℂ) = 1 :=
        Lagrange.eval_basis_self (s := s) (v := fun j : I => (j : ℂ))
          Subtype.val_injective.injOn (Finset.mem_univ i)
      rw [hval, one_smul]
    · have hval : (p i).eval (j : ℂ) = 0 :=
        Lagrange.eval_basis_of_ne (s := s) (v := fun j : I => (j : ℂ)) h (Finset.mem_univ j)
      rw [hval, zero_smul]
  have hP (i : I) : P i * P i = P i := by
    apply hφ
    rw [_root_.map_mul]
    apply ext_on_eigenspaces (T := T) hT
    intro j x hx
    rcases eq_or_ne i j with rfl | hij
    · simp [Module.End.mul_apply, hPx i i x hx]
    · simp [Module.End.mul_apply, hPx i j x hx, hij]
  have hPP (i j : I) : Commute (P i) (P j) :=
    commute_aeval_of_commute (Commute.refl _) _ _
  have hPT (i j : I) : Commute (P i) (τ (P j)) := by
    change Commute (aeval (a : B) (p i)) (τ (aeval (a : B) (p j)))
    rw [involution_aeval]
    exact commute_aeval_of_commute hat _ _
  have he (i : I) : (i : ℂ) ≠ 0 := by
    obtain ⟨x, hx, hx0⟩ := (show T.HasEigenvalue (i : ℂ) from i.property).exists_hasEigenvector
    intro hi
    have hzero := mem_eigenspace_iff.mp hx
    rw [hi, zero_smul] at hzero
    have hinv := congrArg (fun y : B => φ y x) a.inv_val
    change φ ((↑a⁻¹ : B) * (a : B)) x = φ 1 x at hinv
    rw [_root_.map_mul, Module.End.mul_apply, show φ (a : B) x = 0 from hzero, map_zero,
      _root_.map_one, Module.End.one_apply] at hinv
    exact hx0 hinv.symm
  let u (i : I) := Units.mk0 ((i : ℂ) ^ 2 * (m : ℂ)⁻¹)
    (mul_ne_zero (pow_ne_zero _ (he i)) (inv_ne_zero m.ne_zero))
  let F (i : I) := idempotentUnit (P i) (hP i) (u i)
  let J := τ.inverseUnits.toMonoidHom
  let C (i : I) : τ.similitudes := σ.pairedIdempotentPoint (P i) (hP i) (hPT i i) (u i)
  have hJ (i : I) : (J (F i) : B) = 1 + ((↑(u i)⁻¹ : ℂ) - 1) • τ (P i) := by
    change τ (1 + ((↑(u i)⁻¹ : ℂ) - 1) • P i) = _
    rw [τ.apply_add, τ.apply_one, τ.apply_smul]
  have hC (i : I) : τ.underlyingUnit (C i) = F i * J (F i) := by
    apply Units.ext
    rw [Units.val_mul, hJ]
    rfl
  have hFF (i j : I) : Commute (F i) (F j) := by
    apply Units.ext
    exact (commute_one_add_smul (hPP i j) _ _).eq
  have hFJ (i j : I) : Commute (F i) (J (F j)) := by
    apply Units.ext
    simp only [Units.val_mul, hJ]
    exact (commute_one_add_smul (hPT i j) _ _).eq
  have hJJ (i j : I) : Commute (J (F i)) (J (F j)) := (hFF i j).map J
  have hCC (i j : I) : Commute (C i) (C j) := by
    apply Subtype.ext
    apply Prod.ext
    · change τ.underlyingUnit (C i * C j) = τ.underlyingUnit (C j * C i)
      simp only [_root_.map_mul, hC]
      exact ((hFF i j).mul_right (hFJ i j)).mul_left
        (((hFJ j i).symm).mul_right (hJJ i j)) |>.eq
    · exact mul_comm _ _
  have hFx (i j : I) (x : V) (hx : x ∈ T.eigenspace j) :
      φ (F i : B) x = if i = j then (u i : ℂ) • x else x := by
    change φ (1 + ((u i : ℂ) - 1) • P i) x = _
    simp only [map_add, _root_.map_one, map_smul, LinearMap.add_apply, Module.End.one_apply,
      LinearMap.smul_apply, hPx i j x hx]
    split_ifs
    · calc
        x + ((u i : ℂ) - 1) • x = (1 + ((u i : ℂ) - 1)) • x := by rw [add_smul, one_smul]
        _ = (u i : ℂ) • x := by congr 1; ring
    · simp
  have hFF' : (s : Set I).Pairwise (Commute on F) := fun i _ j _ _ => hFF i j
  let fprod := s.noncommProd F hFF'
  have hprod : fprod = τ.underlyingUnit b := by
    apply Units.ext
    apply hφ
    apply ext_on_eigenspaces (T := T) hT
    intro j x hx
    let s' := s.erase j
    have hc : (s' : Set I).Pairwise (Commute on F) := fun i _ k _ _ => hFF i k
    have hfix : φ ((s'.noncommProd F hc : Bˣ) : B) x = x := by
      refine s'.noncommProd_induction F hc (fun c : Bˣ => φ (c : B) x = x) ?_ ?_ ?_
      · intro c d hcd hdd
        rw [Units.val_mul, _root_.map_mul, Module.End.mul_apply, hdd, hcd]
      · simp
      · intro i hi
        have hij : i ≠ j := (Finset.mem_erase.mp hi).1
        simpa [hij] using hFx i j x hx
    have hsplit : F j * s'.noncommProd F hc = fprod :=
      s.mul_noncommProd_erase (Finset.mem_univ j) F hFF'
    have hb : (τ.underlyingUnit b : B) = algebraMap ℂ B ((m : ℂ)⁻¹) * (a : B) ^ 2 := by
      change (↑(τ.underlyingUnit (τ.scalarSimilitude m⁻¹ * g ^ 2)) : B) = _
      rw [_root_.map_mul, map_pow, Units.val_mul, Units.val_pow_eq_pow_val]
      change algebraMap ℂ B (↑m⁻¹ : ℂ) * (a : B) ^ 2 = _
      rw [Units.val_inv_eq_inv_val]
    have hTx := mem_eigenspace_iff.mp hx
    have hFj : φ (F j : B) x = (u j : ℂ) • x := by simpa using hFx j j x hx
    rw [← hsplit, Units.val_mul, _root_.map_mul, Module.End.mul_apply, hfix,
      hFj, hb, _root_.map_mul, map_pow, Module.End.mul_apply,
      φ.commutes, Module.algebraMap_end_apply, pow_two, Module.End.mul_apply]
    change (↑(u j) : ℂ) • x = (m : ℂ)⁻¹ • T (T x)
    rw [hTx, map_smul, hTx, smul_smul, smul_smul]
    change ((j : ℂ) ^ 2 * (m : ℂ)⁻¹) • x = _
    rw [pow_two, mul_comm ((j : ℂ) * (j : ℂ)), mul_assoc]
  have hbm : τ.multiplier b = 1 := τ.multiplier_multiplierOneNormalization g
  have hJb : J (τ.underlyingUnit b) = τ.underlyingUnit b := by
    change τ.units (τ.underlyingUnit b)⁻¹ = τ.underlyingUnit b
    rw [τ.units_inv, inv_eq_iff_mul_eq_one, mul_eq_one_comm]
    have hb := (τ.mem_similitudes_iff_units _).mp b.property
    change τ.underlyingUnit b * τ.units (τ.underlyingUnit b) =
      scalarUnits (τ.multiplier b) at hb
    simpa [hbm] using hb
  have hCC' : (s : Set I).Pairwise (Commute on C) := fun i _ j _ _ => hCC i j
  have hpaired : s.noncommProd C hCC' = b ^ 2 := by
    apply Subtype.ext
    apply Prod.ext
    · change τ.underlyingUnit (s.noncommProd C hCC') = τ.underlyingUnit (b ^ 2)
      rw [Finset.map_noncommProd, map_pow]
      have hcongr := Finset.noncommProd_congr (s₁ := s) (s₂ := s) rfl
        (fun i _ => hC i) (fun i _ j _ _ => (hCC i j).map τ.underlyingUnit)
      rw [hcongr]
      change s.noncommProd (F * (J ∘ F)) _ = _
      rw [Finset.noncommProd_mul_distrib F (J ∘ F) hFF'
        (fun i _ j _ _ => hJJ i j) (fun i _ j _ _ => (hFJ j i).symm)]
      have hmap : s.noncommProd (J ∘ F) (fun i _ j _ _ => hJJ i j) = J fprod :=
        (Finset.map_noncommProd s F hFF' J).symm
      rw [hmap]
      change fprod * J fprod = τ.underlyingUnit b ^ 2
      rw [hprod, hJb, pow_two]
    · change τ.multiplier (s.noncommProd C hCC') = τ.multiplier (b ^ 2)
      rw [map_pow, hbm, one_pow, Finset.map_noncommProd]
      exact s.noncommProd_induction _ _ (· = 1)
        (fun a b ha hb => by rw [ha, hb, mul_one]) rfl (fun _ _ => rfl)
  refine ⟨P, hP, fun i => hPT i i, u, fun _ => rfl, hCC, ?_⟩
  change b ^ 2 ∈ Submonoid.closure (Set.range C)
  rw [← hpaired]
  exact s.noncommProd_induction C hCC' (· ∈ Submonoid.closure (Set.range C))
    (fun _ _ => mul_mem) (one_mem _) (fun i _ => Submonoid.subset_closure ⟨i, rfl⟩)

end Langlands.Shimura.AlgebraInvolution
