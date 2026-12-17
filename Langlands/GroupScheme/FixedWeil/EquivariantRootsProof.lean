import Langlands.GroupScheme.FixedWeil.EquivariantRoots
import Langlands.GroupScheme.StabilizerImageDichotomy
import Mathlib.Dynamics.Newton

/-! # Lifting branch roots by Newton's method -/

noncomputable section
universe u v

open scoped Classical
open Multiplicative

namespace Langlands.GroupScheme.FixedWeil

variable {K C : Type u} [Field K] [CommRing C] [Algebra K C]

/-- Interpolation on the closed points, with no reducedness requirement. -/
private theorem interpolateValues [Fintype (C →ₐ[K] K)] (d : (C →ₐ[K] K) → K) :
    ∃ a : C, ∀ q : C →ₐ[K] K, q a = d q := by
  have sep (q r : C →ₐ[K] K) : ∃ z, q z = 1 ∧ (r ≠ q → r z = 0) := by
    by_cases h : r = q
    · exact ⟨1, map_one q, fun h' => (h' h).elim⟩
    obtain ⟨x, hx⟩ : ∃ x, q x ≠ r x := not_forall.mp fun e => h (AlgHom.ext e).symm
    refine ⟨(x - algebraMap K C (r x)) * algebraMap K C (q x - r x)⁻¹, ?_, ?_⟩
    · simp [sub_ne_zero.mpr hx]
    · simp
  choose z hq hz using sep
  refine ⟨∑ q, algebraMap K C (d q) * ∏ r, z q r, fun q => ?_⟩
  rw [map_sum, Finset.sum_eq_single q]
  · simp [map_prod, hq]
  · intro r _ hr
    rw [map_mul, map_prod, Finset.prod_eq_zero (Finset.mem_univ q) (hz r q (Ne.symm hr)), mul_zero]
  · simp

variable [IsAlgClosed K] [Module.Finite K C]

open Polynomial in
private theorem uniqueRoot [Finite (C →ₐ[K] K)] {n : ℕ} (hn : (n : K) ≠ 0)
    (t : Cˣ) (d : (C →ₐ[K] K) → K) (hd : ∀ q, d q ^ n = q t) :
    ∃! z : Cˣ, z ^ n = t ∧ ∀ q : C →ₐ[K] K, q z = d q := by
  let _ := Fintype.ofFinite (C →ₐ[K] K)
  obtain ⟨a, ha⟩ := interpolateValues d
  have hnil : IsNilpotent (a ^ n - (t : C)) := by
    apply StabilizerImageDichotomy.isNilpotent_of_forall_algHom (k := K)
    intro q
    rw [map_sub, map_pow, ha, hd, sub_self]
  have hn' : n ≠ 0 := fun h => hn (by rw [h, Nat.cast_zero])
  have hu : IsUnit a := by
    apply (isUnit_pow_iff hn').mp
    simpa only [add_comm (t : C), sub_add_cancel] using hnil.isUnit_add_left_of_commute t.isUnit (Commute.all _ _)
  let P : C[X] := X ^ n - Polynomial.C (t : C)
  have he (x : C) : aeval x P = x ^ n - (t : C) := by simp [P]
  have hder : IsUnit (aeval a (derivative P)) := by
    have hnu : IsUnit (n : C) := by simpa using (isUnit_iff_ne_zero.mpr hn).map (algebraMap K C)
    simpa [P, derivative_X_pow] using hnu.mul (hu.pow (n - 1))
  obtain ⟨z, ⟨hz, hez⟩, huniq⟩ := existsUnique_nilpotent_sub_and_aeval_eq_zero
    ((he a).symm ▸ hnil : IsNilpotent (aeval a P)) hder
  rw [he, sub_eq_zero] at hez
  have hzu : IsUnit z := (isUnit_pow_iff hn').mp (hez.symm ▸ t.isUnit)
  refine ⟨hzu.unit, ⟨Units.ext hez, ?_⟩, ?_⟩
  · intro q
    have h := (hz.map q).eq_zero
    rw [map_sub, ha, sub_eq_zero] at h
    exact h.symm
  · rintro y ⟨hy, hy'⟩
    apply Units.ext
    apply huniq
    constructor
    · apply StabilizerImageDichotomy.isNilpotent_of_forall_algHom (k := K)
      intro q
      rw [map_sub, ha, hy', sub_self]
    · rw [he, sub_eq_zero]
      exact congrArg Units.val hy

/-- Prescribing the value along the orbit determines every residue of a root.
Uniqueness for each lattice element forces both multiplicativity and equivariance. -/
theorem equivariantRoots : EquivariantRootsStatement.{u,v} := by
  intro K C X _ _ _ _ _ _ W _ _ ρ τ p ht n hn Q χ hQ hχ hr
  have : Finite (C →ₐ[K] K) := Finite.of_surjective (fun w => p.comp (ρ w)) (by
    intro q
    obtain ⟨w, hw⟩ := ht q
    exact ⟨w, (AlgHom.ext hw).symm⟩)
  have hact (g f : W) (x : X) : τ (g * f) x = τ g (τ f x) := by rw [map_mul]; rfl
  have hρ (g f : W) (z : C) : ρ (g * f) z = ρ g (ρ f z) := by rw [map_mul]; rfl
  have hind (g f : W) (hgf : ∀ z, p (ρ g z) = p (ρ f z)) (x : X) :
      χ (ofAdd (τ g x)) = χ (ofAdd (τ f x)) := by
    have hfix (z) : p (ρ (g * f⁻¹) z) = p z := by
      rw [hρ, hgf, ← hρ, mul_inv_cancel, map_one]
      rfl
    simpa only [← hact, inv_mul_cancel_right] using hχ _ hfix (τ f x)
  choose s hs using ht
  have lift (x : X) :
      ∃! z : Cˣ, z ^ n = Q (ofAdd x) ∧ ∀ w, p (ρ w z) = χ (ofAdd (τ w x)) := by
    let d := fun q => (χ (ofAdd (τ (s q) x)) : K)
    have hd (q : C →ₐ[K] K) : d q ^ n = q (Q (ofAdd x)) := by
      unfold d
      rw [hr, hQ, ← hs]
    obtain ⟨z, ⟨hz, hv⟩, hu⟩ := uniqueRoot hn _ d hd
    refine ⟨z, ⟨hz, fun w => ?_⟩, ?_⟩
    · exact (hv (p.comp (ρ w))).trans
        (congrArg Units.val (hind _ w (fun a => (hs (p.comp (ρ w)) a).symm) x))
    · rintro y ⟨hy, hy'⟩
      exact hu y ⟨hy, fun q => (hs q _).trans (hy' _)⟩
  choose z hz hu using lift
  let T : Multiplicative X →* Cˣ := {
    toFun := fun a => z a.toAdd
    map_one' := by
      symm
      apply hu
      constructor
      · simp
      · intro w
        simp
    map_mul' := by
      intro a b
      symm
      apply hu
      constructor
      · rw [mul_pow, (hz _).1, (hz _).1, toAdd_mul, ofAdd_add, map_mul]
      · intro w
        rw [Units.val_mul, map_mul, map_mul, (hz _).2, (hz _).2, toAdd_mul,
          map_add, ofAdd_add, map_mul, Units.val_mul] }
  refine ⟨T, ⟨MonoidHom.ext (fun x => (hz x.toAdd).1), ?_, ?_⟩, ?_⟩
  · intro w x
    symm
    apply congrArg Units.val (show Units.map (ρ w).toMonoidHom (z x) = z (τ w x) from ?_)
    apply hu
    constructor
    · rw [← map_pow, (hz _).1]
      exact Units.ext (hQ w x).symm
    · intro g
      change p (ρ g (ρ w (z x))) = _
      rw [← hρ, (hz _).2, hact]
  · intro x
    have h := (hz x.toAdd).2 1
    rw [map_one, map_one] at h
    exact h
  · rintro T' ⟨hpow, heq, hp⟩
    apply MonoidHom.ext
    intro x
    apply hu
    refine ⟨DFunLike.congr_fun hpow x, ?_⟩
    intro w
    exact (congrArg p (heq w x.toAdd).symm).trans (hp _)

end Langlands.GroupScheme.FixedWeil
