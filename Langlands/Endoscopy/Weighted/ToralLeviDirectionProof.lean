import Langlands.Endoscopy.Weighted.ToralLeviDirection
import Mathlib.RingTheory.Localization.Integer
import Mathlib.GroupTheory.Coset.Card

/-! # Integral directions detecting the roots vanishing on a toral vector: proof -/

noncomputable section

namespace Langlands.Endoscopy.Weighted

namespace ToralLeviDirection

open Module

universe i x y u

variable {ι : Type i} {X : Type x} {Y : Type y} [AddCommGroup X] [AddCommGroup Y]

/-- For finitely many nonzero vectors of `X`, some element of `Y` pairs nontrivially with
all of them. -/
theorem exists_pairing_ne_zero [Module.Free ℤ Y] [Module.Finite ℤ Y]
    (p : X →ₗ[ℤ] Y →ₗ[ℤ] ℤ) [p.IsPerfPair] {S : Type*} [Finite S] (v : S → X)
    (hv : ∀ s, v s ≠ 0) : ∃ ν : Y, ∀ s, p (v s) ν ≠ 0 := by
  let J := Module.Free.ChooseBasisIndex ℤ Y
  let b : Basis J ℤ Y := Module.Free.chooseBasis ℤ Y
  have : Fintype J := inferInstance
  let f : S → Dual ℚ (J → ℚ) := fun s =>
    ∑ j, ((p (v s) (b j) : ℤ) : ℚ) • LinearMap.proj j
  have hf (s : S) (c : J → ℚ) : f s c = ∑ j, ((p (v s) (b j) : ℤ) : ℚ) * c j := by
    simp [f]
  have hex (s : S) : ∃ c, f s c ≠ 0 := by
    by_contra! h
    apply hv s
    apply p.toPerfPair.injective
    rw [map_zero]
    apply b.ext
    intro j
    have h1 := h (Pi.single j 1)
    rw [hf] at h1
    simp only [Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true] at h1
    rw [LinearMap.toPerfPair_apply, LinearMap.zero_apply]
    exact_mod_cast h1
  obtain ⟨c, hc⟩ := Module.Dual.exists_forall_ne_zero_of_forall_exists f hex
  obtain ⟨m, hm⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors ℤ)
    (Finset.univ : Finset J) c
  choose e he using fun j => hm j (Finset.mem_univ j)
  refine ⟨∑ j, e j • b j, fun s => ?_⟩
  have hm0 : ((m : ℤ) : ℚ) ≠ 0 := by
    exact_mod_cast nonZeroDivisors.coe_ne_zero m
  intro h0
  apply hc s
  have key : ((p (v s) (∑ j, e j • b j) : ℤ) : ℚ) = ((m : ℤ) : ℚ) * f s c := by
    rw [hf, Finset.mul_sum, map_sum]
    push_cast
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_zsmul, smul_eq_mul]
    push_cast
    have hj : ((e j : ℤ) : ℚ) = ((m : ℤ) : ℚ) * c j := by
      have := he j
      rw [algebraMap_int_eq, eq_intCast] at this
      rw [this, zsmul_eq_mul]
    rw [hj]
    ring
  rw [h0, Int.cast_zero] at key
  exact (mul_eq_zero.mp key.symm).resolve_left hm0

variable (P : RootDatum ι X Y) {K : Type u} [Field K]

/-- The Weyl elements fixing an additive toral evaluation. -/
def fixing (Z : X →ₗ[ℤ] K) : Subgroup P.weylGroup where
  carrier := {w | ∀ χ : X, Z (w • χ) = Z χ}
  one_mem' := fun χ => by rw [one_smul]
  mul_mem' := fun {w u} hw hu χ => by rw [mul_smul, hw, hu]
  inv_mem' := fun {w} hw χ => by
    have := hw (w⁻¹ • χ)
    rw [smul_inv_smul] at this
    exact this.symm

end ToralLeviDirection

open ToralLeviDirection

universe i x y u

/-- **The vanishing roots of a toral evaluation are cut out by an invariant cocharacter.**
With `A` the Weyl elements fixing `Z` and `N = ∑_{w ∈ A} w` on `X`, the sum `N` kills each
vanishing root (its reflection lies in `A`) and is nonzero on each other root, since
`Z (N α) = |A| Z α` and `|A|` divides the invertible Weyl order. A cocharacter `ν₀` pairing
nontrivially with the vectors `N α` gives `ν` with `⟨χ, ν⟩ = ⟨N χ, ν₀⟩`. -/
theorem toralLeviDirection : ToralLeviDirectionStatement.{i,x,y,u} := by
  intro ι _ X Y _ _ _ _ _ _ P _ K _ hW Z
  have hWfin : Finite P.weylGroup := by
    have h0 : Nat.card P.weylGroup ≠ 0 := by
      intro h
      rw [h, Nat.cast_zero] at hW
      exact not_isUnit_zero hW
    exact (Nat.card_ne_zero.mp h0).2
  let A := fixing P Z
  have : Fintype A := Fintype.ofFinite A
  -- the orbit sum over `A`
  let N : X →ₗ[ℤ] X := ∑ w : A, (RootPairing.Equiv.weightHom P ((w : P.weylGroup) : P.Aut)).toLinearMap
  have hN (χ : X) : N χ = ∑ w : A, (w : P.weylGroup) • χ := by
    rw [LinearMap.sum_apply]
    rfl
  have hNfix (u : P.weylGroup) (hu : u ∈ A) (χ : X) : N (u • χ) = N χ := by
    rw [hN, hN]
    simp_rw [← mul_smul]
    exact Fintype.sum_equiv (Equiv.mulRight (⟨u, hu⟩ : A)) _ _ (fun w => rfl)
  -- vanishing roots are killed
  have hkill (a : ι) (ha : Z (P.root a) = 0) : N (P.root a) = 0 := by
    have hs : RootPairing.weylGroup.ofIdx P a ∈ A := by
      intro χ
      rw [RootPairing.weylGroup.ofIdx_smul, RootPairing.Equiv.reflection_smul,
        RootPairing.reflection_apply, map_sub, map_zsmul, ha, smul_zero, sub_zero]
    have h1 := hNfix _ hs (P.root a)
    rw [RootPairing.weylGroup.ofIdx_smul, RootPairing.Equiv.reflection_smul,
      RootPairing.reflection_apply_self, map_neg] at h1
    have h2 : (2 : ℤ) • N (P.root a) = 0 := by
      rw [two_smul]
      nth_rewrite 1 [← h1]
      exact neg_add_cancel _
    exact (smul_eq_zero.mp h2).resolve_left (by norm_num)
  -- the order of `A` is invertible
  have hA : ((Fintype.card A : ℕ) : K) ≠ 0 := by
    obtain ⟨m, hm⟩ := Subgroup.card_subgroup_dvd_card A
    rw [hm, Nat.cast_mul] at hW
    rw [← Nat.card_eq_fintype_card]
    exact (isUnit_of_mul_isUnit_left hW).ne_zero
  -- other roots are not killed
  have hlive (a : ι) (ha : Z (P.root a) ≠ 0) : N (P.root a) ≠ 0 := by
    intro h0
    have h1 : Z (N (P.root a)) = (Fintype.card A : K) * Z (P.root a) := by
      rw [hN, map_sum]
      simp_rw [show ∀ w : A, Z ((w : P.weylGroup) • P.root a) = Z (P.root a) from
        fun w => w.property (P.root a)]
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [h0, map_zero] at h1
    exact mul_ne_zero hA ha h1.symm
  -- a cocharacter pairing nontrivially with the live orbit sums
  let S := {a : ι // Z (P.root a) ≠ 0}
  obtain ⟨ν₀, hν₀⟩ := exists_pairing_ne_zero P.toLinearMap (S := S)
    (fun a => N (P.root a.val)) (fun a => hlive a.val a.property)
  let f : X →ₗ[ℤ] ℤ := (P.toLinearMap.flip ν₀).comp N
  let ν : Y := P.toLinearMap.flip.toPerfPair.symm f
  have hν (χ : X) : P.toLinearMap χ ν = P.toLinearMap (N χ) ν₀ := by
    simp [ν, f]
  refine ⟨ν, fun a => ?_, fun w hw χ => ?_⟩
  · rw [hν]
    constructor
    · intro h
      by_contra ha
      exact hν₀ ⟨a, ha⟩ h
    · intro ha
      rw [hkill a ha, map_zero, LinearMap.zero_apply]
  · rw [hν, hν, hNfix w hw]

end Langlands.Endoscopy.Weighted
