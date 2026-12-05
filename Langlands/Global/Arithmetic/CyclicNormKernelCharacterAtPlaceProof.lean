import Langlands.Global.Arithmetic.CyclicNormKernelCharacterAtPlaceStatement
import Langlands.Global.Arithmetic.CyclicNormKernelCharacterProof
import Langlands.Global.Arithmetic.CyclicFiniteLocalNormKernel
import Langlands.Global.AdelicFunctoriality.UniquePlaceTensor
import Mathlib.Data.ZMod.Units
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-! # A norm-kernel Hecke character with a prescribed component at a place: proof

This module proves `CyclicNormKernelCharacterAtPlaceStatement` (Henniart–Herb 1995, §8.2). The
required character is a power `η₀ ^ i`, with `i` prime to `[E : F]`, of a fixed Hecke character
`η₀` whose kernel is the idele-class norm image. See the paired Markdown.
-/

noncomputable section

universe uF uE

set_option autoImplicit false

namespace Langlands.Global.HeckeCharacter

open AdelicFunctoriality
open scoped TensorProduct FiniteExtension

/-- Two complex characters of a group with the same kernel, the first of exponent dividing
`n > 0`, differ by a power with exponent prime to `n`: `κ = ψ ^ i` with `i` prime to `n`. -/
theorem exists_coprime_pow_eq_of_ker_eq {G : Type*} [Group G] (ψ κ : G →* ℂˣ) {n : ℕ}
    (hn : 0 < n) (hpow : ∀ x, ψ x ^ n = 1) (hker : ψ.ker = κ.ker) :
    ∃ i : ℕ, i.Coprime n ∧ ∀ x, κ x = ψ x ^ i := by
  have : NeZero n := ⟨hn.ne'⟩
  -- The image of `ψ` lies in the `n`-th roots of unity, so it is finite and cyclic.
  have hle : ψ.range ≤ rootsOfUnity n ℂ := by
    rintro _ ⟨x, rfl⟩
    exact (mem_rootsOfUnity n _).mpr (hpow x)
  have : Finite ψ.range := Finite.of_injective _ (Subgroup.inclusion_injective hle)
  obtain ⟨⟨_, g, rfl⟩, hg⟩ := IsCyclic.exists_generator (α := ψ.range)
  -- `κ g` and `ψ g` have the same order `k`, a divisor of `n`.
  have hord : orderOf (κ g) = orderOf (ψ g) := by
    rw [orderOf_eq_orderOf_iff]
    intro j
    rw [← map_pow, ← map_pow, ← MonoidHom.mem_ker, ← MonoidHom.mem_ker, hker]
  have hkn : orderOf (ψ g) ∣ n := orderOf_dvd_of_pow_eq_one (hpow g)
  have hk0 : 0 < orderOf (ψ g) := Nat.pos_of_dvd_of_pos hkn hn
  have : NeZero (orderOf (ψ g)) := ⟨hk0.ne'⟩
  have hprim : IsPrimitiveRoot (ψ g) (orderOf (ψ g)) := IsPrimitiveRoot.orderOf _
  -- So `κ g = (ψ g) ^ i₀` with `i₀` prime to `k`.
  have hκk : κ g ∈ rootsOfUnity (orderOf (ψ g)) ℂ := by
    rw [mem_rootsOfUnity, ← hord]
    exact pow_orderOf_eq_one _
  obtain ⟨i₀, -, hi₀⟩ := hprim.eq_pow_of_mem_rootsOfUnity hκk
  have hcop₀ : i₀.Coprime (orderOf (ψ g)) := by
    rw [← hprim.pow_iff_coprime hk0, hi₀, ← hord]
    exact IsPrimitiveRoot.orderOf _
  -- Every value of `ψ` is a power of `ψ g`; hence `κ = ψ ^ i₀` and `ψ x ^ k = 1`.
  have hvalue : ∀ x, ∃ m : ℤ, ψ g ^ m = ψ x := by
    intro x
    obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp (hg ⟨ψ x, x, rfl⟩)
    exact ⟨m, congrArg Subtype.val hm⟩
  have hκψ : ∀ x, κ x = ψ x ^ i₀ := by
    intro x
    obtain ⟨m, hm⟩ := hvalue x
    have hx : x * (g ^ m)⁻¹ ∈ κ.ker := by
      rw [← hker, MonoidHom.mem_ker, map_mul, map_inv, map_zpow, hm, mul_inv_cancel]
    rw [MonoidHom.mem_ker, map_mul, map_inv, map_zpow, mul_inv_eq_one] at hx
    rw [hx, ← hi₀, ← hm, ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, mul_comm]
  have hψk : ∀ x, orderOf (ψ x) ∣ orderOf (ψ g) := by
    intro x
    obtain ⟨m, hm⟩ := hvalue x
    apply orderOf_dvd_of_pow_eq_one
    rw [← hm, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast,
      pow_orderOf_eq_one, one_zpow]
  -- Lift `i₀` to an exponent prime to `n` with the same residue modulo `k`.
  obtain ⟨u, hu⟩ := ZMod.unitsMap_surjective hkn (ZMod.unitOfCoprime i₀ hcop₀)
  have hmod : (u : ZMod n).val ≡ i₀ [MOD orderOf (ψ g)] := by
    rw [← ZMod.natCast_eq_natCast_iff, ← ZMod.cast_eq_val]
    have h := congrArg (fun a : (ZMod (orderOf (ψ g)))ˣ => (a : ZMod (orderOf (ψ g)))) hu
    simpa only [ZMod.unitsMap_val, ZMod.coe_unitOfCoprime] using h
  refine ⟨(u : ZMod n).val, ZMod.val_coe_unit_coprime u, fun x => ?_⟩
  rw [hκψ x]
  exact pow_eq_pow_iff_modEq.mpr ((hmod.symm).of_dvd (hψk x))

/-- **Henniart–Herb 1995, §8.2.** At a finite place `v` with a single place of the cyclic
extension `E` above it, a character of `F_vˣ` with kernel the local norm group is the component
at `v` of a Hecke character of `F` with kernel the idele-class norm image. -/
theorem cyclicNormKernelCharacterAtPlace :
    CyclicNormKernelCharacterAtPlaceStatement.{uF, uE} := by
  intro F E _ _ _ _ _ _ _ v hv κ hκ
  let w : FinitePlacesAbove E v := placeAbove E v
  have hw : ∀ w' : FinitePlacesAbove E v, w' = w := fun w' => hv w' w
  -- The norm group of `F_v ⊗_F E` is the norm group of the completion `E_w`.
  let e := BaseChange.uniquePlaceTensorEquiv w hw
  have hnorm : (Units.map (Algebra.norm (v.adicCompletion F) :
        (v.adicCompletion F ⊗[F] E) →* v.adicCompletion F)).range =
      (FiniteExtension.localUnitNorm v w.1).toMonoidHom.range := by
    ext a
    constructor
    · rintro ⟨y, rfl⟩
      refine ⟨Units.map (e : v.adicCompletion F ⊗[F] E →* w.1.adicCompletion E) y,
        Units.ext ?_⟩
      exact Algebra.norm_eq_of_algEquiv e (y : v.adicCompletion F ⊗[F] E)
    · rintro ⟨z, rfl⟩
      refine ⟨Units.map (e.symm : w.1.adicCompletion E →* v.adicCompletion F ⊗[F] E) z,
        Units.ext ?_⟩
      exact Algebra.norm_eq_of_algEquiv e.symm (z : w.1.adicCompletion E)
  -- A fixed character `η₀` with kernel the idele-class norm image, of order `[E : F]`.
  obtain ⟨⟨η₀, hη₀⟩, hall⟩ := cyclicNormKernelCharacter F E
  have hn : 0 < Module.finrank F E := Module.finrank_pos
  have hpowη : ∀ y, η₀ y ^ Module.finrank F E = 1 := by
    intro y
    have h : η₀ ^ Module.finrank F E = 1 := by
      rw [← (hall η₀ hη₀).1]
      exact pow_orderOf_eq_one η₀
    have hy := DFunLike.congr_fun h y
    simpa only [ContinuousMonoidHom.pow_apply, ContinuousMonoidHom.one_toFun] using hy
  -- Its component at `v` has the same kernel as `κ`.
  have hker : (η₀.finiteComponent v).toMonoidHom.ker = κ.ker := by
    rw [finiteComponent_ker_eq_localNorm v w.1 hη₀, hκ, hnorm]
  obtain ⟨i, hi, hκi⟩ := exists_coprime_pow_eq_of_ker_eq (η₀.finiteComponent v).toMonoidHom κ
    hn (fun x => hpowη _) hker
  refine ⟨η₀ ^ i, fun y => ?_, fun x => ?_⟩
  · rw [ContinuousMonoidHom.pow_apply, ← hη₀ y]
    constructor
    · intro h
      exact (pow_eq_one_iff_of_coprime hi).mp ⟨h, hpowη y⟩
    · intro h
      rw [h, one_pow]
  · rw [hκi x]
    exact ContinuousMonoidHom.pow_apply η₀ i (finiteClassInclusion F v x)

end Langlands.Global.HeckeCharacter
