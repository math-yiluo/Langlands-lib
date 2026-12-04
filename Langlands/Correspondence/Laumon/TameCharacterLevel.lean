import Langlands.Correspondence.Laumon.EndWildInertiaBaseChange
import Langlands.Correspondence.Laumon.EndConstantsGalois
import Langlands.Correspondence.Laumon.TameCoverSurjectivity
import Langlands.Correspondence.Laumon.TameInertiaProof
import Langlands.Correspondence.Laumon.TameRootsTopology
import Langlands.FieldTheory.FiniteFieldLangKernel

/-!
# A tame arithmetic character factors through the roots of order `|k| - 1`

In the tame inverse limit, the kernel of projection at a prime-to-characteristic index
consists of powers by that index. Conjugation by arithmetic Frobenius is the `|k|` power
map there, so a character of the whole arithmetic group kills the kernel of projection
at `|k| - 1`.
-/

noncomputable section

set_option quotPrecheck false

universe u v

open Topology ValuativeRel
open Langlands.LocalGalois.SepClosed (absoluteInertia)
open Langlands.Ramification.Local (localWildInertia)

namespace Langlands.Henniart.Laumon

namespace TameRoots

variable {F : Type*} [Field F] {p : ℕ}

private theorem unitComponent_natPow (z : TameRoots F p) (m : ℕ) (n : TameIndex p) :
    (z ^ m).unitComponent n = z.unitComponent n ^ m := by
  unfold unitComponent
  rw [show (Subtype.val (p := fun y => y ∈ tameRootsSubgroup F p) (z ^ m)) =
      (Subtype.val (p := fun y => y ∈ tameRootsSubgroup F p) z) ^ m from
    SubgroupClass.coe_pow (H := tameRootsSubgroup F p) z m, Pi.pow_apply]

/-- A family with trivial component at `n` is an `n`-th power. The component at `m` of
an `n`-th root is taken from the component at `m * n` of the original family. -/
theorem exists_pow_eq_of_unitComponent_eq_one (hp : p.Prime)
    {z : TameRoots F p} (n : TameIndex p) (hn : z.unitComponent n = 1) :
    ∃ w : TameRoots F p, w ^ n.val = z := by
  let j (m : TameIndex p) : TameIndex p :=
    ⟨m.val * n.val, Nat.mul_pos m.2.1 n.2.1, fun h =>
      (hp.dvd_mul.mp h).elim m.2.2 n.2.2⟩
  let w (m : TameIndex p) := z.unitComponent (j m)
  have hw : w ∈ tameRootsSubgroup F p := by
    change (∀ m : TameIndex p, w m ^ m.val = 1) ∧
      ∀ a b : TameIndex p, a.val ∣ b.val → w b ^ (b.val / a.val) = w a
    constructor
    · intro m
      have h := z.unitComponent_compat n (j m) (dvd_mul_left n.val m.val)
      change w m ^ (m.val * n.val / n.val) = z.unitComponent n at h
      rwa [Nat.mul_div_cancel _ n.2.1, hn] at h
    · intro a b hab
      have h := z.unitComponent_compat (j a) (j b) (mul_dvd_mul_right hab n.val)
      change w b ^ (b.val * n.val / (a.val * n.val)) = w a at h
      rwa [Nat.mul_div_mul_right _ _ n.2.1] at h
  let w' : TameRoots F p := ⟨w, hw⟩
  refine ⟨w', TameRoots.ext fun m => ?_⟩
  rw [unitComponent_natPow]
  have h := z.unitComponent_compat m (j m) (dvd_mul_right m.val n.val)
  change w m ^ (m.val * n.val / m.val) = z.unitComponent m at h
  rwa [Nat.mul_div_cancel_left _ m.2.1] at h

end TameRoots

attribute [local instance] Langlands.LocalField.Laurent.valuativeRel

local notation "K[" k "]" => LaurentSeries k
local notation "Ω[" k "]" => SeparableClosure (LaurentSeries k)
local notation "G[" k "]" => Gal(endGenericClosure k/endField k)
local notation "I[" k "]" => (endUnramifiedField k).fixingSubgroup
local notation "t[" k "]" => algebraMap (endField k) (endGenericClosure k)
  ((endUniformizer k FourierEnd.zero : endRing k) : endField k)

variable (k : Type u) [Field k] [Fintype k]

/-- The tame index at the order of the multiplicative group of the constant field. -/
def tameCharacterIndex : TameIndex (ringChar k) :=
  ⟨Nat.card k - 1, by
    rw [Nat.card_eq_fintype_card]
    exact Nat.sub_pos_of_lt Fintype.one_lt_card, by
    rw [← CharP.cast_eq_zero_iff k (ringChar k), Nat.card_eq_fintype_card,
      Nat.cast_sub Fintype.card_pos, FiniteField.cast_card_eq_zero, zero_sub]
    exact neg_ne_zero.mpr (by simp)⟩

/-- A character of the arithmetic Galois group that kills wild inertia also kills the inertia
elements fixing a `(|k| - 1)`-st root of the uniformizer. -/
def TameEndCharacterLevelStatement : Prop :=
  ∀ (k : Type u) [Field k] [Fintype k] (E : Type v) [CommGroup E]
    (χ : G[k] →* E), (∀ g ∈ endWildInertia k, χ g = 1) →
    ∀ (ϖ : endGenericClosure k), ϖ ^ (tameCharacterIndex k).val = t[k] →
    ∀ σ ∈ I[k], σ ϖ = ϖ → χ σ = 1

set_option maxHeartbeats 800000 in
/-- Conjugation by Frobenius gives the `(|k| - 1)` power relation on the restriction of the
character to tame inertia. The kernel of the root action consists of these powers. -/
theorem tameEndCharacterLevel : TameEndCharacterLevelStatement.{u, v} := by
  intro k _ _ E _ χ hχ ϖ hϖ σ hσ hfix
  let n := tameCharacterIndex k
  obtain ⟨θ, hroot, hconj⟩ := (localTameInertiaQuotient k).1
  let I := absoluteInertia K[k] Ω[k]
  let W := (localWildInertia K[k] Ω[k]).subgroupOf I
  let ρ := χ.comp ((completionRestriction k).comp I.subtype)
  have hW : W ≤ ρ.ker := by
    intro a ha
    change χ (completionRestriction k a) = 1
    apply hχ
    rw [← localWildInertia_map_completionRestriction]
    exact Subgroup.mem_map_of_mem (completionRestriction k) (Subgroup.mem_subgroupOf.mp ha)
  let lamQ := QuotientGroup.lift W ρ hW
  let lamT := lamQ.comp θ.symm.toMulEquiv.toMonoidHom
  have hlam (a : I) : lamT (θ (QuotientGroup.mk a)) = χ (completionRestriction k a) := by
    change lamQ (θ.symm (θ (QuotientGroup.mk a))) = _
    rw [θ.symm_apply_apply]
    rfl
  obtain ⟨F, hF⟩ := exists_endGeometricFrobenius k
  obtain ⟨g, rfl⟩ := (henselianCompletionGalois k).surjective F
  have hFr (x : endConstants k) :
      completionRestriction k g⁻¹ (x : endGenericClosure k) =
        (x : endGenericClosure k) ^ Nat.card k := by
    have h := congrArg (completionRestriction k g⁻¹) (hF x x.2)
    rw [map_pow, map_inv, ← AlgEquiv.mul_apply, inv_mul_cancel, AlgEquiv.one_apply] at h
    rw [map_inv]
    exact h.symm
  have hpow (z : TameRoots (endConstants k) (ringChar k)) : (lamT z) ^ n.val = 1 := by
    obtain ⟨b, rfl⟩ := θ.surjective z
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective b
    let b : I := ⟨g⁻¹ * a * (g⁻¹)⁻¹, (inferInstance : I.Normal).conj_mem _ a.2 g⁻¹⟩
    have hb : θ (QuotientGroup.mk b) = θ (QuotientGroup.mk a) ^ Nat.card k := by
      apply TameRoots.ext
      intro m
      rw [TameRoots.unitComponent_natPow]
      apply Units.ext
      apply Subtype.ext
      simp only [Units.val_pow_eq_pow_val, SubmonoidClass.coe_pow, TameRoots.unitComponent_coe]
      exact (hconj g⁻¹ a b rfl m).trans (hFr ((θ (QuotientGroup.mk a)).component m))
    have he := congrArg lamT hb
    rw [map_pow, hlam, hlam] at he
    change χ (completionRestriction k (g⁻¹ * a * (g⁻¹)⁻¹)) = _ at he
    have hc : χ (completionRestriction k (g⁻¹ * a * (g⁻¹)⁻¹)) =
        χ (completionRestriction k a) := by
      simp only [map_mul, map_inv, inv_inv]
      rw [mul_comm _ (χ (completionRestriction k a)), mul_assoc, inv_mul_cancel, mul_one]
    rw [hc] at he
    rw [← Nat.sub_add_cancel (Nat.card_pos (α := k))] at he
    change χ (completionRestriction k a) = χ (completionRestriction k a) ^ (n.val + 1) at he
    rw [pow_succ'] at he
    rw [hlam]
    exact (mul_left_cancel ((mul_one _).trans he)).symm
  rw [← (henselianCompletionRamification k).1] at hσ
  obtain ⟨a, ha, rfl⟩ := Subgroup.mem_map.mp hσ
  let b : I := ⟨a, ha⟩
  have hϖ₀ : ϖ ≠ 0 := by
    intro h
    rw [h, zero_pow n.2.1.ne'] at hϖ
    exact endUniformizer_image_ne_zero k hϖ.symm
  have hmul := (hroot b n ϖ hϖ).symm.trans (hfix.trans (one_mul _).symm)
  have h1 : (θ (QuotientGroup.mk b)).unitComponent n = 1 :=
    Units.ext (Subtype.ext (mul_right_cancel₀ hϖ₀ hmul))
  obtain ⟨z, hz⟩ := TameRoots.exists_pow_eq_of_unitComponent_eq_one
    (CharP.char_is_prime k (ringChar k)) n h1
  change χ (completionRestriction k b) = 1
  rw [← hlam b, ← hz, map_pow, hpow]

section Kummer

variable (ϖ : endGenericClosure k) (hϖ : ϖ ^ (tameCharacterIndex k).val = t[k])

include hϖ

local notation "c[" k "]" => (endConstants k).subtype.comp (endConstantsHom k)

private theorem tameCharacterRoot_ne_zero : ϖ ≠ 0 := by
  intro h
  rw [h, zero_pow (tameCharacterIndex k).2.1.ne'] at hϖ
  exact endUniformizer_image_ne_zero k hϖ.symm

private theorem exists_endRootMultiplier (σ : G[k]) :
    ∃ a : kˣ, σ ϖ = c[k] (a : k) * ϖ := by
  have h₀ := tameCharacterRoot_ne_zero k ϖ hϖ
  have hσ : σ ϖ ^ (tameCharacterIndex k).val = t[k] := by
    rw [← map_pow, hϖ, AlgEquiv.commutes]
  let a := σ ϖ / ϖ
  have ha : a ^ (tameCharacterIndex k).val = 1 := by
    dsimp only [a]
    rw [div_pow, hσ, ← hϖ, div_self (pow_ne_zero _ h₀)]
  have hq : a ^ Nat.card k = a := by
    have hcard : Nat.card k = (tameCharacterIndex k).val + 1 :=
      (Nat.sub_add_cancel (Nat.card_pos (α := k))).symm
    rw [hcard, pow_succ, ha, one_mul]
  obtain ⟨x, hx⟩ := (Langlands.FieldTheory.pow_card_eq_self_iff c[k] a).mp hq
  have hx₀ : x ≠ 0 := by
    intro h
    rw [h, map_zero] at hx
    exact div_ne_zero ((map_ne_zero σ).mpr h₀) h₀ hx.symm
  exact ⟨Units.mk0 x hx₀, by
    change σ ϖ = c[k] x * ϖ
    rw [hx, div_mul_cancel₀ _ h₀]⟩

/-- The Galois group acts on a `(|k|-1)`-st root of the uniformizer by a unique constant
unit of `k`. This homomorphism assigns that unit to each element. -/
def endRootMultiplier : G[k] →* kˣ where
  toFun σ := (exists_endRootMultiplier k ϖ hϖ σ).choose
  map_one' := by
    apply Units.ext
    apply c[k].injective
    apply mul_right_cancel₀ (tameCharacterRoot_ne_zero k ϖ hϖ)
    simpa only [Units.val_one, map_one, one_mul, AlgEquiv.one_apply] using
      (exists_endRootMultiplier k ϖ hϖ 1).choose_spec.symm
  map_mul' σ τ := by
    let m (g : G[k]) := (exists_endRootMultiplier k ϖ hϖ g).choose
    have hm (g : G[k]) : g ϖ = c[k] (m g : k) * ϖ :=
      (exists_endRootMultiplier k ϖ hϖ g).choose_spec
    have hc : σ (c[k] (m τ : k)) = c[k] (m τ : k) :=
      σ.commutes ((endRing k).subtype (endConstantHom k (m τ)))
    apply Units.ext
    apply c[k].injective
    apply mul_right_cancel₀ (tameCharacterRoot_ne_zero k ϖ hϖ)
    calc
      c[k] (m (σ * τ) : k) * ϖ = (σ * τ) ϖ := (hm _).symm
      _ = σ (τ ϖ) := rfl
      _ = c[k] ((m σ : k) * (m τ : k)) * ϖ := by
        rw [hm τ, map_mul, hc, hm σ, map_mul, ← mul_assoc, mul_comm (c[k] (m τ))]

/-- The multiplier acts by multiplication on the chosen root. -/
theorem endRootMultiplier_apply (σ : G[k]) :
    σ ϖ = c[k] (endRootMultiplier k ϖ hϖ σ : k) * ϖ :=
  (exists_endRootMultiplier k ϖ hϖ σ).choose_spec

/-- The kernel of the root multiplier is the open stabilizer of the chosen root. -/
theorem isOpen_ker_endRootMultiplier : IsOpen ((endRootMultiplier k ϖ hϖ).ker : Set G[k]) := by
  have : Algebra.IsIntegral (endField k) (endGenericClosure k) := by
    set_option synthInstance.maxHeartbeats 200000 in infer_instance
  have hO := stabilizer_isOpen_of_isIntegral (K := endField k) ϖ
  convert hO using 1
  ext σ
  rw [SetLike.mem_coe, MonoidHom.mem_ker, SetLike.mem_coe, MulAction.mem_stabilizer_iff,
    AlgEquiv.smul_def, endRootMultiplier_apply k ϖ hϖ]
  constructor
  · intro hm
    rw [hm, Units.val_one, map_one, one_mul]
  · intro hm
    apply Units.ext
    apply c[k].injective
    apply mul_right_cancel₀ (tameCharacterRoot_ne_zero k ϖ hϖ)
    simpa only [Units.val_one, map_one, one_mul] using hm

/-- The Kummer multiplier restricted to the inertia group. -/
abbrev endInertiaRootMultiplier : I[k] →* kˣ :=
  (endRootMultiplier k ϖ hϖ).comp I[k].subtype

/-- The multiplier acts by multiplication on the chosen root. -/
theorem endInertiaRootMultiplier_apply (σ : I[k]) :
    (σ : G[k]) ϖ = c[k] (endInertiaRootMultiplier k ϖ hϖ σ : k) * ϖ :=
  endRootMultiplier_apply k ϖ hϖ σ

/-- All constant units occur in the inertia action on the root. -/
theorem endInertiaRootMultiplier_surjective :
    Function.Surjective (endInertiaRootMultiplier k ϖ hϖ) := by
  intro a
  have hpow : (c[k] (a : k) * ϖ) ^ (tameCharacterIndex k).val = t[k] := by
    rw [mul_pow, ← map_pow, hϖ]
    have ha : (a : k) ^ (tameCharacterIndex k).val = 1 := by
      change (a : k) ^ (Nat.card k - 1) = 1
      rw [Nat.card_eq_fintype_card]
      exact FiniteField.pow_card_sub_one_eq_one _ a.ne_zero
    rw [ha, map_one, one_mul]
  obtain ⟨σ, hσ, hs⟩ :=
    endUniformizer_roots_conjugate k (tameCharacterIndex k).2.1.ne' hϖ hpow
  refine ⟨⟨σ, hσ⟩, Units.ext (c[k].injective ?_)⟩
  exact mul_right_cancel₀ (tameCharacterRoot_ne_zero k ϖ hϖ)
    ((endInertiaRootMultiplier_apply k ϖ hϖ ⟨σ, hσ⟩).symm.trans hs)

set_option maxHeartbeats 600000 in
/-- The inertia restriction of a tame arithmetic character is a character of the
constant units composed with the multiplier on the root. -/
theorem exists_endTameCharacter_factor {E : Type v} [CommGroup E] (χ : G[k] →* E)
    (hχ : ∀ g ∈ endWildInertia k, χ g = 1) :
    ∃ χ₀ : kˣ →* E, χ₀.comp (endInertiaRootMultiplier k ϖ hϖ) = χ.comp I[k].subtype := by
  let m := endInertiaRootMultiplier k ϖ hϖ
  let ρ := χ.comp I[k].subtype
  have hk : m.ker ≤ ρ.ker := by
    intro σ hσ
    change m σ = 1 at hσ
    have he := endInertiaRootMultiplier_apply k ϖ hϖ σ
    change (σ : G[k]) ϖ = c[k] (m σ : k) * ϖ at he
    rw [hσ, Units.val_one, map_one, one_mul] at he
    exact tameEndCharacterLevel k E χ hχ ϖ hϖ σ σ.2 he
  let hs := endInertiaRootMultiplier_surjective k ϖ hϖ
  exact ⟨m.liftOfSurjective hs ⟨ρ, hk⟩, MonoidHom.ext fun σ =>
    m.liftOfRightInverse_comp_apply _ (Function.rightInverse_surjInv hs) ⟨ρ, hk⟩ σ⟩

end Kummer

attribute [local instance] endConstantsAlgebra isSepClosure_endConstants

/-- A continuous tame character is a character of the constant units applied to the
root multiplier, times a continuous character of the Galois group of the constants. -/
def TameEndCharacterDecompositionStatement : Prop :=
  ∀ (k : Type u) [Field k] [Fintype k] (E : Type v) [CommGroup E] [TopologicalSpace E]
    [IsTopologicalGroup E] (χ : G[k] →* E), Continuous χ →
    (∀ g ∈ endWildInertia k, χ g = 1) →
    ∃ (ϖ : endGenericClosure k) (hϖ : ϖ ^ (tameCharacterIndex k).val = t[k])
      (χ₀ : kˣ →* E) (ξ : Gal(endConstants k/k) →* E), Continuous ξ ∧
      ∀ σ, χ σ = χ₀ (endRootMultiplier k ϖ hϖ σ) * ξ (constantsGalois k σ)

set_option maxHeartbeats 800000 in
/-- Dividing by the character defined by the root multiplier gives a continuous
character trivial on inertia. It descends through the restriction to the constants. -/
theorem tameEndCharacterDecomposition : TameEndCharacterDecompositionStatement.{u, v} := by
  intro k _ _ E _ _ _ χ hχ hW
  let n := tameCharacterIndex k
  obtain ⟨ϖ, hϖ⟩ := exists_endUniformizer_root k n.2.1 n.2.2
  obtain ⟨χ₀, hχ₀⟩ := exists_endTameCharacter_factor k ϖ hϖ χ hW
  let m := endRootMultiplier k ϖ hϖ
  let lamK := χ₀.comp m
  have hK : Continuous lamK := by
    refine ((IsLocallyConstant.iff_eventually_eq lamK).mpr fun g => ?_).continuous
    have hg : g ∈ (fun a => g⁻¹ * a) ⁻¹' (m.ker : Set G[k]) := by
      change g⁻¹ * g ∈ m.ker
      rw [inv_mul_cancel]
      exact m.ker.one_mem
    filter_upwards [((isOpen_ker_endRootMultiplier k ϖ hϖ).preimage
      (continuous_const_mul g⁻¹)).mem_nhds hg] with a ha
    have he : m (g⁻¹ * a) = 1 := ha
    rw [map_mul, map_inv, inv_mul_eq_one] at he
    exact congrArg χ₀ he.symm
  let π := constantsGalois k
  let ρ := χ * lamK⁻¹
  have hk : π.ker ≤ ρ.ker := by
    intro σ hσ
    let a : I[k] := ⟨σ, (constantsGalois_eq_one_iff σ).mp hσ⟩
    have he : χ₀ (m σ) = χ σ := DFunLike.congr_fun hχ₀ a
    change χ σ * (χ₀ (m σ))⁻¹ = 1
    rw [he, mul_inv_cancel]
  let hs := constantsGalois_surjective (k := k)
  let ξ := π.liftOfSurjective hs ⟨ρ, hk⟩
  have hξ (σ : G[k]) : ξ (π σ) = ρ σ :=
    π.liftOfRightInverse_comp_apply _ (Function.rightInverse_surjInv hs) ⟨ρ, hk⟩ σ
  have : T2Space Gal(endConstants k/k) := t2Space_constantsGalois k
  have hπ := IsQuotientMap.of_surjective_continuous hs (continuous_constantsGalois (k := k))
  have hρ : Continuous ρ := hχ.mul hK.inv
  have hξc : Continuous (⇑ξ ∘ ⇑(constantsGalois k)) := by
    have he : (⇑ξ ∘ ⇑(constantsGalois k)) = ⇑ρ := funext hξ
    rw [he]
    exact hρ
  refine ⟨ϖ, hϖ, χ₀, ξ, hπ.continuous_iff.mpr hξc, fun σ => ?_⟩
  rw [hξ]
  change χ σ = χ₀ (m σ) * (χ σ * (χ₀ (m σ))⁻¹)
  rw [mul_left_comm, mul_inv_cancel, mul_one]

end Langlands.Henniart.Laumon
