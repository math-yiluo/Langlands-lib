import Langlands.Stabilization.Descent.CoveringUnramifiedCount
import Langlands.Weil.ProfiniteIntegerLiftingProof
import Mathlib.Topology.Algebra.Group.SubmonoidClosure
import Mathlib.GroupTheory.Index

/-! # Proof of the unramified count for covering measures -/

noncomputable section

namespace Langlands.Stabilization.Descent

open Langlands.Weil Langlands.Endoscopy.StableOrbit Langlands.Endoscopy.TwistedConjugacy

namespace UnramifiedCount

private abbrev Γ := ProfiniteIntegers
private def φ : Γ := frobenius (Multiplicative.ofAdd 1)

private lemma dense : DenseRange (fun n : ℕ => φ ^ n) := by
  apply denseRange_zpow_iff_pow.mp
  have hd : Dense (Set.range (frobenius : Degree → Γ)) :=
    ProfiniteGrp.ProfiniteCompletion.denseRange (G := GrpCat.of Degree)
  refine hd.mono ?_
  rintro _ ⟨d, rfl⟩
  refine ⟨d.toAdd, ?_⟩
  change frobenius (Multiplicative.ofAdd 1) ^ d.toAdd = frobenius d
  rw [← map_zpow]
  apply congrArg frobenius
  apply Multiplicative.toAdd.injective
  simp [toAdd_zpow]

private lemma ext_lc {A : Type*} {f g : Γ → A}
    (hf : IsLocallyConstant f) (hg : IsLocallyConstant g)
    (h : ∀ n : ℕ, f (φ ^ n) = g (φ ^ n)) : f = g := by
  let : TopologicalSpace A := ⊥
  have : DiscreteTopology A := ⟨rfl⟩
  exact dense.equalizer hf.continuous hg.continuous (funext h)

variable {Ξ : Type*} [CommGroup Ξ] [MulDistribMulAction Γ Ξ]

private def diff (Ξ : Type*) [CommGroup Ξ] [MulDistribMulAction Γ Ξ] : Ξ →* Ξ where
  toFun a := a⁻¹ * φ • a
  map_one' := by simp
  map_mul' a b := by rw [mul_inv, smul_mul']; ac_rfl

private lemma fixed (hl : ∀ a : Ξ, IsLocallyConstant (fun g : Γ => g • a)) :
    unramifiedFixed Ξ = (diff Ξ).ker := by
  ext a
  change (∀ g : Γ, g • a = a) ↔ a⁻¹ * φ • a = 1
  rw [inv_mul_eq_one]
  refine ⟨fun h => (h φ).symm, fun ha => ?_⟩
  have e : (fun g : Γ => g • a) = (fun _ => a) := by
    apply ext_lc (hl a) (IsLocallyConstant.const a)
    intro n
    change φ ^ n • a = a
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, mul_smul, ← ha, ih]
  exact congr_fun e

/-- Extend the action of one generator by an arbitrary permutation of a finite set. -/
private lemma extend_perm {A : Type*} [Finite A] (p : Equiv.Perm A) :
    ∃ F : Γ →* Equiv.Perm A, IsLocallyConstant F ∧ F φ = p := by
  let : TopologicalSpace (Equiv.Perm A) := ⊥
  have : DiscreteTopology (Equiv.Perm A) := ⟨rfl⟩
  have : NonarchimedeanGroup (Equiv.Perm A) := by
    refine { is_nonarchimedean := ?_ }
    intro U hU
    refine ⟨⟨⊥, isOpen_discrete _⟩, ?_⟩
    intro x hx
    change x = 1 at hx
    exact hx.symm ▸ mem_of_mem_nhds hU
  obtain ⟨F, h, _⟩ := profiniteIntegerLifting (Equiv.Perm A) (zpowersHom _ p)
  refine ⟨F.toMonoidHom, (IsLocallyConstant.iff_continuous _).mpr F.continuous, ?_⟩
  change F (frobenius (Multiplicative.ofAdd 1)) = p
  have e := DFunLike.congr_fun h (Multiplicative.ofAdd 1)
  change F (frobenius (Multiplicative.ofAdd 1)) = p ^ (1 : ℤ) at e
  simpa using e

/-- Every value on Frobenius occurs. Extend the affine permutation and evaluate at one. -/
private lemma cocycle_exists [Finite Ξ]
    (hl : ∀ a : Ξ, IsLocallyConstant (fun g : Γ => g • a)) (a : Ξ) :
    ∃ z : Cocycle Γ Ξ, IsLocallyConstant z.val ∧ z.val φ = a := by
  let p := (MulAction.toPerm φ : Equiv.Perm Ξ).trans (Equiv.mulLeft a)
  obtain ⟨F, hf, hφ⟩ := extend_perm p
  have hc (x : Ξ) : IsLocallyConstant (fun g => F g x) := hf.comp (fun e => e x)
  have h (g : Γ) (x : Ξ) : F g x = F g 1 * g • x := by
    suffices e : (fun s => F s x) = (fun s => F s 1 * s • x) from congr_fun e g
    apply ext_lc (hc x) ((hc 1).mul (hl x))
    intro n
    change F (φ ^ n) x = F (φ ^ n) 1 * φ ^ n • x
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', map_mul, hφ, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
      change a * φ • (F (φ ^ n) x) = (a * φ • (F (φ ^ n) 1)) * (φ * φ ^ n) • x
      rw [ih, smul_mul', mul_smul, mul_assoc]
  refine ⟨⟨fun g => F g 1, fun g t => ?_⟩, hc 1, ?_⟩
  · change F (g * t) 1 = F g 1 * g • F t 1
    rw [map_mul, Equiv.Perm.mul_apply]
    exact h g (F t 1)
  · change F φ 1 = a
    rw [hφ]
    change a * φ • (1 : Ξ) = a
    simp

private def value : H1 Γ Ξ → Ξ ⧸ (diff Ξ).range :=
  Quotient.lift (fun z : Cocycle Γ Ξ => QuotientGroup.mk (z.val φ)) (by
    rintro z t ⟨a, ha⟩
    apply QuotientGroup.eq.mpr
    refine ⟨a, ?_⟩
    change a⁻¹ * φ • a = (z.val φ)⁻¹ * t.val φ
    rw [ha, mul_comm a⁻¹ (z.val φ), mul_assoc, inv_mul_cancel_left])

private lemma at_one (z : Cocycle Γ Ξ) : z.val 1 = 1 := by
  have e := z.property 1 1
  simpa using e.symm

private lemma determine (hl : ∀ a : Ξ, IsLocallyConstant (fun g : Γ => g • a))
    (z t : Cocycle Γ Ξ) (hz : IsLocallyConstant z.val) (ht : IsLocallyConstant t.val)
    (a : Ξ) (ha : t.val φ = a⁻¹ * z.val φ * φ • a) :
    ∀ g : Γ, t.val g = a⁻¹ * z.val g * g • a := by
  have e : t.val = (fun g => a⁻¹ * z.val g * g • a) := by
    apply ext_lc ht ((hz.comp (fun x => a⁻¹ * x)).mul (hl a))
    intro n
    change t.val (φ ^ n) = a⁻¹ * z.val (φ ^ n) * φ ^ n • a
    induction n with
    | zero => simp [at_one]
    | succ n ih =>
      rw [pow_succ, t.property, z.property, ih, ha, smul_mul', smul_mul', smul_inv', mul_smul]
      group
  exact congr_fun e

private lemma value_bijective [Finite Ξ]
    (hl : ∀ a : Ξ, IsLocallyConstant (fun g : Γ => g • a)) :
    Function.Bijective (fun c : LocallyConstantH1 Γ Ξ => value c.val) := by
  constructor
  · rintro ⟨_, z, hz, rfl⟩ ⟨_, t, ht, rfl⟩ h
    change (↑(z.val φ) : Ξ ⧸ (diff Ξ).range) = ↑(t.val φ) at h
    obtain ⟨a, ha⟩ := QuotientGroup.eq.mp h
    apply Subtype.ext
    refine Quotient.sound ⟨a, determine hl z t hz ht a ?_⟩
    change a⁻¹ * φ • a = (z.val φ)⁻¹ * t.val φ at ha
    rw [mul_comm a⁻¹ (z.val φ), mul_assoc, ha, mul_inv_cancel_left]
  · intro x
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective x
    obtain ⟨z, hz, h⟩ := cocycle_exists hl a
    refine ⟨⟨Quotient.mk _ z, z, hz, rfl⟩, ?_⟩
    exact congrArg (QuotientGroup.mk (s := (diff Ξ).range)) h

private lemma four_terms {A Y Z H : Type*} [Group A] [Group Y] [Group Z] [Group H]
    (i : A →* Y) (q : Y →* Z) (δ : Z →* H)
    (hi : Function.Injective i) (hq : i.range = q.ker) (hd : q.range = δ.ker)
    (hs : Function.Surjective δ) (he : Nat.card A = Nat.card H) :
    Nat.card Y = Nat.card Z := by
  have e : Nat.card i.range = Nat.card A := by
    simpa [i.ker_eq_bot hi] using Subgroup.card_ker_mul_card_range i
  rw [← Subgroup.card_ker_mul_card_range q, ← hq, e, hd, he, mul_comm,
    Subgroup.card_ker_mul_card_of_surjective hs]

end UnramifiedCount

open UnramifiedCount

/-- The count of finite group factors in MW VII.4.2(ii). -/
theorem coveringUnramifiedCount.{u, v, w} : CoveringUnramifiedCountStatement.{u, v, w} := by
  intro Ξ _ _ _ hl
  let e := Equiv.ofBijective _ (value_bijective hl)
  have he : Nat.card (unramifiedFixed Ξ) = Nat.card (LocallyConstantH1 Γ Ξ) := by
    rw [fixed hl, Nat.card_congr e]
    apply Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := (diff Ξ).range))
    rw [Subgroup.card_ker_mul_card_range, ← Subgroup.card_eq_card_quotient_mul_card_subgroup]
  refine ⟨Finite.of_injective e e.injective, he, ?_⟩
  intro Y Z _ _ _ _ i q δ hi hq hd hs
  exact four_terms i q δ hi hq hd hs he

end Langlands.Stabilization.Descent
