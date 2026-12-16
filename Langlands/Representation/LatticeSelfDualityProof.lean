import Langlands.Representation.LatticeSelfDuality
import Mathlib.LinearAlgebra.Dual.BaseChange
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FreeModule.Finite.Quotient
import Mathlib.LinearAlgebra.FreeModule.ModN
import Mathlib.LinearAlgebra.TensorProduct.Lift
import Mathlib.RingTheory.Flat.Basic
import Mathlib.Algebra.Field.ZMod

/-! # Invariant perfect pairings after scalar extension of a lattice -/

set_option autoImplicit false

open TensorProduct Function

noncomputable section
namespace Langlands.Representation
namespace LatticeSelfDuality

variable {k : Type*} [Field k] {G : Type*} [Group G]
  {X Y : Type*} [AddCommGroup X] [AddCommGroup Y]

private theorem lift_mod (p : ℕ) (z : ZMod p ⊗[ℤ] X) :
    ∃ x : X, (1 : ZMod p) ⊗ₜ[ℤ] x = z := by
  induction z using TensorProduct.inductionOn with
  | tmul a x =>
    obtain ⟨n, rfl⟩ := ZMod.intCast_surjective a
    exact ⟨n • x, by rw [← smul_tmul, zsmul_eq_mul, mul_one]⟩
  | add x y hx hy =>
    obtain ⟨x, rfl⟩ := hx
    obtain ⟨y, rfl⟩ := hy
    exact ⟨x + y, tmul_add _ _ _⟩

private theorem zero_mod (p : ℕ) (x : X) (h : (1 : ZMod p) ⊗ₜ[ℤ] x = 0) :
    ∃ u : X, (p : ℤ) • u = x := by
  let q : X →ₗ[ℤ] ModN X p := (LinearMap.range (LinearMap.lsmul ℤ X p)).mkQ
  have hq : q x = 0 := by
    rw [← LinearMap.liftBaseChange_one_tmul (ZMod p) q, h, map_zero]
  simp only [q, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hq
  exact hq

/-- When `f` is injective and `f ∘ r` is multiplication by `p`, the kernel of the
reduction of `f` is the image of the reduction of `r`. -/
private theorem exact_mod (p : ℕ) (f : X →ₗ[ℤ] Y) (r : Y →ₗ[ℤ] X) (hf : Injective f)
    (hr : ∀ y, f (r y) = (p : ℤ) • y) :
    Exact (r.baseChange (ZMod p)) (f.baseChange (ZMod p)) := by
  intro z
  constructor
  · obtain ⟨x, rfl⟩ := lift_mod p z
    rw [LinearMap.baseChange_tmul]
    intro hx
    obtain ⟨y, hy⟩ := zero_mod p _ hx
    exact ⟨1 ⊗ₜ[ℤ] y, by rw [LinearMap.baseChange_tmul, hf ((hr y).trans hy)]⟩
  · rintro ⟨w, rfl⟩
    obtain ⟨y, rfl⟩ := lift_mod p w
    rw [LinearMap.baseChange_tmul, LinearMap.baseChange_tmul, hr, ← smul_tmul]
    simp

private theorem exact_field (k : Type*) [Field k] (p : ℕ) [Fact p.Prime] [CharP k p]
    (f : X →ₗ[ℤ] Y) (r : Y →ₗ[ℤ] X) (hf : Injective f)
    (hr : ∀ y, f (r y) = (p : ℤ) • y) :
    Exact (r.baseChange k) (f.baseChange k) := by
  let := (ZMod.castHom (dvd_refl p) k).toAlgebra
  have he : Exact ((r.baseChange (ZMod p)).baseChange k)
      ((f.baseChange (ZMod p)).baseChange k) :=
    Module.Flat.lTensor_exact k (exact_mod p f r hf hr)
  rw [LinearMap.baseChange_baseChange, LinearMap.baseChange_baseChange,
    LinearEquiv.postcomp_exact_iff_exact, ← LinearMap.comp_assoc,
    LinearEquiv.precomp_exact_iff_exact, LinearEquiv.conj_symm_exact_iff_exact] at he
  exact he

section Averaging

variable {V W : Type*} [AddCommGroup V] [AddCommGroup W] [Module k V] [Module k W]

private theorem generalized_inverse (r : W →ₗ[k] V) :
    ∃ s : V →ₗ[k] W, ∀ y, r (s (r y)) = r y := by
  obtain ⟨u, hu⟩ := r.rangeRestrict.exists_rightInverse_of_surjective r.range_rangeRestrict
  obtain ⟨s, hs⟩ := u.exists_extend
  refine ⟨s, fun y => ?_⟩
  have hsy : s (r y) = u (r.rangeRestrict y) := LinearMap.congr_fun hs (r.rangeRestrict y)
  rw [hsy]
  exact congrArg Subtype.val (LinearMap.congr_fun hu (r.rangeRestrict y))

private theorem equivariant_inverse [Fintype G] (hG : (Fintype.card G : k) ≠ 0)
    (ρ : G →* Module.End k V) (σ : G →* Module.End k W)
    (r : W →ₗ[k] V) (hr : ∀ g y, r (σ g y) = ρ g (r y)) :
    ∃ s : V →ₗ[k] W, (∀ y, r (s (r y)) = r y) ∧ ∀ g x, s (ρ g x) = σ g (s x) := by
  obtain ⟨u, hu⟩ := generalized_inverse r
  let t : G → V →ₗ[k] W := fun g => σ g⁻¹ ∘ₗ u ∘ₗ ρ g
  refine ⟨(Fintype.card G : k)⁻¹ • ∑ g, t g, ?_, ?_⟩
  · intro y
    have ht : ∀ g, r (t g (r y)) = r y := by
      intro g
      simp only [t, LinearMap.comp_apply, hr g⁻¹, ← hr g, hu]
      rw [hr, ← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]
    rw [LinearMap.smul_apply, LinearMap.sum_apply, map_smul, map_sum]
    simp only [ht, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul k,
      inv_smul_smul₀ hG]
  · intro g x
    simp only [LinearMap.smul_apply, LinearMap.sum_apply, map_smul, map_sum]
    congr 1
    refine Fintype.sum_equiv (Equiv.mulRight g) _ _ fun a => ?_
    change σ a⁻¹ (u (ρ a (ρ g x))) = σ g (σ (a * g)⁻¹ (u (ρ (a * g) x)))
    rw [← Module.End.mul_apply, ← map_mul, ← Module.End.mul_apply, ← map_mul,
      mul_inv_rev, mul_inv_cancel_left]

/-- The term `s ∘ r ∘ s` carries the kernel of `f` into a complement of the kernel
of `r`. Together with `f` it gives an equivariant injection. -/
private theorem inject_of_exact [Fintype G] (hG : (Fintype.card G : k) ≠ 0)
    (ρ : G →* Module.End k V) (σ : G →* Module.End k W)
    (f : V →ₗ[k] W) (r : W →ₗ[k] V)
    (hf : ∀ g x, f (ρ g x) = σ g (f x)) (hr : ∀ g y, r (σ g y) = ρ g (r y))
    (he : Exact r f) (hz : ∀ x, r (f x) = 0) :
    ∃ t : V →ₗ[k] W, Injective t ∧ ∀ g x, t (ρ g x) = σ g (t x) := by
  obtain ⟨s, hs, hgs⟩ := equivariant_inverse hG ρ σ r hr
  refine ⟨f + s ∘ₗ r ∘ₗ s, ?_, ?_⟩
  · refine (injective_iff_map_eq_zero _).mpr fun x hx => ?_
    change f x + s (r (s x)) = 0 at hx
    have h := congrArg r hx
    rw [map_add, hz, hs, zero_add, map_zero] at h
    rw [h, map_zero, add_zero] at hx
    obtain ⟨y, rfl⟩ := (he x).mp hx
    exact (hs y).symm.trans h
  · intro g x
    simp only [LinearMap.add_apply, LinearMap.comp_apply, hf, hgs, hr, map_add]

end Averaging

private def action (k : Type*) [Field k] (ρ : G →* Module.End ℤ X) :
    G →* Module.End k (k ⊗[ℤ] X) where
  toFun g := (ρ g).baseChange k
  map_one' := by rw [map_one]; ext; simp
  map_mul' g h := by rw [map_mul]; ext; simp

private theorem equivariant_baseChange (k : Type*) [Field k]
    (ρ : G →* Module.End ℤ X) (σ : G →* Module.End ℤ Y)
    (f : X →ₗ[ℤ] Y) (hf : ∀ g x, f (ρ g x) = σ g (f x)) (g : G) (x : k ⊗[ℤ] X) :
    f.baseChange k (action k ρ g x) = action k σ g (f.baseChange k x) := by
  induction x using TensorProduct.inductionOn with
  | tmul a x => simp [action, hf]
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]

private theorem inverse_multiple (f : X →ₗ[ℤ] Y) (hf : Injective f) (n : ℕ)
    (hn : ∀ y, (n : ℤ) • y ∈ LinearMap.range f) :
    ∃ r : Y →ₗ[ℤ] X, (∀ y, f (r y) = (n : ℤ) • y) ∧ ∀ x, r (f x) = (n : ℤ) • x := by
  let e := LinearEquiv.ofInjective f hf
  let d := (LinearMap.lsmul ℤ Y (n : ℤ)).codRestrict (LinearMap.range f) hn
  let r := e.symm.toLinearMap.comp d
  have hr : ∀ y, f (r y) = (n : ℤ) • y := fun y =>
    congrArg Subtype.val (e.apply_symm_apply (d y))
  exact ⟨r, hr, fun x => hf (by rw [hr, map_smul])⟩

private theorem comp_multiple (k : Type*) [Field k] (f : X →ₗ[ℤ] Y) (r : Y →ₗ[ℤ] X)
    (n : ℕ) (hr : ∀ x, r (f x) = (n : ℤ) • x) (z : k ⊗[ℤ] X) :
    r.baseChange k (f.baseChange k z) = (n : k) • z := by
  induction z using TensorProduct.inductionOn with
  | tmul a x =>
    rw [LinearMap.baseChange_tmul, LinearMap.baseChange_tmul, hr, ← smul_tmul,
      zsmul_eq_mul, Int.cast_natCast, ← smul_eq_mul, smul_tmul']
  | add x y hx hy => rw [map_add, map_add, hx, hy, smul_add]

private theorem prime_step [Fintype G] (hG : (Fintype.card G : k) ≠ 0)
    (p : ℕ) [Fact p.Prime] [CharP k p]
    (ρ : G →* Module.End ℤ X) (σ : G →* Module.End ℤ Y)
    (f : X →ₗ[ℤ] Y) (hf : Injective f) (he : ∀ g x, f (ρ g x) = σ g (f x))
    (hp : ∀ y, (p : ℤ) • y ∈ LinearMap.range f) :
    ∃ t : k ⊗[ℤ] X →ₗ[k] k ⊗[ℤ] Y, Injective t ∧
      ∀ g x, t (action k ρ g x) = action k σ g (t x) := by
  obtain ⟨r, hr, hr'⟩ := inverse_multiple f hf p hp
  have her : ∀ g y, r (σ g y) = ρ g (r y) := by
    intro g y
    apply hf
    rw [hr, he, hr, map_smul]
  refine inject_of_exact hG _ _ _ _ (equivariant_baseChange k ρ σ f he)
    (equivariant_baseChange k σ ρ r her) (exact_field k p f r hf hr) ?_
  intro x
  rw [comp_multiple k f r p hr', CharP.cast_eq_zero k p, zero_smul]

private def restrictAction (σ : G →* Module.End ℤ Y) (L : Submodule ℤ Y)
    (hL : ∀ g y, y ∈ L → σ g y ∈ L) : G →* Module.End ℤ L where
  toFun g := (σ g).restrict (hL g)
  map_one' := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    change σ 1 x.val = x.val
    rw [map_one, Module.End.one_apply]
  map_mul' g h := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    change σ (g * h) x.val = σ g (σ h x.val)
    rw [map_mul, Module.End.mul_apply]

/-- Compare lattices by induction on a positive annihilator of the quotient. -/
private theorem compare [Fintype G] (hG : (Fintype.card G : k) ≠ 0)
    (ρ : G →* Module.End ℤ X) (σ : G →* Module.End ℤ Y)
    (f : X →ₗ[ℤ] Y) (hf : Injective f) (he : ∀ g x, f (ρ g x) = σ g (f x))
    (n : ℕ) (hn : 0 < n) (hd : ∀ y, (n : ℤ) • y ∈ LinearMap.range f) :
    ∃ t : k ⊗[ℤ] X →ₗ[k] k ⊗[ℤ] Y, Injective t ∧
      ∀ g x, t (action k ρ g x) = action k σ g (t x) := by
  induction n using Nat.strong_induction_on generalizing Y with
  | h n ih =>
    by_cases hc : (n : k) = 0
    · obtain ⟨m, rfl⟩ := (ringChar.spec k n).mp hc
      let p := ringChar k
      have hpos : 0 < p := Nat.pos_of_mul_pos_right hn
      have : NeZero p := ⟨hpos.ne'⟩
      have hprime : Fact p.Prime := CharP.char_is_prime_of_pos k p
      have hm := Nat.pos_of_mul_pos_left hn
      have hlt : m < p * m := by
        simpa only [one_mul] using (Nat.mul_lt_mul_right hm).mpr hprime.out.one_lt
      let L := (LinearMap.range f).comap (LinearMap.lsmul ℤ Y (m : ℤ))
      have hL : ∀ g y, y ∈ L → σ g y ∈ L := by
        intro g y hy
        obtain ⟨x, hx⟩ : ∃ x, f x = (m : ℤ) • y := hy
        refine ⟨ρ g x, ?_⟩
        change f (ρ g x) = (m : ℤ) • σ g y
        rw [he, hx, map_smul]
      let τ := restrictAction σ L hL
      have hsub : ∀ x, f x ∈ L := fun x => ⟨(m : ℤ) • x, map_smul f _ _⟩
      let f' := f.codRestrict L hsub
      have hd' : ∀ y : L, (m : ℤ) • y ∈ LinearMap.range f' := by
        intro y
        obtain ⟨x, hx⟩ : ∃ x, f x = (m : ℤ) • y.val := y.property
        exact ⟨x, Subtype.ext hx⟩
      have hp : ∀ y, (p : ℤ) • y ∈ LinearMap.range L.subtype := by
        intro y
        suffices hy : (p : ℤ) • y ∈ L from ⟨⟨_, hy⟩, rfl⟩
        change (m : ℤ) • (p : ℤ) • y ∈ LinearMap.range f
        rw [← mul_smul, mul_comm, ← Nat.cast_mul]
        exact hd y
      obtain ⟨u, hu, hue⟩ := ih m hlt τ f' (hf.codRestrict _)
        (fun g x => Subtype.ext (he g x)) hm hd'
      obtain ⟨v, hv, hve⟩ := prime_step hG p τ σ L.subtype L.subtype_injective (fun _ _ => rfl) hp
      refine ⟨v ∘ₗ u, hv.comp hu, fun g x => ?_⟩
      rw [LinearMap.comp_apply, hue, hve, LinearMap.comp_apply]
    · obtain ⟨r, _, hr⟩ := inverse_multiple f hf n hd
      refine ⟨f.baseChange k, ?_, equivariant_baseChange k ρ σ f he⟩
      refine (injective_iff_map_eq_zero _).mpr fun x hx => ?_
      have h := comp_multiple k f r n hr x
      rw [hx, map_zero] at h
      exact (smul_eq_zero.mp h.symm).resolve_left hc

private def dualAction (ρ : G →* Module.End ℤ X) : G →* Module.End ℤ (Module.Dual ℤ X) where
  toFun g := (ρ g⁻¹).dualMap
  map_one' := by ext; simp
  map_mul' g h := by ext; simp [mul_inv_rev]

variable [Module.Free ℤ X] [Module.Finite ℤ X]

/-- Sum the translates of the coordinate dot product and use the identity term
for injectivity over the integers. -/
private theorem integral_embedding [Fintype G] (ρ : G →* Module.End ℤ X) :
    ∃ f : X →ₗ[ℤ] Module.Dual ℤ X, Injective f ∧
      ∀ g x, f (ρ g x) = dualAction ρ g (f x) := by
  classical
  let b := Module.Free.chooseBasis ℤ X
  let c := fun g i => b.coord i ∘ₗ ρ g
  let f : X →ₗ[ℤ] Module.Dual ℤ X := ∑ g : G, ∑ i, (c g i).smulRight (c g i)
  have hval (x y : X) : f x y = ∑ g : G, ∑ i, (c g i x) * (c g i y) := by
    simp only [f, LinearMap.sum_apply, LinearMap.smulRight_apply, LinearMap.smul_apply,
      smul_eq_mul]
  refine ⟨f, ?_, ?_⟩
  · refine (injective_iff_map_eq_zero _).mpr fun x hx => ?_
    have hxx : f x x = 0 := by rw [hx, LinearMap.zero_apply]
    rw [hval] at hxx
    have h1 := congrFun ((Fintype.sum_eq_zero_iff_of_nonneg (fun g =>
      Fintype.sum_nonneg (fun i => mul_self_nonneg (c g i x)))).mp hxx) 1
    have h2 := (Fintype.sum_eq_zero_iff_of_nonneg (fun i => mul_self_nonneg (c 1 i x))).mp h1
    apply b.ext_elem
    intro i
    simpa [c] using congrFun h2 i
  · intro g x
    apply LinearMap.ext
    intro y
    change f (ρ g x) y = f x (ρ g⁻¹ y)
    rw [hval, hval]
    refine Fintype.sum_equiv (Equiv.mulRight g) _ _ fun a => ?_
    change (∑ i, c a i (ρ g x) * c a i y) = ∑ i, c (a * g) i x * c (a * g) i (ρ g⁻¹ y)
    have hcancel : ρ g (ρ g⁻¹ y) = y := by
      rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]
    simp only [c, LinearMap.comp_apply, map_mul, Module.End.mul_apply, hcancel]

private theorem finite_index (f : X →ₗ[ℤ] Module.Dual ℤ X) (hf : Injective f) :
    ∃ n : ℕ, 0 < n ∧ ∀ y, (n : ℤ) • y ∈ LinearMap.range f := by
  classical
  let e := (Module.Free.chooseBasis ℤ X).toDualEquiv
  have hr := (LinearMap.finrank_range_of_inj hf).trans e.finrank_eq
  have := Submodule.finiteQuotientOfFreeOfRankEq (LinearMap.range f) hr
  refine ⟨Nat.card (Module.Dual ℤ X ⧸ LinearMap.range f), Nat.card_pos, fun y => ?_⟩
  simpa using! AddSubgroup.nsmul_index_mem (LinearMap.range f).toAddSubgroup y

private theorem dual_invariant (ρ : G →* Module.End ℤ X) (g : G)
    (z : k ⊗[ℤ] Module.Dual ℤ X) (y : k ⊗[ℤ] X) :
    (TensorProduct.isBaseChange ℤ X k).toDualBaseChange
        (action k (dualAction ρ) g z) (action k ρ g y) =
      (TensorProduct.isBaseChange ℤ X k).toDualBaseChange z y := by
  induction y using (TensorProduct.isBaseChange ℤ X k).inductionOn with
  | smul a y hy => rw [map_smul, map_smul, map_smul, hy]
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]
  | tmul y =>
    induction z using TensorProduct.inductionOn with
    | add z w hz hw =>
      rw [map_add, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, hz, hw]
    | tmul a φ =>
      have hcancel : ρ g⁻¹ (ρ g y) = y := by
        rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]
      change (TensorProduct.isBaseChange ℤ X k).toDualBaseChange
          (a ⊗ₜ[ℤ] ((ρ g⁻¹).dualMap φ)) (TensorProduct.mk ℤ k X 1 (ρ g y)) = _
      rw [IsBaseChange.toDualBaseChange_tmul, IsBaseChange.toDualBaseChange_tmul,
        LinearMap.dualMap_apply, hcancel]

end LatticeSelfDuality

open LatticeSelfDuality in
/-- The scalar extension of a finite free integral lattice is self-dual whenever
its acting finite group has order invertible in the coefficient field. -/
theorem latticeSelfDuality : LatticeSelfDualityStatement := by
  intro k _ G _ _ hG X _ _ _ ρ
  let := Fintype.ofFinite G
  rw [Nat.card_eq_fintype_card] at hG
  let σ : G →* Module.End ℤ X :=
    { toFun := fun g => (ρ g).toLinearMap
      map_one' := by rw [map_one]; rfl
      map_mul' := fun g h => by rw [map_mul]; rfl }
  obtain ⟨f, hf, he⟩ := integral_embedding σ
  obtain ⟨n, hn, hd⟩ := finite_index f hf
  obtain ⟨t, ht, hgt⟩ := LatticeSelfDuality.compare hG σ (dualAction σ) f hf he n hn hd
  let d := (TensorProduct.isBaseChange ℤ X k).toDualBaseChange
  let b := d.toLinearMap ∘ₗ t
  have hi : Injective b := d.injective.comp ht
  have hs : Surjective b :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (Subspace.dual_finrank_eq).symm).mp hi
  refine ⟨LinearEquiv.ofBijective b ⟨hi, hs⟩, fun g x y => ?_⟩
  change d (t (action k σ g x)) (action k σ g y) = d (t x) y
  rw [hgt]
  exact dual_invariant σ g (t x) y

end Langlands.Representation
