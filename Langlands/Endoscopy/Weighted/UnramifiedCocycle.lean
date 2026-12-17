import Langlands.BaseChange.Unitary.LangIntegralPoints
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Topology.LocallyConstant.Basic

/-! # Integral unramified cocycles and the completed Lang equation -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open Langlands.GroupTheory

variable {Γ A Q : Type*} [Group Γ] [TopologicalSpace Γ] [Group A] [Group Q]

/-- A group of unramified integral points and its embedding into completed
points. The image contains the periodic points of arithmetic Frobenius. -/
structure IntegralFrobenius (Γ A : Type*) [Group Γ] [TopologicalSpace Γ] [Group A]
    {Q : Type*} [Group Q] (F : Monoid.End Q) where
  act : Γ →* MulAut A
  inertia : Subgroup Γ
  φ : Γ
  dense : Dense {σ : Γ | ∃ n : ℕ, ∃ i ∈ inertia, σ = φ ^ n * i}
  inert : ∀ i ∈ inertia, ∀ a, act i a = a
  lc : ∀ a, IsLocallyConstant (fun σ => act σ a)
  embed : A →* Q
  injective : Function.Injective embed
  frobenius : ∀ a, embed (act φ a) = F (embed a)
  periodic : ∀ b : Q, ∀ n : ℕ, 0 < n → (F ^ n) b = b → b ∈ Set.range embed

namespace IntegralFrobenius
variable {F : Monoid.End Q} (D : IntegralFrobenius Γ A F)
  (z : Γ → A) (hz : IsLocallyConstant z)
  (hc : ∀ σ τ, z (σ * τ) = z σ * D.act σ (z τ)) (hi : ∀ i ∈ D.inertia, z i = 1)

include hc hz in
theorem period [CompactSpace Γ] : ∃ n : ℕ, 0 < n ∧ z (D.φ ^ n) = 1 := by
  let : Finite (Set.range z) := hz.range_finite.to_subtype
  let f : ℕ → Set.range z := fun n => ⟨z (D.φ ^ n), _, rfl⟩
  obtain ⟨m, n, hne, he⟩ := Finite.exists_ne_map_eq_of_infinite f
  have aux (a b : ℕ) (hab : a < b) (heq : f a = f b) :
      ∃ k : ℕ, 0 < k ∧ z (D.φ ^ k) = 1 := by
    refine ⟨b - a, Nat.sub_pos_of_lt hab, ?_⟩
    have h : z (D.φ ^ a) = z (D.φ ^ b) := congrArg Subtype.val heq
    have h' := hc (D.φ ^ a) (D.φ ^ (b - a))
    rw [← pow_add, Nat.add_sub_of_le hab.le, ← h] at h'
    apply (D.act (D.φ ^ a)).injective
    rw [map_one]
    exact (mul_left_cancel (h'.symm.trans (mul_one _).symm))
  exact (lt_or_gt_of_ne hne).elim (fun h => aux m n h he) (fun h => aux n m h he.symm)

include hc in
theorem iterate (b : Q) (hb : b⁻¹ * F b = D.embed (z D.φ)) (n : ℕ) :
    b⁻¹ * (F ^ n) b = D.embed (z (D.φ ^ n)) := by
  induction n with
  | zero =>
    have he := hc 1 1
    simp at he
    simp [he]
  | succ n ih =>
    rw [pow_succ' D.φ, hc, map_mul, D.frobenius, ← hb, ← ih, map_mul, map_inv,
      pow_succ' F]
    change b⁻¹ * F ((F ^ n) b) = _
    group

include hc hi hz in
theorem boundary_of_frobenius (a : A) (ha : z D.φ = a⁻¹ * D.act D.φ a) :
    ∀ σ, z σ = a⁻¹ * D.act σ a := by
  have hp (n : ℕ) : z (D.φ ^ n) = a⁻¹ * D.act (D.φ ^ n) a := by
    induction n with
    | zero =>
      have he := hc 1 1
      simp at he
      simp [he]
    | succ n ih =>
      rw [pow_succ, hc, ih, ha, map_mul D.act, MulAut.mul_apply, map_mul, map_inv]
      group
  intro σ
  obtain ⟨τ, ⟨ht, hu⟩, n, i, hi', he⟩ := D.dense.inter_open_nonempty _
    ((hz.isOpen_fiber (z σ)).inter ((D.lc a).isOpen_fiber (D.act σ a))) ⟨σ, rfl, rfl⟩
  change z τ = z σ at ht
  change D.act τ a = D.act σ a at hu
  rw [← ht, ← hu, he, hc, hi i hi', map_one, mul_one, hp, map_mul, MulAut.mul_apply,
    D.inert i hi']

include hc hi hz in
theorem boundary [CompactSpace Γ] (hl : LangSurjective F) :
    ∃ a : A, ∀ σ, z σ = a⁻¹ * D.act σ a := by
  obtain ⟨b, hb⟩ := hl (D.embed (z D.φ))
  obtain ⟨n, hn, he⟩ := D.period z hz hc
  have hper := D.iterate z hc b hb n
  rw [he, map_one, inv_mul_eq_one] at hper
  obtain ⟨a, rfl⟩ := D.periodic b n hn hper.symm
  refine ⟨a, D.boundary_of_frobenius z hz hc hi a (D.injective ?_)⟩
  rw [map_mul, map_inv, D.frobenius, hb]

open _root_.AlgebraicGeometry IsLocalRing ValuativeRel Langlands.BaseChange.Unitary
open scoped CategoryTheory.MonObj

/-- Apply the integral Lang theorem with the completed points of a smooth
affine model with connected special fibre. -/
theorem boundary_integral [CompactSpace Γ] (K : Type*) [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    (G : GroupScheme (Spec (CommRingCat.of 𝒪[K]))) [Smooth G.X.hom] [IsAffineHom G.X.hom]
    [ConnectedSpace (integralSpecialFibre K G).X.left]
    (I : IntegralFrobenius Γ A (integralPointArithmeticFrobenius K G))
    (z : Γ → A) (hz : IsLocallyConstant z)
    (hc : ∀ σ τ, z (σ * τ) = z σ * I.act σ (z τ)) (hi : ∀ i ∈ I.inertia, z i = 1) :
    ∃ a : A, ∀ σ, z σ = a⁻¹ * I.act σ a := by
  apply I.boundary z hz hc hi
  simpa only [pow_one] using langSurjective_integralPoints K G 1 (by decide)

end IntegralFrobenius
end Langlands.Endoscopy.Weighted
