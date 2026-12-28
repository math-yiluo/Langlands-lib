import Langlands.Endoscopy.Weighted.TorusInertiaProduct
import Mathlib.SetTheory.Cardinal.SchroederBernstein

/-! # The finite inertia norm and isogenies of coprime degree -/

noncomputable section
open Representation

namespace Langlands.Endoscopy.Weighted.TorusIndex
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000

variable {Γ X Y Z : Type*} [Group Γ] [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
  (ρ : Representation ℤ Γ X)

/-- Sum the translates over the faithful quotient of the action. -/
def coinvariantNorm [Fintype (Γ ⧸ ρ.ker)] : Coinvariants ρ →ₗ[ℤ] X := by
  let a := QuotientGroup.lift ρ.ker ρ le_rfl
  refine Coinvariants.lift ρ (∑ g, a g) ?_
  intro i
  apply LinearMap.ext
  intro x
  change (∑ g, a g) (ρ i x) = (∑ g, a g) x
  rw [LinearMap.sum_apply, LinearMap.sum_apply]
  refine (Finset.sum_congr rfl (fun g _ => ?_)).trans
    (Equiv.sum_comp (Equiv.mulRight (i : Γ ⧸ ρ.ker)) (fun g => a g x))
  change a g (ρ i x) = a (g * (i : Γ ⧸ ρ.ker)) x
  rw [map_mul]
  rfl

theorem mk_norm [Fintype (Γ ⧸ ρ.ker)] (x : Coinvariants ρ) :
    Coinvariants.mk ρ (coinvariantNorm ρ x) = ρ.ker.index • x := by
  obtain ⟨y,rfl⟩ := Coinvariants.mk_surjective _ x
  let a := QuotientGroup.lift ρ.ker ρ le_rfl
  change Coinvariants.mk ρ ((∑ g, a g) y) = _
  rw [LinearMap.sum_apply, map_sum, Subgroup.index_eq_card, Nat.card_eq_fintype_card]
  have he (g : Γ ⧸ ρ.ker) : Coinvariants.mk ρ (a g y) = Coinvariants.mk ρ y := by
    obtain ⟨i,rfl⟩ := QuotientGroup.mk_surjective g
    exact Coinvariants.mk_self_apply ρ i y
  simp only [he, Finset.sum_const, Finset.card_univ]

theorem nsmul_coinvariants [HasUniqueDiv X] {n : ℕ} (hn : 0 < n)
    (hc : n.Coprime ρ.ker.index) : Function.Injective (fun x : Coinvariants ρ => n • x) := by
  intro x y he
  have hz : n • (x - y) = 0 := by rw [smul_sub, sub_eq_zero]; exact he
  have hi : ρ.ker.index • (x - y) = 0 := by
    cases finite_or_infinite (Γ ⧸ ρ.ker) with
    | inl hf =>
      let _ := Fintype.ofFinite (Γ ⧸ ρ.ker)
      have h : coinvariantNorm ρ (x - y) = 0 := by
        apply nsmul_right_injective hn.ne'
        change n • coinvariantNorm ρ (x - y) = n • (0 : X)
        rw [← map_nsmul, hz, map_zero, smul_zero]
      rw [← mk_norm, h, map_zero]
    | inr hf => rw [Subgroup.index_eq_card, Nat.card_eq_zero_of_infinite, zero_smul]
  have h := gcd_nsmul_eq_zero.mpr ⟨hz,hi⟩
  rw [hc.gcd_eq_one, one_smul] at h
  exact sub_eq_zero.mp h

namespace ProductIsogeny
variable {ρ} {σ : Representation ℤ Γ Y} {τ : Representation ℤ Γ Z}
  (e : ProductIsogeny ρ σ τ) (I : Subgroup Γ)

include e in
theorem inertia_kernel_le [HasUniqueDiv Y] [HasUniqueDiv Z] :
    (restriction ρ I).ker ≤ (restriction σ I).ker ⊓ (restriction τ I).ker := by
  intro i hi
  have h : ρ i.val = 1 := MonoidHom.mem_ker.mp hi
  have hfix (y : Y) (z : Z) : (σ i.val y, τ i.val z) = (y,z) := by
    have he := congrArg e.f (e.backward i.val y z)
    rw [e.fg, h, Module.End.one_apply, e.fg] at he
    exact Prod.ext (nsmul_right_injective e.pos.ne' (congrArg Prod.fst he))
      (nsmul_right_injective e.pos.ne' (congrArg Prod.snd he))
  exact ⟨MonoidHom.mem_ker.mpr (LinearMap.ext fun y => congrArg Prod.fst (hfix y 0)),
    MonoidHom.mem_ker.mpr (LinearMap.ext fun z => congrArg Prod.snd (hfix 0 z))⟩

variable [I.Normal] (φ : Γ) (q : ℕ)

theorem kernel_order [HasUniqueDiv X] [HasUniqueDiv Y] [HasUniqueDiv Z]
    (hc : e.n.Coprime (restriction ρ I).ker.index) :
    Nat.card (LinearMap.ker (difference ρ I φ q)) =
      Nat.card (LinearMap.ker (difference σ I φ q)) *
        Nat.card (LinearMap.ker (difference τ I φ q)) := by
  let s := difference ρ I φ q
  let t := (difference σ I φ q).prodMap (difference τ I φ q)
  have hf : Function.Injective (e.push I) := by
    intro x y h
    apply nsmul_coinvariants _ e.pos hc
    change e.n • x = e.n • y
    rw [← e.pullback_push I, ← e.pullback_push I, h]
  obtain ⟨h₁,h₂⟩ := le_inf_iff.mp (e.inertia_kernel_le I)
  have hg : Function.Injective (e.pullback I) := by
    intro x y h
    have he := congrArg (e.push I) h
    rw [e.push_pullback, e.push_pullback] at he
    exact Prod.ext
      (nsmul_coinvariants _ e.pos (hc.of_dvd_right (Subgroup.index_dvd_of_le h₁))
        (congrArg Prod.fst he))
      (nsmul_coinvariants _ e.pos (hc.of_dvd_right (Subgroup.index_dvd_of_le h₂))
        (congrArg Prod.snd he))
  let a : LinearMap.ker s ↪ LinearMap.ker t :=
    ⟨fun x => ⟨e.push I x.val, by
      rw [LinearMap.mem_ker]
      exact (e.square I φ q x.val).symm.trans
        ((congrArg (e.push I) (LinearMap.mem_ker.mp x.property)).trans (map_zero _))⟩,
      fun _ _ h => Subtype.ext (hf (congrArg Subtype.val h))⟩
  let b : LinearMap.ker t ↪ LinearMap.ker s :=
    ⟨fun y => ⟨e.pullback I y.val, by
      rw [LinearMap.mem_ker]
      apply hf
      have hy : t y.val = 0 := LinearMap.mem_ker.mp y.property
      change e.push I (difference ρ I φ q _) = _
      rw [e.square, e.push_pullback, map_nsmul, hy, smul_zero, map_zero]⟩,
      fun _ _ h => Subtype.ext (hg (congrArg Subtype.val h))⟩
  obtain ⟨c⟩ := Function.Embedding.antisymm a b
  refine (Nat.card_congr c).trans ?_
  unfold t
  rw [LinearMap.ker_prodMap, ← Nat.card_prod]
  exact Nat.card_congr (AddSubgroup.prodEquiv (LinearMap.ker (difference σ I φ q)).toAddSubgroup
    (LinearMap.ker (difference τ I φ q)).toAddSubgroup).toEquiv

end ProductIsogeny
end Langlands.Endoscopy.Weighted.TorusIndex
