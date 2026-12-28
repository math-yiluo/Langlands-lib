import Langlands.Cohomology.Tate.NormZeroInflation
import Langlands.Stabilization.TwistedElliptic.PairTateFiber

/-! # Inflation of norm-zero tensor cocycles

Apply the fiber sum comparison for the Tate cochain of a pair. The lower norm vanishes,
so only the coboundary in the comparison survives.
-/

noncomputable section

namespace Langlands.Tate

open _root_.CategoryTheory groupCohomology
open scoped MonoidalCategory TensorProduct

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace NormZeroInflation

variable {G H : Type u} [Group G] [Group H] (π : G →* H)

open Finset in
/-- Summing over a finite group through a surjection counts each fibre, and every fibre has
the size of the kernel. -/
theorem sum_comp_fibre [Fintype G] [Fintype H] [DecidableEq H] (hπ : Function.Surjective π)
    {M : Type*} [AddCommMonoid M] (f : H → M) :
    ∑ g : G, f (π g) = #{g | π g = 1} • ∑ h : H, f h := by
  have hfib (h : H) : #{g | π g = h} = #{g | π g = 1} :=
    MonoidHom.card_fiber_eq_of_mem_range π (hπ h) ⟨1, map_one π⟩
  rw [Finset.sum_comp, Finset.image_univ_of_surjective hπ, Finset.smul_sum]
  exact Finset.sum_congr rfl fun h _ => by rw [hfib]

end NormZeroInflation

/-- Transport of the norm-zero tensor cocycle through a quotient of finite groups. -/
theorem inflateNormZero : InflateNormZeroStatement.{u} := by
  intro G H _ _ _ _ π hπ n hn AH AG DH DG _ _ ι τ hι hτ aH aG hT hinf x hx
  obtain ⟨β, hβ⟩ := hinf
  have hc : Nat.card π.ker = n := by
    apply Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := H))
    rw [Subgroup.card_ker_mul_card_of_surjective hπ, Nat.card_eq_fintype_card,
      Nat.card_eq_fintype_card, hn]
  let e (p : H × H) := ι (aH p)
  have he (g k : G) (h : H) : AG.ρ g (e (π k, h)) - e (π (g * k), h) +
      e (π g, π k * h) = e (π g, π k) := by
    unfold e
    rw [← hι, map_mul, ← map_sub, ← map_add]
    exact congrArg ι (sub_eq_zero.mp ((mem_cocycles₂_def (A := AH) aH).mp aH.property
      (π g) (π k) h))
  have hb (g k : G) : Nat.card π.ker • aG (g, k) + -(β (g * k)) =
      -(β g) + AG.ρ g (-(β k)) + e (π g, π k) := by
    unfold e
    rw [hc, hβ, map_neg]
    abel
  have hv := ModuleCat.isZero_iff_subsingleton.mp (hT π.ker).1
  obtain ⟨w, hw⟩ := Stabilization.TwistedElliptic.TorusClass.Tower.cochain_change π hπ AG
    aG e (fun g => -β g) he hb DG (τ x) (fun h => τ (DH.ρ h x)) (fun g => (hτ g x).symm) hv
  refine ⟨-w, fun g => ?_⟩
  have h := hw g
  rw [← map_sum, hx, map_zero, TensorProduct.tmul_zero, zero_add] at h
  have hmap : TensorProduct.map ι τ.toLinearMap (normZeroCochain AH DH aH x (π g)) =
      ∑ t : H, e (π g, t) ⊗ₜ[IntegralScalar.{u}] τ (DH.ρ (π g * t) x) := by
    unfold normZeroCochain
    rw [map_sum]
    rfl
  rw [hmap, map_neg, eq_sub_of_add_eq h]
  abel

end Langlands.Tate
