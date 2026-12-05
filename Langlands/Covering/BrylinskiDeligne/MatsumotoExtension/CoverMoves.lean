import Langlands.Covering.BrylinskiDeligne.MatsumotoExtension.CoverSpace

/-!
# The Weyl moves on the lifted Weyl coordinates

On the coordinates `(t, σ) ∈ H × W` of Matsumoto's set, the left move `lamX` lifts left
multiplication by `n_α` and the right move `rhoX` lifts right multiplication by `n_β`. This file
proves that the two moves commute for all simple roots `α, β`, and that the left move commutes
with right multiplication by a torus lift. These are the identities used in the commutation
of the left and right Weyl operators (module `Commutation`, the analogue of Matsumoto's §7,
printed p. 46) in the cases where both operators act by Weyl moves or where one of them acts on
the torus.
-/

noncomputable section

namespace Langlands.Covering.BrylinskiDeligne.MatsumotoExtension

open Langlands.GroupScheme.SplitExistence Langlands.Group RootPairing

universe u v w

variable {J X Y : Type u} [AddCommGroup X] [AddCommGroup Y] {P : RootDatum J X Y} {b : P.Base}
  {K : Type u} [Field K] {A : Type v} [CommGroup A] [Finite J] [P.IsReduced]

section Positivity

/-- A simple reflection preserves the sign of every root other than `±α`. -/
theorem isPos_simplePerm_iff {i : b.support} {j : J} (h1 : j ≠ i)
    (h2 : j ≠ P.reflectionPerm i i) : b.IsPos (simplePerm b i j) ↔ b.IsPos j := by
  constructor
  · intro h
    by_contra hj
    have hopp : b.IsPos (P.reflectionPerm j j) := (isPos_reflectionPerm_self_iff b j).2 hj
    have hne : P.reflectionPerm j j ≠ i := by
      intro e
      apply h2
      rw [← e, opp_opp]
    have := isPos_simplePerm b hopp hne
    rw [(isWeylLike_of_mem b (simplePerm_mem b i)).map_reflectionPerm_self,
      isPos_reflectionPerm_self_iff] at this
    exact this h
  · intro hj
    exact isPos_simplePerm b hj h1

omit [Finite J] [P.IsReduced] in
theorem coe_inv_mul_wsimple (σ : weylPerms b) (i : b.support) (j : J) :
    ((σ * wsimple b i : weylPerms b) : Equiv.Perm J)⁻¹ j =
      simplePerm b i ((σ : Equiv.Perm J)⁻¹ j) := by
  simp [wsimple, simplePerm, Equiv.Perm.mul_apply, reflectionPerm_inv]

omit [Finite J] [P.IsReduced] in
theorem coe_wsimple_mul (σ : weylPerms b) (i : b.support) (j : J) :
    ((wsimple b i * σ : weylPerms b) : Equiv.Perm J) j = simplePerm b i ((σ : Equiv.Perm J) j) :=
  rfl

theorem isPos_inv_wsimple_mul_self (τ : weylPerms b) (i : b.support) :
    b.IsPos (((wsimple b i * τ : weylPerms b) : Equiv.Perm J)⁻¹ i) ↔
      ¬ b.IsPos ((τ : Equiv.Perm J)⁻¹ i) := by
  have e : ((wsimple b i * τ : weylPerms b) : Equiv.Perm J)⁻¹ (i : J) =
      ((τ⁻¹ : weylPerms b) : Equiv.Perm J) (P.reflectionPerm i i) := by
    simp [wsimple, simplePerm, Equiv.Perm.mul_apply, reflectionPerm_inv]
  rw [e, weylPerm_opp, isPos_reflectionPerm_self_iff]
  simp

theorem isPos_mul_wsimple_self (τ : weylPerms b) (i : b.support) :
    b.IsPos (((τ * wsimple b i : weylPerms b) : Equiv.Perm J) i) ↔
      ¬ b.IsPos ((τ : Equiv.Perm J) i) := by
  have e : ((τ * wsimple b i : weylPerms b) : Equiv.Perm J) (i : J) =
      (τ : Equiv.Perm J) (P.reflectionPerm i i) := by
    simp [wsimple, simplePerm, Equiv.Perm.mul_apply]
  rw [e, weylPerm_opp, isPos_reflectionPerm_self_iff]

omit [Finite J] [P.IsReduced] in
theorem wsimple_conj_opp (σ : weylPerms b) {α β : b.support}
    (h : (σ : Equiv.Perm J) β = P.reflectionPerm α α) :
    σ * wsimple b β = wsimple b α * σ := by
  apply Subtype.ext
  have hc := (isWeylLike_of_mem b σ.2).conj (β : J)
  rw [h] at hc
  change (σ : Equiv.Perm J) * simplePerm b β = simplePerm b α * σ
  have hα : P.reflectionPerm (P.reflectionPerm α α) = P.reflectionPerm α := by
    rw [← reflectionPerm_conj]
    ext k
    simp [Equiv.Perm.mul_apply, reflectionPerm_self]
  simp only [simplePerm]
  rw [← hα, ← hc]
  group

end Positivity

namespace TorusCover

variable (T : TorusCover.{u, v, w} b K A)

theorem theta_eq_refl_mul_of_not_isPos [Module.IsTorsionFree ℤ X] (τ : weylPerms b)
    (i : b.support) (h : ¬ b.IsPos ((τ : Equiv.Perm J)⁻¹ i)) :
    T.theta τ = T.refl i * T.theta (wsimple b i * τ) := by
  have h' : b.IsPos (((wsimple b i * τ : weylPerms b) : Equiv.Perm J)⁻¹ i) :=
    (isPos_inv_wsimple_mul_self τ i).2 h
  rw [← T.theta_simple_mul _ i h', ← mul_assoc, wsimple_mul_self, one_mul]

theorem refl_tl (i : b.support) : T.refl i (T.tl i) = T.tl i := by
  rw [tl, refl_lift_self, inv_neg, inv_one]

end TorusCover

section XMoves

variable (T : TorusCover.{u, v, w} b K A)

/-- The left Weyl move commutes with right multiplication by a lifted torus element. -/
theorem lamX_mul_theta (α : b.support) (x : T.H × weylPerms b) (z : T.H) :
    lamX T α (x.1 * T.theta x.2 z, x.2) =
      ((lamX T α x).1 * T.theta (lamX T α x).2 z, (lamX T α x).2) := by
  have := ChevalleyData.isTorsionFree_weight P
  obtain ⟨t, σ⟩ := x
  unfold lamX
  by_cases hL : b.IsPos ((σ : Equiv.Perm J)⁻¹ α)
  · simp only [hL, ↓reduceIte, map_mul, T.theta_simple_mul σ α hL, MulAut.mul_apply]
  · simp only [hL, ↓reduceIte]
    rw [map_mul, T.theta_eq_refl_mul_of_not_isPos σ α hL, MulAut.mul_apply, T.refl_refl]
    simp only [Prod.mk.injEq, and_true]
    group

/-- The right Weyl move commutes with left multiplication. -/
theorem rhoX_mul_left (β : b.support) (z : T.H) (x : T.H × weylPerms b) :
    rhoX T β (z * x.1, x.2) = (z * (rhoX T β x).1, (rhoX T β x).2) := by
  unfold rhoX
  split_ifs <;> simp [mul_assoc]

/-- **The Weyl moves commute** (Matsumoto, §7, the cases of two Weyl moves). -/
theorem lamX_rhoX (α β : b.support) (x : T.H × weylPerms b) :
    lamX T α (rhoX T β x) = rhoX T β (lamX T α x) := by
  have := ChevalleyData.isTorsionFree_weight P
  obtain ⟨t, σ⟩ := x
  have hW : wsimple b α * (σ * wsimple b β) = wsimple b α * σ * wsimple b β :=
    (mul_assoc _ _ _).symm
  have hαpos := RootPairing.Base.isPos_of_mem_support α.2
  have hβpos := RootPairing.Base.isPos_of_mem_support β.2
  by_cases hB : (σ : Equiv.Perm J) β = α
  · -- `σ β = α`
    have e : (σ : Equiv.Perm J)⁻¹ α = β := by rw [← hB]; simp
    have hL : b.IsPos ((σ : Equiv.Perm J)⁻¹ α) := e ▸ hβpos
    have hR : b.IsPos ((σ : Equiv.Perm J) β) := hB ▸ hαpos
    have hL' : ¬ b.IsPos (((σ * wsimple b β : weylPerms b) : Equiv.Perm J)⁻¹ α) := by
      rw [coe_inv_mul_wsimple, e]; exact not_isPos_simplePerm_self b β
    have hR' : ¬ b.IsPos (((wsimple b α * σ : weylPerms b) : Equiv.Perm J) β) := by
      rw [coe_wsimple_mul, hB]; exact not_isPos_simplePerm_self b α
    have hτ : ((wsimple b α * σ * wsimple b β : weylPerms b) : Equiv.Perm J) β = α := by
      change simplePerm b α ((σ : Equiv.Perm J) (simplePerm b β β)) = α
      simp only [simplePerm]
      rw [weylPerm_opp, hB, reflectionPerm_self]
    unfold lamX rhoX
    simp only [hR, hL, hL', hR', ↓reduceIte, hW]
    rw [TorusCover.tl, TorusCover.tl, T.theta_lift _ hτ]
  by_cases hC : (σ : Equiv.Perm J) β = P.reflectionPerm α α
  · -- `σ β = -α`
    have e : (σ : Equiv.Perm J)⁻¹ α = P.reflectionPerm β β := by
      rw [Equiv.Perm.inv_eq_iff_eq, weylPerm_opp, hC, opp_opp]
    have hL : ¬ b.IsPos ((σ : Equiv.Perm J)⁻¹ α) := by
      rw [e, isPos_reflectionPerm_self_iff, not_not]; exact hβpos
    have hR : ¬ b.IsPos ((σ : Equiv.Perm J) β) := by
      rw [hC, isPos_reflectionPerm_self_iff, not_not]; exact hαpos
    have hL' : b.IsPos (((σ * wsimple b β : weylPerms b) : Equiv.Perm J)⁻¹ α) := by
      rw [coe_inv_mul_wsimple, e]; simp only [simplePerm, reflectionPerm_self]; exact hβpos
    have hR' : b.IsPos (((wsimple b α * σ : weylPerms b) : Equiv.Perm J) β) := by
      rw [coe_wsimple_mul, hC]; simp only [simplePerm, reflectionPerm_self]; exact hαpos
    have hτ : ((σ * wsimple b β : weylPerms b) : Equiv.Perm J) β = α := by
      change (σ : Equiv.Perm J) (simplePerm b β β) = α
      simp only [simplePerm]
      rw [weylPerm_opp, hC, opp_opp]
    unfold lamX rhoX
    simp only [hR, hL, hL', hR', ↓reduceIte, hW]
    rw [map_mul, TorusCover.tl, TorusCover.tl, T.theta_lift _ hτ, ← TorusCover.tl, T.refl_tl]
  · -- `σ β ≠ ±α`
    have h1 : (σ : Equiv.Perm J)⁻¹ α ≠ β := by
      intro e; apply hB; rw [← e]; simp
    have h2 : (σ : Equiv.Perm J)⁻¹ α ≠ P.reflectionPerm β β := by
      intro e; apply hC
      have h3 : (σ : Equiv.Perm J) (P.reflectionPerm β β) = α := by rw [← e]; simp
      rw [weylPerm_opp] at h3
      rw [← h3, opp_opp]
    have hLL : b.IsPos (((σ * wsimple b β : weylPerms b) : Equiv.Perm J)⁻¹ α) ↔
        b.IsPos ((σ : Equiv.Perm J)⁻¹ α) := by
      rw [coe_inv_mul_wsimple]; exact isPos_simplePerm_iff h1 h2
    have hRR : b.IsPos (((wsimple b α * σ : weylPerms b) : Equiv.Perm J) β) ↔
        b.IsPos ((σ : Equiv.Perm J) β) := by
      rw [coe_wsimple_mul]; exact isPos_simplePerm_iff hB hC
    unfold lamX rhoX
    by_cases hR : b.IsPos ((σ : Equiv.Perm J) β) <;>
      by_cases hL : b.IsPos ((σ : Equiv.Perm J)⁻¹ α)
    · simp only [hR, hL, hLL.2 hL, hRR.2 hR, ↓reduceIte, hW]
    · simp only [hR, hL, mt hLL.1 hL, hRR.2 hR, ↓reduceIte, hW]
    · simp only [hR, hL, hLL.2 hL, mt hRR.1 hR, ↓reduceIte, hW]
      rw [map_mul, ← MulAut.mul_apply, ← T.theta_simple_mul _ α (hLL.2 hL), hW]
    · simp only [hR, hL, mt hLL.1 hL, mt hRR.1 hR, ↓reduceIte, hW]
      rw [T.theta_eq_refl_mul_of_not_isPos (σ * wsimple b β) α (mt hLL.1 hL), MulAut.mul_apply,
        map_mul, T.refl_refl, hW]
      simp only [Prod.mk.injEq, and_true]
      group

end XMoves

end Langlands.Covering.BrylinskiDeligne.MatsumotoExtension
