import Langlands.Representation.Archimedean.AlternatingCornerIdentity
import Langlands.Representation.Archimedean.UnitaryFiniteTupleDensity

/-! # Passing operator identities from a group action to bounded operators -/

noncomputable section

open scoped InnerProductSpace

set_option autoImplicit false

namespace Langlands.Archimedean

variable {G E : Type*} [Group G] [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

local notation "R" => E →L[ℂ] E

private theorem sum_apply_eq_zero_of_group_operators {J : Type*} [Fintype J]
    (ρ : G →* R) (hu : ∀ g x y, ⟪ρ g x, ρ g y⟫_ℂ = ⟪x, y⟫_ℂ)
    (hi : IsTopologicallyIrreducible ρ) (c : J → ℂ) (L : J → R) (v : J → E)
    (h : ∀ g, ∑ j, c j • L j (ρ g (v j)) = 0) (T : R) :
    ∑ j, c j • L j (T (v j)) = 0 := by
  classical
  let A := Submodule.span ℂ (Set.range ρ)
  let B : R →ₗ[ℂ] E :=
    { toFun := fun S => ∑ j, c j • L j (S (v j))
      map_add' := fun S U => by simp [smul_add, Finset.sum_add_distrib]
      map_smul' := fun a S => by simp [Finset.smul_sum, smul_comm a] }
  have hker : A ≤ B.ker := Submodule.span_le.mpr (by
    rintro _ ⟨g, rfl⟩
    exact LinearMap.mem_ker.mpr (h g))
  let e (S : R) (j : J) := S (v j)
  have hm : e T ∈ closure (e '' (A : Set R)) := by
    apply Metric.mem_closure_iff.mpr
    intro ε hε
    obtain ⟨S, hS, hd⟩ := exists_mem_span_apply_approximation ρ hu hi v T hε
    refine ⟨e S, ⟨S, hS, rfl⟩, ?_⟩
    rw [dist_comm, dist_eq_norm]
    exact (pi_norm_lt_iff hε).mpr hd
  let f (x : J → E) : E := ∑ j, c j • L j (x j)
  have hf : Continuous f := by
    exact continuous_finsetSum _ fun j _ => ((L j).continuous.comp (continuous_apply j)).const_smul _
  have hz : IsClosed {x | f x = 0} := isClosed_eq hf continuous_const
  apply closure_minimal _ hz hm
  rintro _ ⟨S, hS, rfl⟩
  exact LinearMap.mem_ker.mp (hker hS)

private theorem prod_ofFn_update {M : Type*} [Monoid M] {r : ℕ}
    (f : Fin r → M) (i : Fin r) (x : M) :
    (List.ofFn (Function.update f i x)).prod =
      ((List.ofFn f).take i.val).prod * x * ((List.ofFn f).drop (i.val + 1)).prod := by
  simp [List.ofFn_eq_map, (List.nodup_finRange r).map_update, List.prod_set, i.isLt]

omit [CompleteSpace E] in
private theorem prod_ofFn_replace {r : ℕ} (L M : Fin r → R) (u : Equiv.Perm (Fin r))
    (w : Fin r → R) (i : Fin r) (T : R) :
    (List.ofFn fun k => L k * Function.update w i T (u k) * M k).prod =
      (((List.ofFn fun k => L k * w (u k) * M k).take (u.symm i).val).prod * L (u.symm i)) * T *
        (M (u.symm i) * ((List.ofFn fun k => L k * w (u k) * M k).drop ((u.symm i).val + 1)).prod) := by
  have hfun : (fun k => L k * Function.update w i T (u k) * M k) =
      Function.update (fun k => L k * w (u k) * M k) (u.symm i)
        (L (u.symm i) * T * M (u.symm i)) := by
    funext k
    rw [Function.update_apply_equiv_apply]
    by_cases hk : k = u.symm i
    · simp [hk]
    · simp [Function.update_of_ne hk]
  rw [hfun, prod_ofFn_update]
  simp only [mul_assoc]

private theorem sum_prod_eq_zero_of_group_operators {J : Type*} [Fintype J] {r : ℕ}
    (ρ : G →* R) (hu : ∀ g x y, ⟪ρ g x, ρ g y⟫_ℂ = ⟪x, y⟫_ℂ)
    (hi : IsTopologicallyIrreducible ρ) (c : J → ℂ) (u : J → Equiv.Perm (Fin r))
    (L M : J → Fin r → R)
    (h : ∀ g : Fin r → G,
      ∑ j, c j • (List.ofFn fun k => L j k * ρ (g (u j k)) * M j k).prod = 0)
    (X : Fin r → R) :
    ∑ j, c j • (List.ofFn fun k => L j k * X (u j k) * M j k).prod = 0 := by
  classical
  let p (w : Fin r → R) : R := ∑ j, c j • (List.ofFn fun k => L j k * w (u j k) * M j k).prod
  suffices hsub : ∀ s : Finset (Fin r), ∀ w : Fin r → R,
      (∀ k, k ∉ s → ∃ g, w k = ρ g) → p w = 0 by
    exact hsub Finset.univ X (by simp)
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro w hw
    choose g hg using fun k => hw k (Finset.notMem_empty k)
    have e : w = fun k => ρ (g k) := funext hg
    rw [e]
    exact h g
  | @insert i s his ih =>
    intro w hw
    have hg (g : G) : p (Function.update w i (ρ g)) = 0 := by
      apply ih
      intro k hk
      by_cases e : k = i
      · subst k
        exact ⟨g, Function.update_self i (ρ g) w⟩
      · rw [Function.update_of_ne e]
        exact hw k (by simp [e, hk])
    ext z
    let k (j : J) := (u j).symm i
    let f (j : J) := List.ofFn fun l => L j l * w (u j l) * M j l
    let P (j : J) := ((f j).take (k j).val).prod * L j (k j)
    let v (j : J) := (M j (k j) * ((f j).drop ((k j).val + 1)).prod) z
    have he (T : R) : p (Function.update w i T) z = ∑ j, c j • P j (T (v j)) := by
      simp only [p, sum_apply, smul_apply, prod_ofFn_replace,
        mul_apply_eq_comp]
      rfl
    have hs (g : G) : ∑ j, c j • P j (ρ g (v j)) = 0 := by
      rw [← he, hg]
      rfl
    change p w z = 0
    calc
      p w z = p (Function.update w i (w i)) z := by rw [Function.update_eq_self]
      _ = ∑ j, c j • P j (w i (v j)) := he (w i)
      _ = 0 := sum_apply_eq_zero_of_group_operators ρ hu hi c P v hs (w i)

set_option maxHeartbeats 600000 in
/-- In an irreducible unitary action, an alternating identity on compressed
group operators holds on the compressions of all bounded operators. -/
theorem interleavedAlternation_corner_eq_zero_of_group_operators {r : ℕ}
    (ρ : G →* R) (hu : ∀ g x y, ⟪ρ g x, ρ g y⟫_ℂ = ⟪x, y⟫_ℂ)
    (hi : IsTopologicallyIrreducible ρ) (P Q : R)
    (h : ∀ a b : Fin r → G,
      interleavedAlternation (fun i => P * ρ (b i) * Q) (fun i => P * ρ (a i) * Q) = 0)
    (X Y : Fin r → R) :
    interleavedAlternation (fun i => P * Y i * Q) (fun i => P * X i * Q) = 0 := by
  let c (σ : Equiv.Perm (Fin r)) : ℂ := (Equiv.Perm.sign σ : ℤ)
  have hx (b : Fin r → G) :
      interleavedAlternation (fun i => P * ρ (b i) * Q) (fun i => P * X i * Q) = 0 := by
    have he (A : Fin r → R) :
        interleavedAlternation (fun i => P * ρ (b i) * Q) (fun i => P * A i * Q) =
          ∑ σ, c σ • (List.ofFn fun i => P * A (σ i) * (Q * (P * ρ (b i) * Q))).prod := by
      simp [interleavedAlternation_apply, c, Units.smul_def, Int.cast_smul_eq_zsmul, mul_assoc]
    rw [he]
    refine sum_prod_eq_zero_of_group_operators ρ hu hi c id (fun _ _ => P)
      (fun _ i => Q * (P * ρ (b i) * Q)) (fun a => ?_) X
    simp only [id_eq]
    rw [← he (fun i => ρ (a i))]
    exact h a b
  have he (B : Fin r → R) :
      interleavedAlternation (fun i => P * B i * Q) (fun i => P * X i * Q) =
        ∑ σ : Equiv.Perm (Fin r),
          c σ • (List.ofFn fun i => (P * X (σ i) * Q * P) * B i * Q).prod := by
    simp [interleavedAlternation_apply, c, Units.smul_def, Int.cast_smul_eq_zsmul, mul_assoc]
  rw [he]
  refine sum_prod_eq_zero_of_group_operators ρ hu hi c (fun _ => 1)
    (fun σ i => P * X (σ i) * Q * P) (fun _ _ => Q) (fun b => ?_) Y
  simp only [Equiv.Perm.coe_one, id_eq]
  rw [← he (fun i => ρ (b i))]
  exact hx b

end Langlands.Archimedean
