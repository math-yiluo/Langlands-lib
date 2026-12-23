import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Group.Submonoid.BigOperators
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Group
import Mathlib.GroupTheory.Solvable
import Mathlib.GroupTheory.Abelianization.Defs

/-! # Fixed points in a filtered torsor under a finite group of invertible order -/

namespace Langlands.GroupTheory

section Abelian

variable {Γ H V : Type*} [Group Γ] [Fintype Γ] [Group H] [AddCommGroup V]

/-- A map that is additive on a subgroup sends a list product of elements of the subgroup to
the sum of the values. -/
theorem map_list_prod_eq_sum_of_additiveOn (F : Subgroup H) (q : H → V)
    (hq : ∀ x ∈ F, ∀ y ∈ F, q (x * y) = q x + q y) (hq1 : q 1 = 0) :
    ∀ l : List H, (∀ x ∈ l, x ∈ F) → q l.prod = (l.map q).sum := by
  intro l
  induction l with
  | nil => intro _; simp [hq1]
  | cons a l ih =>
    intro hl
    have ha : a ∈ F := hl a (by simp)
    have hl' : ∀ x ∈ l, x ∈ F := fun x hx => hl x (by simp [hx])
    rw [List.prod_cons, List.map_cons, List.sum_cons, hq a ha l.prod (list_prod_mem hl'),
      ih hl']

/-- Averaging step. Let a finite group `Γ` of order `n` act on a group `H` by the endomorphisms
`θ γ`, preserving a subgroup `F`, and let `q : H → V` be additive on `F`, with values in a
commutative group on which multiplication by `n * n'` is the identity. For every `1`-cocycle
`u` with values in `F` (that is, `u (γ * δ) = θ γ (u δ) * u γ`) there is `b ∈ F` such that the
corrected cocycle `(θ γ b)⁻¹ * u γ * b` lies in the zero fibre of `q`. -/
theorem exists_mem_cocycle_correction_eq_zero (θ : Γ → H →* H) (F : Subgroup H)
    (hθF : ∀ γ, ∀ x ∈ F, θ γ x ∈ F) (q : H → V)
    (hq : ∀ x ∈ F, ∀ y ∈ F, q (x * y) = q x + q y) (n' : ℕ)
    (hn' : ∀ v : V, (Fintype.card Γ * n') • v = v)
    (u : Γ → H) (hu : ∀ γ, u γ ∈ F) (hcoc : ∀ γ δ, u (γ * δ) = θ γ (u δ) * u γ) :
    ∃ b ∈ F, ∀ γ, q ((θ γ b)⁻¹ * u γ * b) = 0 := by
  classical
  have hq1 : q 1 = 0 := by
    have h := hq 1 F.one_mem 1 F.one_mem
    rw [mul_one] at h
    have h' : q 1 + q 1 = q 1 + 0 := by rw [add_zero]; exact h.symm
    exact add_left_cancel h'
  have hqinv : ∀ x ∈ F, q x⁻¹ = -q x := by
    intro x hx
    have h := hq x hx x⁻¹ (F.inv_mem hx)
    rw [mul_inv_cancel, hq1] at h
    exact (neg_eq_of_add_eq_zero_right h.symm).symm
  have hqpow : ∀ x ∈ F, ∀ k : ℕ, q (x ^ k) = k • q x := by
    intro x hx k
    induction k with
    | zero => simp [hq1]
    | succ k ih => rw [pow_succ, hq _ (F.pow_mem hx k) x hx, ih, succ_nsmul]
  have hlist := map_list_prod_eq_sum_of_additiveOn F q hq hq1
  let l : List Γ := (Finset.univ : Finset Γ).toList
  let x₀ : H := (l.map u).prod
  have hmemu : ∀ x ∈ l.map u, x ∈ F := by
    intro x hx
    obtain ⟨γ, -, rfl⟩ := List.mem_map.mp hx
    exact hu γ
  have hx₀ : x₀ ∈ F := list_prod_mem hmemu
  have hS : q x₀ = ∑ δ, q (u δ) := by
    rw [hlist _ hmemu, List.map_map]
    exact Finset.sum_map_toList _ _
  have hT (γ : Γ) : q (θ γ x₀) = ∑ δ, q (θ γ (u δ)) := by
    have hmem : ∀ x ∈ (l.map u).map (θ γ), x ∈ F := by
      intro x hx
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
      exact hθF γ y (hmemu y hy)
    rw [show θ γ x₀ = ((l.map u).map (θ γ)).prod from map_list_prod (θ γ) _, hlist _ hmem,
      List.map_map, List.map_map]
    exact Finset.sum_map_toList _ _
  have hkey (γ : Γ) : q x₀ = q (θ γ x₀) + Fintype.card Γ • q (u γ) := by
    rw [hS, hT, ← Fintype.sum_equiv (Equiv.mulLeft γ) (fun δ => q (u (γ * δ)))
      (fun δ => q (u δ)) (fun _ => rfl)]
    rw [show (fun δ => q (u (γ * δ))) = fun δ => q (θ γ (u δ)) + q (u γ) from
      funext fun δ => by rw [hcoc, hq _ (hθF γ _ (hu δ)) _ (hu γ)]]
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ]
  refine ⟨x₀⁻¹ ^ n', F.pow_mem (F.inv_mem hx₀) n', fun γ => ?_⟩
  have hθb : θ γ (x₀⁻¹ ^ n') = (θ γ x₀)⁻¹ ^ n' := by rw [map_pow, map_inv]
  have hθx₀ : θ γ x₀ ∈ F := hθF γ x₀ hx₀
  have hmem1 : (θ γ (x₀⁻¹ ^ n'))⁻¹ ∈ F := F.inv_mem (hθF γ _ (F.pow_mem (F.inv_mem hx₀) n'))
  rw [hq _ (F.mul_mem hmem1 (hu γ)) _ (F.pow_mem (F.inv_mem hx₀) n'),
    hq _ hmem1 _ (hu γ), hqinv _ (hθF γ _ (F.pow_mem (F.inv_mem hx₀) n')), hθb,
    hqpow _ (F.inv_mem hθx₀), hqpow _ (F.inv_mem hx₀), hqinv _ hθx₀, hqinv _ hx₀, hkey γ]
  have hc : n' • (Fintype.card Γ • q (u γ)) = q (u γ) := by
    rw [← mul_nsmul', mul_comm]
    exact hn' _
  simp only [neg_nsmul, nsmul_add, hc]
  abel

end Abelian

section Filtered

variable {Γ H Ψ : Type*} [Group Γ] [Fintype Γ] [Group H] {V : ℕ → Ψ → Type*}
  [∀ r ψ, AddCommGroup (V r ψ)]

/-- Fixed points in a filtered torsor. A group `H` acts on a set `Ψ` of base points by `int`, and
a finite group `Γ` of order `n` acts on `Ψ` by `act`, compatibly with the endomorphisms `θ γ` of
`H`. Every base point `ψ` carries a descending chain of subgroups `F r ψ`, transported by `θ γ`
and by conjugation, whose term `F 0 ψ` meets the stabiliser of `ψ` trivially, and whose successive terms are the zero fibres of maps `q r ψ` that are additive on
`F r ψ` with values in commutative groups `V r ψ` on which multiplication by `n * n'` is the
identity.
If the term `F N ψ₀` is trivial and every `act γ` moves `ψ₀` within its `F 0 ψ₀`-orbit, then
some point of that orbit is fixed by all of `Γ`. -/
theorem exists_fixed_of_filtration (int : H → Ψ → Ψ) (hint_one : ∀ ψ, int 1 ψ = ψ)
    (hint_mul : ∀ g h ψ, int (g * h) ψ = int g (int h ψ))
    (act : Γ → Ψ → Ψ) (θ : Γ → H →* H)
    (hact_mul : ∀ γ δ ψ, act (γ * δ) ψ = act γ (act δ ψ))
    (hact_int : ∀ γ h ψ, act γ (int h ψ) = int (θ γ h) (act γ ψ))
    (F : ℕ → Ψ → Subgroup H)
    (hF_act : ∀ r γ ψ, ∀ x ∈ F r ψ, θ γ x ∈ F r (act γ ψ))
    (hF_int : ∀ r g ψ x, x ∈ F r (int g ψ) ↔ g⁻¹ * x * g ∈ F r ψ)
    (hfree : ∀ ψ, ∀ x ∈ F 0 ψ, int x ψ = ψ → x = 1)
    (q : ∀ r ψ, H → V r ψ)
    (hq : ∀ r ψ, ∀ x ∈ F r ψ, ∀ y ∈ F r ψ, q r ψ (x * y) = q r ψ x + q r ψ y)
    (hF_succ : ∀ r ψ x, x ∈ F (r + 1) ψ ↔ x ∈ F r ψ ∧ q r ψ x = 0) (ψ₀ : Ψ)
    (N : ℕ) (hN : F N ψ₀ = ⊥)
    (n' : ℕ) (hn' : ∀ r ψ, ∀ v : V r ψ, (Fintype.card Γ * n') • v = v)
    (u₀ : Γ → H) (hu₀ : ∀ γ, u₀ γ ∈ F 0 ψ₀)
    (hψ₀ : ∀ γ, act γ ψ₀ = int (u₀ γ) ψ₀) :
    ∃ w ∈ F 0 ψ₀, ∀ γ, act γ (int w ψ₀) = int w ψ₀ := by
  -- every term of the chain lies in its term `0`
  have hF0 : ∀ r ψ, ∀ x ∈ F r ψ, x ∈ F 0 ψ := by
    intro r
    induction r with
    | zero => exact fun _ _ hx => hx
    | succ r ih => exact fun ψ x hx => ih ψ x ((hF_succ r ψ x).mp hx).1
  -- each term `F (r + 1) ψ` is normalised by `F r ψ`
  have hnorm : ∀ r ψ, ∀ g ∈ F r ψ, ∀ y ∈ F (r + 1) ψ, g * y * g⁻¹ ∈ F (r + 1) ψ := by
    intro r ψ g hg y hy
    have hy' := (hF_succ r ψ y).mp hy
    have hq1 : q r ψ 1 = 0 := by
      have h := hq r ψ 1 (F r ψ).one_mem 1 (F r ψ).one_mem
      rw [mul_one] at h
      have h' : q r ψ 1 + q r ψ 1 = q r ψ 1 + 0 := by rw [add_zero]; exact h.symm
      exact add_left_cancel h'
    have hginv : q r ψ g⁻¹ = -q r ψ g := by
      have h := hq r ψ g hg g⁻¹ ((F r ψ).inv_mem hg)
      rw [mul_inv_cancel, hq1] at h
      exact (neg_eq_of_add_eq_zero_right h.symm).symm
    have hgy : g * y ∈ F r ψ := (F r ψ).mul_mem hg hy'.1
    refine (hF_succ r ψ _).mpr ⟨(F r ψ).mul_mem hgy ((F r ψ).inv_mem hg), ?_⟩
    rw [hq r ψ _ hgy _ ((F r ψ).inv_mem hg), hq r ψ _ hg _ hy'.1, hy'.2, hginv]
    abel
  -- the inductive claim: a point of the orbit whose cocycle lies in term `r`
  have hstep : ∀ r, ∃ w ∈ F 0 ψ₀, ∃ u : Γ → H, ∀ γ,
      u γ ∈ F r (int w ψ₀) ∧ act γ (int w ψ₀) = int (u γ) (int w ψ₀) := by
    intro r
    induction r with
    | zero =>
      refine ⟨1, (F 0 ψ₀).one_mem, u₀, fun γ => ?_⟩
      rw [hint_one]
      exact ⟨hu₀ γ, hψ₀ γ⟩
    | succ r ih =>
      obtain ⟨w, hw, u, hu⟩ := ih
      set ψ := int w ψ₀ with hψ
      have hθ : ∀ γ, ∀ x ∈ F r ψ, θ γ x ∈ F r ψ := by
        intro γ x hx
        have h := hF_act r γ ψ x hx
        rw [(hu γ).2, hF_int] at h
        have h' := (F r ψ).mul_mem ((F r ψ).mul_mem (hu γ).1 h) ((F r ψ).inv_mem (hu γ).1)
        simpa [mul_assoc] using h'
      have hcoc : ∀ γ δ, u (γ * δ) = θ γ (u δ) * u γ := by
        intro γ δ
        have hmem : (u (γ * δ))⁻¹ * (θ γ (u δ) * u γ) ∈ F 0 ψ :=
          hF0 r ψ _ ((F r ψ).mul_mem ((F r ψ).inv_mem (hu (γ * δ)).1)
            ((F r ψ).mul_mem (hθ γ _ (hu δ).1) (hu γ).1))
        have hfix : int ((u (γ * δ))⁻¹ * (θ γ (u δ) * u γ)) ψ = ψ := by
          have h1 : int (θ γ (u δ) * u γ) ψ = int (u (γ * δ)) ψ := by
            rw [hint_mul, ← (hu γ).2, ← hact_int, ← (hu δ).2, ← hact_mul, (hu (γ * δ)).2]
          rw [hint_mul, h1, ← hint_mul, inv_mul_cancel, hint_one]
        exact (inv_mul_eq_one.mp (hfree ψ _ hmem hfix))
      obtain ⟨b, hb, hbq⟩ := exists_mem_cocycle_correction_eq_zero θ (F r ψ) hθ (q r ψ)
        (hq r ψ) n' (hn' r ψ) u (fun γ => (hu γ).1) hcoc
      refine ⟨b⁻¹ * w, ?_, fun γ => (θ γ b)⁻¹ * u γ * b, fun γ => ⟨?_, ?_⟩⟩
      · have hb0 : w⁻¹ * b * w ∈ F 0 ψ₀ := (hF_int 0 w ψ₀ b).mp (hF0 r ψ b hb)
        have hb0' : b ∈ F 0 ψ₀ := by
          have h := (F 0 ψ₀).mul_mem ((F 0 ψ₀).mul_mem hw hb0) ((F 0 ψ₀).inv_mem hw)
          simpa [mul_assoc] using h
        exact (F 0 ψ₀).mul_mem ((F 0 ψ₀).inv_mem hb0') hw
      · rw [hint_mul, hF_int, inv_inv]
        have hu' : (θ γ b)⁻¹ * u γ * b ∈ F (r + 1) ψ :=
          (hF_succ r ψ _).mpr ⟨(F r ψ).mul_mem ((F r ψ).mul_mem
            ((F r ψ).inv_mem (hθ γ b hb)) (hu γ).1) hb, hbq γ⟩
        exact hnorm r ψ b hb _ hu'
      · have e1 : act γ (int (b⁻¹ * w) ψ₀) = int ((θ γ b)⁻¹ * u γ) ψ := by
          rw [hint_mul b⁻¹ w ψ₀, hact_int, (hu γ).2, ← hint_mul (θ γ b⁻¹) (u γ) ψ, map_inv]
        have e2 : int ((θ γ b)⁻¹ * u γ * b) (int (b⁻¹ * w) ψ₀) = int ((θ γ b)⁻¹ * u γ) ψ := by
          rw [hint_mul b⁻¹ w ψ₀, ← hint_mul ((θ γ b)⁻¹ * u γ * b) b⁻¹ ψ, mul_inv_cancel_right]
        rw [e1, e2]
  obtain ⟨w, hw, u, hu⟩ := hstep N
  refine ⟨w, hw, fun γ => ?_⟩
  have h1 : u γ = 1 := by
    have h := (hF_int N w ψ₀ (u γ)).mp (hu γ).1
    rw [hN, Subgroup.mem_bot] at h
    have e : u γ = w * (w⁻¹ * u γ * w) * w⁻¹ := by group
    rw [e, h, mul_one, mul_inv_cancel]
  rw [(hu γ).2, h1, hint_one]

end Filtered

section DerivedSeries

variable {H H' : Type*} [Group H] [Group H']

/-- The derived series of a subgroup `A` of `H`, with its terms taken as subgroups of `H`: the
term `0` is `A` and the term `r + 1` is the commutator subgroup of the term `r`. -/
def subgroupDerivedSeries (A : Subgroup H) : ℕ → Subgroup H
  | 0 => A
  | r + 1 => ⁅subgroupDerivedSeries A r, subgroupDerivedSeries A r⁆

theorem subgroupDerivedSeries_zero (A : Subgroup H) : subgroupDerivedSeries A 0 = A := rfl

theorem subgroupDerivedSeries_succ (A : Subgroup H) (r : ℕ) :
    subgroupDerivedSeries A (r + 1) =
      ⁅subgroupDerivedSeries A r, subgroupDerivedSeries A r⁆ := rfl

/-- The terms of the derived series are carried along by homomorphisms. -/
theorem map_subgroupDerivedSeries (f : H →* H') (A : Subgroup H) (r : ℕ) :
    (subgroupDerivedSeries A r).map f = subgroupDerivedSeries (A.map f) r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [subgroupDerivedSeries_succ, subgroupDerivedSeries_succ, Subgroup.map_commutator, ih]

theorem subgroupDerivedSeries_mono {A B : Subgroup H} (h : A ≤ B) (r : ℕ) :
    subgroupDerivedSeries A r ≤ subgroupDerivedSeries B r := by
  induction r with
  | zero => exact h
  | succ r ih => exact Subgroup.commutator_mono ih ih

theorem subgroupDerivedSeries_succ_le (A : Subgroup H) (r : ℕ) :
    subgroupDerivedSeries A (r + 1) ≤ subgroupDerivedSeries A r := by
  rw [subgroupDerivedSeries_succ, Subgroup.commutator_le]
  intro x hx y hy
  rw [commutatorElement_def]
  exact (subgroupDerivedSeries A r).mul_mem ((subgroupDerivedSeries A r).mul_mem
    ((subgroupDerivedSeries A r).mul_mem hx hy) ((subgroupDerivedSeries A r).inv_mem hx))
    ((subgroupDerivedSeries A r).inv_mem hy)

theorem subgroupDerivedSeries_le_self (A : Subgroup H) (r : ℕ) :
    subgroupDerivedSeries A r ≤ A := by
  induction r with
  | zero => exact le_rfl
  | succ r ih => exact (subgroupDerivedSeries_succ_le A r).trans ih

/-- The derived series of `A` inside `H` is the image of the derived series of the group `A`. -/
theorem subgroupDerivedSeries_eq_map (A : Subgroup H) (r : ℕ) :
    subgroupDerivedSeries A r = (derivedSeries A r).map A.subtype := by
  induction r with
  | zero =>
    show A = _
    rw [derivedSeries_zero, ← MonoidHom.range_eq_map, Subgroup.range_subtype]
  | succ r ih =>
    rw [subgroupDerivedSeries_succ, derivedSeries_succ, Subgroup.map_commutator, ← ih]

/-- An element of `K` lies in the commutator subgroup of the group `K` exactly when it lies in
the commutator subgroup `⁅K, K⁆` of `H`. -/
theorem mem_commutator_iff_mem_commutator (K : Subgroup H) {x : H} (hx : x ∈ K) :
    (⟨x, hx⟩ : K) ∈ commutator K ↔ x ∈ ⁅K, K⁆ := by
  have h := subgroupDerivedSeries_eq_map K 1
  rw [subgroupDerivedSeries_succ, subgroupDerivedSeries_zero, derivedSeries_one] at h
  rw [h]
  exact (Subgroup.mem_map_iff_mem K.subtype_injective).symm

end DerivedSeries

section Solvable

variable {Γ H Ψ : Type*} [Group Γ] [Fintype Γ] [Group H]

/-- Fixed points in an orbit with solvable stabiliser complements. A group `H` acts on a set `Ψ`
by `int`, and a finite group `Γ` acts on `Ψ` by `act`, compatibly with the endomorphisms `θ γ` of
`H`. Every base point `ψ` carries a subgroup `U ψ` of `H`, transported by `θ γ` and by
conjugation, that meets the stabiliser of `ψ` trivially and in which raising to the power
`|Γ| * n'` is the identity. If `U ψ₀` is solvable and every `act γ` moves `ψ₀` within its
`U ψ₀`-orbit, then some point of that orbit is fixed by all of `Γ`. -/
theorem exists_fixed_of_isSolvable (int : H → Ψ → Ψ) (hint_one : ∀ ψ, int 1 ψ = ψ)
    (hint_mul : ∀ g h ψ, int (g * h) ψ = int g (int h ψ))
    (act : Γ → Ψ → Ψ) (θ : Γ → H →* H)
    (hact_mul : ∀ γ δ ψ, act (γ * δ) ψ = act γ (act δ ψ))
    (hact_int : ∀ γ h ψ, act γ (int h ψ) = int (θ γ h) (act γ ψ))
    (U : Ψ → Subgroup H)
    (hU_act : ∀ γ ψ, ∀ x ∈ U ψ, θ γ x ∈ U (act γ ψ))
    (hU_int : ∀ g ψ x, x ∈ U (int g ψ) ↔ g⁻¹ * x * g ∈ U ψ)
    (hfree : ∀ ψ, ∀ x ∈ U ψ, int x ψ = ψ → x = 1)
    (n' : ℕ) (hexp : ∀ ψ, ∀ x ∈ U ψ, x ^ (Fintype.card Γ * n') = x)
    (ψ₀ : Ψ) (hsolv : Group.IsSolvable (U ψ₀))
    (u₀ : Γ → H) (hu₀ : ∀ γ, u₀ γ ∈ U ψ₀) (hψ₀ : ∀ γ, act γ ψ₀ = int (u₀ γ) ψ₀) :
    ∃ w ∈ U ψ₀, ∀ γ, act γ (int w ψ₀) = int w ψ₀ := by
  classical
  obtain ⟨N, hN⟩ := hsolv.solvable
  let F : ℕ → Ψ → Subgroup H := fun r ψ => subgroupDerivedSeries (U ψ) r
  let q : ∀ r ψ, H → Additive (Abelianization (subgroupDerivedSeries (U ψ) r)) := fun r ψ x =>
    if hx : x ∈ subgroupDerivedSeries (U ψ) r then Additive.ofMul (Abelianization.of ⟨x, hx⟩)
    else 0
  have hconj : ∀ g ψ, U (int g ψ) = (U ψ).map (MulAut.conj g).toMonoidHom := by
    intro g ψ
    ext x
    rw [hU_int, Subgroup.mem_map_equiv, MulAut.conj_symm_apply]
  refine exists_fixed_of_filtration
    (V := fun r ψ => Additive (Abelianization (subgroupDerivedSeries (U ψ) r)))
    int hint_one hint_mul act θ hact_mul hact_int F ?_ ?_ hfree q ?_ ?_ ψ₀ N ?_ n' ?_ u₀ hu₀ hψ₀
  · intro r γ ψ x hx
    have h1 : θ γ x ∈ (F r ψ).map (θ γ) := Subgroup.mem_map_of_mem _ hx
    rw [map_subgroupDerivedSeries] at h1
    refine subgroupDerivedSeries_mono ?_ r h1
    intro y hy
    obtain ⟨z, hz, rfl⟩ := Subgroup.mem_map.mp hy
    exact hU_act γ ψ z hz
  · intro r g ψ x
    change x ∈ subgroupDerivedSeries (U (int g ψ)) r ↔ g⁻¹ * x * g ∈ subgroupDerivedSeries (U ψ) r
    rw [hconj, ← map_subgroupDerivedSeries, Subgroup.mem_map_equiv, MulAut.conj_symm_apply]
  · intro r ψ x hx y hy
    have hx' : x ∈ subgroupDerivedSeries (U ψ) r := hx
    have hy' : y ∈ subgroupDerivedSeries (U ψ) r := hy
    have hxy : x * y ∈ subgroupDerivedSeries (U ψ) r := Subgroup.mul_mem _ hx hy
    simp only [q, hx', hy', hxy, ↓reduceDIte]
    rw [← ofMul_mul, ← map_mul]
    rfl
  · intro r ψ x
    change x ∈ subgroupDerivedSeries (U ψ) (r + 1) ↔ x ∈ subgroupDerivedSeries (U ψ) r ∧ _
    constructor
    · intro hx
      have hx' := subgroupDerivedSeries_succ_le _ r hx
      refine ⟨hx', ?_⟩
      simp only [q, hx', ↓reduceDIte]
      rw [ofMul_eq_zero, ← MonoidHom.mem_ker, Abelianization.ker_of,
        mem_commutator_iff_mem_commutator]
      exact hx
    · rintro ⟨hx, hq⟩
      simp only [q, hx, ↓reduceDIte] at hq
      rw [ofMul_eq_zero, ← MonoidHom.mem_ker, Abelianization.ker_of,
        mem_commutator_iff_mem_commutator] at hq
      exact hq
  · change subgroupDerivedSeries (U ψ₀) N = ⊥
    rw [subgroupDerivedSeries_eq_map, hN, Subgroup.map_bot]
  · intro r ψ v
    obtain ⟨a, rfl⟩ : ∃ a, Additive.ofMul a = v := ⟨v.toMul, rfl⟩
    refine QuotientGroup.induction_on a fun y => ?_
    change (Fintype.card Γ * n') • Additive.ofMul (Abelianization.of y) =
      Additive.ofMul (Abelianization.of y)
    rw [← ofMul_pow, ← map_pow]
    congr 2
    apply Subtype.ext
    rw [Subgroup.coe_pow]
    exact hexp ψ y (subgroupDerivedSeries_le_self (U ψ) r y.2)

end Solvable

end Langlands.GroupTheory
