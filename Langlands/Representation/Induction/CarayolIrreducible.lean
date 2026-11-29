import Langlands.Representation.Induction.CarayolSupport

/-!
# Irreducibility and uniqueness for compact induction from a type

Let `H` be an open subgroup of a topological group `G`, `J ≤ H` a compact open subgroup and
`ρ` a finite-dimensional smooth representation of `J`. Assume every element of `G` intertwining
`ρ` with itself lies in `H`. Let `Λ` be an irreducible smooth representation of `H` that
contains `ρ` and is a quotient of a direct sum of copies of `ρ` via `typeSum`.

* `isIrreducible_compactInduced`: `c-Ind_H^G Λ` is irreducible. This is the irreducibility in
  Bushnell–Kutzko 1993, (6.2.2).
* `nonempty_equiv_of_compactInduced_equiv`: an irreducible `Λ'` with the same property and
  `c-Ind_H^G Λ ≅ c-Ind_H^G Λ'` is equivalent to `Λ`. This is the uniqueness in Bushnell–Kutzko
  1993, (6.2.2).

Both proofs use the support lemma `eq_unitFunction` (module
`Langlands.Representation.Induction.CarayolSupport`), a criterion on the type `(J, ρ)` that the
Library uses in place of the sources' arguments. Bushnell–Kutzko obtain irreducibility from
Carayol 1984, Proposition 1.5, a disjointness test on the restrictions of `Λ` and its conjugates
to `H ∩ gHg⁻¹`, and uniqueness from their (6.1.2).
-/

noncomputable section
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.Induction.Carayol

open Langlands.BushnellKutzko

universe uG uW uV uV'

section Evaluation

variable {G : Type uG} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (H : Subgroup G) {V : Type uV} [AddCommGroup V] [Module ℂ V] (Λ : Representation ℂ H V)

/-- Evaluation of compactly induced functions at a point, as a linear map. -/
def evalLinear (y : G) : CompactFunctions H Λ →ₗ[ℂ] V where
  toFun f := eval H Λ f.1 y
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem evalLinear_apply (y : G) (f : CompactFunctions H Λ) :
    evalLinear H Λ y f = eval H Λ f.1 y :=
  rfl

/-- Covariance of compactly induced functions under left translation by `H`. -/
theorem eval_mul_left (f : CompactFunctions H Λ) (h : H) (y : G) :
    eval H Λ f.1 ((h : G) * y) = Λ h (eval H Λ f.1 y) :=
  f.1.1.2 h y

/-- Evaluation at `1` is an `H`-equivariant map `c-Ind_H^G Λ → Λ`. -/
def evalOne : Representation.IntertwiningMap ((compactInduced H Λ).comp H.subtype) Λ :=
  (evalLinear H Λ 1).intertwiningMap_of_isIntertwiningMap _ _ (by
    intro h f
    change eval H Λ f.1 (1 * (h : G)) = Λ h (eval H Λ f.1 1)
    rw [one_mul, ← eval_mul_left, mul_one])

theorem evalOne_apply (f : CompactFunctions H Λ) : evalOne H Λ f = eval H Λ f.1 1 :=
  rfl

/-- A subrepresentation of `c-Ind_H^G Λ` containing every unit function is everything. -/
theorem eq_top_of_unitFunction_mem (hH : IsOpen (H : Set G)) (hΛ : IsSmooth Λ)
    (S : Subrepresentation (compactInduced H Λ))
    (hS : ∀ v, unitFunction H hH Λ hΛ v ∈ S) : S = ⊤ := by
  apply top_unique
  intro f _
  rw [← cosetSum_unitMap H hH Λ hΛ f, cosetSum_apply]
  apply finsum_induction (fun x => x ∈ S.toSubmodule) S.toSubmodule.zero_mem
    (fun _ _ => S.toSubmodule.add_mem)
  intro q
  obtain ⟨x, rfl⟩ := Quotient.exists_rep q
  exact S.apply_mem_toSubmodule x⁻¹ (hS (eval H Λ f.1 x))

/-- The values at `1` of a nonzero subrepresentation of `c-Ind_H^G Λ` exhaust an irreducible
`Λ`. -/
theorem exists_mem_eval_one_eq (hΛi : Λ.IsIrreducible)
    (X : Subrepresentation (compactInduced H Λ)) (hX : X ≠ ⊥) (v : V) :
    ∃ f ∈ X, eval H Λ f.1 1 = v := by
  let E : Subrepresentation Λ :=
    { toSubmodule := X.toSubmodule.map (evalLinear H Λ 1)
      apply_mem_toSubmodule := by
        rintro h _ ⟨f, hf, rfl⟩
        exact ⟨compactInduced H Λ h f, X.apply_mem_toSubmodule _ hf,
          LinearMap.congr_fun ((evalOne H Λ).isIntertwining' h) f⟩ }
  obtain ⟨f, hfX, hf0⟩ : ∃ f ∈ X, f ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hX (eq_bot_iff.mpr fun f hf => (Submodule.mem_bot ℂ).mpr (hcon f hf))
  obtain ⟨y, hy⟩ : ∃ y, eval H Λ f.1 y ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hf0 (compactFunctions_ext H Λ hcon)
  have hE : E ≠ ⊥ := by
    intro hE
    apply hy
    have hmem : eval H Λ f.1 y ∈ E.toSubmodule := by
      refine ⟨compactInduced H Λ y f, X.apply_mem_toSubmodule y hfX, ?_⟩
      change eval H Λ f.1 (1 * y) = eval H Λ f.1 y
      rw [one_mul]
    rw [hE] at hmem
    exact (Submodule.mem_bot ℂ).mp hmem
  have hEtop : E = ⊤ := (eq_bot_or_eq_top E).resolve_left hE
  have hv : v ∈ E.toSubmodule := by
    rw [hEtop]
    exact Submodule.mem_top
  obtain ⟨f', hf', hf'v⟩ := hv
  exact ⟨f', hf', hf'v⟩

end Evaluation

section Irreducible

variable {G : Type uG} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {H J : Subgroup G} (hJH : J ≤ H)
  {W : Type uW} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
  {V : Type uV} [AddCommGroup V] [Module ℂ V]
  {ρ : Representation ℂ J W} {Λ : Representation ℂ H V}

omit [TopologicalSpace G] [IsTopologicalGroup G] [FiniteDimensional ℂ W] in
theorem exists_apply_ne_zero {φ₀ : TypeMaps hJH ρ Λ} (hφ₀ : φ₀ ≠ 0) : ∃ w, φ₀ w ≠ 0 := by
  by_contra hcon
  push Not at hcon
  exact hφ₀ (Representation.IntertwiningMap.ext (LinearMap.ext hcon))

/-- **Irreducibility of compact induction** (the irreducibility in Bushnell–Kutzko 1993,
(6.2.2), proved here from the support lemma `eq_unitFunction` instead of Carayol 1984,
Proposition 1.5). -/
theorem isIrreducible_compactInduced (hH : IsOpen (H : Set G)) (hJ : IsOpen (J : Set G))
    (hJc : IsCompact (J : Set G)) (hρ : IsSmooth ρ) (hint : ∀ x, Intertwines ρ ρ x → x ∈ H)
    (hΛ : IsSmooth Λ) (hΛi : Λ.IsIrreducible)
    (hsurj : Function.Surjective (typeSum hJH ρ Λ)) (φ₀ : TypeMaps hJH ρ Λ) (hφ₀ : φ₀ ≠ 0) :
    (compactInduced H Λ).IsIrreducible := by
  classical
  obtain ⟨w₀, hw₀⟩ := exists_apply_ne_zero hJH hφ₀
  have hunit_ne : unitFunction H hH Λ hΛ (φ₀ w₀) ≠ 0 := by
    intro h
    apply hw₀
    rw [← eval_unitFunction_one H hH Λ hΛ (φ₀ w₀), h]
    rfl
  have key : ∀ X : Subrepresentation (compactInduced H Λ), X ≠ ⊥ → X = ⊤ := by
    intro X hX
    let e : X.toSubmodule →ₗ[ℂ] V := evalLinear H Λ 1 ∘ₗ X.toSubmodule.subtype
    have he : Function.Surjective e := fun v => by
      obtain ⟨f, hf, rfl⟩ := exists_mem_eval_one_eq H Λ hΛi X hX v
      exact ⟨⟨f, hf⟩, rfl⟩
    obtain ⟨s, hs⟩ := LinearMap.exists_rightInverse_of_surjective e
      (LinearMap.range_eq_top.mpr he)
    let ψ₀ : W →ₗ[ℂ] CompactFunctions H Λ := X.toSubmodule.subtype ∘ₗ s ∘ₗ φ₀.toLinearMap
    have hψ₀X : ∀ w, ψ₀ w ∈ X.toSubmodule := fun w => (s (φ₀ w)).2
    have hψ₀1 : ∀ w, eval H Λ (ψ₀ w).1 1 = φ₀ w := fun w => LinearMap.congr_fun hs (φ₀ w)
    obtain ⟨K, hK⟩ := exists_openSubgroup_forall_apply_eq (compactInduced H Λ)
      (compactInduced_smooth H Λ) ψ₀
    have : CompactSpace J := isCompact_iff_compactSpace.mp hJc
    let N : Subgroup J := ρ.ker ⊓ K.toSubgroup.comap J.subtype
    have hNo : IsOpen (N : Set J) := by
      rw [Subgroup.coe_inf, Subgroup.coe_comap]
      exact (isOpen_ker ρ hρ).inter (K.isOpen.preimage continuous_subtype_val)
    have hL : ∀ n ∈ N, ∀ w, ψ₀ (ρ n w) = ((compactInduced H Λ).comp J.subtype) n (ψ₀ w) := by
      intro n hn w
      obtain ⟨h1, h2⟩ := Subgroup.mem_inf.mp hn
      rw [MonoidHom.mem_ker.mp h1]
      exact (hK _ h2 w).symm
    obtain ⟨Ψ, hΨX, hΨP⟩ :=
      exists_average ρ ((compactInduced H Λ).comp J.subtype) N hNo ψ₀ hL
    let P : Representation.IntertwiningMap ((compactInduced H Λ).comp J.subtype)
        (Λ.comp (Subgroup.inclusion hJH)) :=
      (evalLinear H Λ 1).intertwiningMap_of_isIntertwiningMap _ _ (fun j f =>
        LinearMap.congr_fun ((evalOne H Λ).isIntertwining' (Subgroup.inclusion hJH j)) f)
    have hPL : ∀ j w, P (ψ₀ (ρ j w)) = Λ.comp (Subgroup.inclusion hJH) j (P (ψ₀ w)) := by
      intro j w
      change eval H Λ (ψ₀ (ρ j w)).1 1 = Λ (Subgroup.inclusion hJH j) (eval H Λ (ψ₀ w).1 1)
      rw [hψ₀1, hψ₀1]
      exact LinearMap.congr_fun (φ₀.isIntertwining' j) w
    have hΨ1 : ∀ w, eval H Λ (Ψ w).1 1 = φ₀ w := fun w => (hΨP _ P hPL w).trans (hψ₀1 w)
    have hunitX : ∀ w, unitFunction H hH Λ hΛ (φ₀ w) ∈ X.toSubmodule := by
      intro w
      have h := eq_unitFunction hJH hH hΛ hJ hJc hρ hint hsurj Ψ w
      rw [hΨ1] at h
      rw [← h]
      exact hΨX X.toSubmodule (fun g u hu => X.apply_mem_toSubmodule (g : G) hu) hψ₀X w
    let S : Subrepresentation Λ :=
      { toSubmodule := X.toSubmodule.comap (unitMap H hH Λ hΛ).toLinearMap
        apply_mem_toSubmodule := by
          intro h v hv
          have h2 : unitMap H hH Λ hΛ (Λ h v) = compactInduced H Λ (h : G) (unitMap H hH Λ hΛ v) :=
            LinearMap.congr_fun ((unitMap H hH Λ hΛ).isIntertwining' h) v
          change unitMap H hH Λ hΛ (Λ h v) ∈ X.toSubmodule
          rw [h2]
          exact X.apply_mem_toSubmodule (h : G) hv }
    have hS : S = ⊤ := by
      refine (eq_bot_or_eq_top S).resolve_left fun hS => hw₀ ?_
      have hmem : φ₀ w₀ ∈ S.toSubmodule := hunitX w₀
      rw [hS] at hmem
      exact (Submodule.mem_bot ℂ).mp hmem
    refine eq_top_of_unitFunction_mem H Λ hH hΛ X fun v => ?_
    have hv : v ∈ S.toSubmodule := by
      rw [hS]
      exact Submodule.mem_top
    exact hv
  refine { exists_pair_ne := ⟨⊥, ⊤, ?_⟩, eq_bot_or_eq_top := fun X => ?_ }
  · intro h
    apply hunit_ne
    have hmem : unitFunction H hH Λ hΛ (φ₀ w₀) ∈
        (⊤ : Subrepresentation (compactInduced H Λ)).toSubmodule := Submodule.mem_top
    rw [← h] at hmem
    exact (Submodule.mem_bot ℂ).mp hmem
  · by_cases hX : X = ⊥
    · exact Or.inl hX
    · exact Or.inr (key X hX)

/-- **Uniqueness of the inducing representation** (the uniqueness in Bushnell–Kutzko 1993,
(6.2.2), proved here from the support lemma `eval_eq_zero_of_notMem` instead of their (6.1.2)).
If `c-Ind_H^G Λ ≅ c-Ind_H^G Λ'` for irreducible `Λ`, `Λ'` containing `ρ`, then `Λ ≅ Λ'`. -/
theorem nonempty_equiv_of_compactInduced_equiv
    {V' : Type uV'} [AddCommGroup V'] [Module ℂ V'] {Λ' : Representation ℂ H V'}
    (hH : IsOpen (H : Set G)) (hJ : IsOpen (J : Set G))
    (hJc : IsCompact (J : Set G)) (hρ : IsSmooth ρ) (hint : ∀ x, Intertwines ρ ρ x → x ∈ H)
    (hΛ : IsSmooth Λ) (hΛi : Λ.IsIrreducible) (φ₀ : TypeMaps hJH ρ Λ) (hφ₀ : φ₀ ≠ 0)
    (hΛ'i : Λ'.IsIrreducible) (hsurj' : Function.Surjective (typeSum hJH ρ Λ'))
    (e : (compactInduced H Λ).Equiv (compactInduced H Λ')) :
    Nonempty (Λ.Equiv Λ') := by
  classical
  obtain ⟨w₀, hw₀⟩ := exists_apply_ne_zero hJH hφ₀
  let U := unitMap H hH Λ hΛ
  have hU : ∀ (h : H) (v : V), U (Λ h v) = compactInduced H Λ (h : G) (U v) := fun h v =>
    LinearMap.congr_fun (U.isIntertwining' h) v
  have he : ∀ (g : G) (f : CompactFunctions H Λ),
      e (compactInduced H Λ g f) = compactInduced H Λ' g (e f) := fun g f =>
    LinearMap.congr_fun (e.toIntertwiningMap.isIntertwining' g) f
  let Φ : ρ.IntertwiningMap ((compactInduced H Λ').comp J.subtype) :=
    (e.toLinearMap ∘ₗ U.toLinearMap ∘ₗ φ₀.toLinearMap).intertwiningMap_of_isIntertwiningMap _ _
      (by
        intro j w
        have h1 : φ₀ (ρ j w) = Λ (Subgroup.inclusion hJH j) (φ₀ w) :=
          LinearMap.congr_fun (φ₀.isIntertwining' j) w
        change e (U (φ₀ (ρ j w))) = compactInduced H Λ' (j : G) (e (U (φ₀ w)))
        rw [h1, hU, he]
        rfl)
  let S : Subrepresentation Λ :=
    { toSubmodule :=
        { carrier := {v | ∀ y, y ∉ H → eval H Λ' (e (U v)).1 y = 0}
          add_mem' := by
            intro a b ha hb y hy
            change evalLinear H Λ' y (e (U (a + b))) = 0
            rw [map_add, map_add, map_add]
            change eval H Λ' (e (U a)).1 y + eval H Λ' (e (U b)).1 y = 0
            rw [ha y hy, hb y hy, add_zero]
          zero_mem' := by
            intro y _
            change evalLinear H Λ' y (e.toIntertwiningMap (U 0)) = 0
            simp only [map_zero]
          smul_mem' := by
            intro c v hv y hy
            change evalLinear H Λ' y (e (U (c • v))) = 0
            rw [map_smul, map_smul, map_smul]
            change c • eval H Λ' (e (U v)).1 y = 0
            rw [hv y hy, smul_zero] }
      apply_mem_toSubmodule := by
        intro h v hv
        have hv' : ∀ y, y ∉ H → eval H Λ' (e (U v)).1 y = 0 := hv
        show ∀ y, y ∉ H → eval H Λ' (e (U (Λ h v))).1 y = 0
        intro y hy
        rw [hU, he, eval_compactInduced]
        exact hv' (y * h) (fun hyh => hy ((H.mul_mem_cancel_right h.2).mp hyh)) }
  have hS : S = ⊤ := by
    refine (eq_bot_or_eq_top S).resolve_left fun hS => hw₀ ?_
    have hmem : φ₀ w₀ ∈ S.toSubmodule := fun y hy =>
      eval_eq_zero_of_notMem hJH hJ hJc hρ hint hsurj' Φ w₀ hy
    rw [hS] at hmem
    exact (Submodule.mem_bot ℂ).mp hmem
  let T : Λ.IntertwiningMap Λ' :=
    (evalLinear H Λ' 1 ∘ₗ e.toLinearMap ∘ₗ U.toLinearMap).intertwiningMap_of_isIntertwiningMap
      _ _ (by
        intro h v
        change eval H Λ' (e (U (Λ h v))).1 1 = Λ' h (eval H Λ' (e (U v)).1 1)
        rw [hU, he, eval_compactInduced, one_mul, ← eval_mul_left, mul_one])
  have hinj : Function.Injective T := by
    refine (injective_iff_map_eq_zero T).mpr fun v hv => ?_
    have hzero : e (U v) = 0 := by
      refine compactFunctions_ext H Λ' fun y => ?_
      by_cases hy : y ∈ H
      · have h1 := eval_mul_left H Λ' (e (U v)) ⟨y, hy⟩ 1
        rw [mul_one] at h1
        refine h1.trans ?_
        change Λ' ⟨y, hy⟩ (T v) = 0
        rw [hv, map_zero]
      · have hvS : v ∈ S.toSubmodule := by
          rw [hS]
          exact Submodule.mem_top
        exact hvS y hy
    have hUv : U v = 0 := by
      have h2 := congrArg e.symm hzero
      rw [Representation.Equiv.symm_apply_apply] at h2
      exact h2.trans (map_zero e.symm.toIntertwiningMap)
    rw [← eval_unitFunction_one H hH Λ hΛ v]
    change eval H Λ (U v).1 1 = 0
    rw [hUv]
    rfl
  have hT : T ≠ 0 := by
    intro hT
    apply hw₀
    apply hinj
    rw [hT, map_zero]
    rfl
  have hsurjT : Function.Surjective T :=
    (Representation.IsIrreducible.surjective_or_eq_zero T).resolve_right hT
  exact ⟨Representation.Equiv.mk (LinearEquiv.ofBijective T.toLinearMap ⟨hinj, hsurjT⟩)
    (fun g => LinearMap.ext fun v => LinearMap.congr_fun (T.isIntertwining' g) v)⟩

end Irreducible

end Langlands.Induction.Carayol
