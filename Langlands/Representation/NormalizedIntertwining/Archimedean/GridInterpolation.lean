import Langlands.MathlibBase

/-!
# Separately finite-dimensional functions are finite sums of products

Let `W` be a finite-dimensional space of complex functions on a set `X`. Then finitely many points
of `X` determine every function of `W`, through an interpolation formula
`v y = ∑_{x ∈ S} v x * e x y` with `e x ∈ W`. Applying this formula in each variable, a function
`Φ` on a finite product `∏_i X i` whose partial functions in the variable `i` all lie in a
finite-dimensional space `W i` is a finite sum of products `m ↦ a_t ∏_i w_{t,i}(m_i)` with
`w_{t,i} ∈ W i`. See the paired Markdown.
-/

noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean

universe u v

/-- Interpolation in a finite-dimensional space of functions: there are finitely many points `S`
and functions `e x ∈ W` with `v y = ∑_{x ∈ S} v x * e x y` for every `v ∈ W`. -/
theorem exists_finset_interpolation {X : Type*} (W : Submodule ℂ (X → ℂ))
    [FiniteDimensional ℂ W] :
    ∃ (S : Finset X) (e : X → X → ℂ), (∀ x, e x ∈ W) ∧
      ∀ v ∈ W, ∀ y, v y = ∑ x ∈ S, v x * e x y := by
  classical
  let r : ∀ S : Finset X, W →ₗ[ℂ] (S → ℂ) := fun S =>
    { toFun := fun v x => (v : X → ℂ) x
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hex : ∃ n, ∃ S : Finset X, Module.finrank ℂ (LinearMap.ker (r S)) = n := ⟨_, ∅, rfl⟩
  obtain ⟨S, hS⟩ := Nat.find_spec hex
  have hmin : ∀ S' : Finset X, Nat.find hex ≤ Module.finrank ℂ (LinearMap.ker (r S')) :=
    fun S' => Nat.find_min' hex ⟨S', rfl⟩
  have hker : LinearMap.ker (r S) = ⊥ := by
    by_contra hne
    obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    obtain ⟨y, hy⟩ : ∃ y, (v : X → ℂ) y ≠ 0 := by
      by_contra h
      push Not at h
      exact hv0 (Subtype.ext (funext h))
    have hlt : LinearMap.ker (r (insert y S)) < LinearMap.ker (r S) := by
      refine lt_of_le_of_ne (fun u hu => ?_) (fun heq => ?_)
      · rw [LinearMap.mem_ker] at hu ⊢
        funext x
        exact congrFun hu ⟨x, Finset.mem_insert_of_mem x.2⟩
      · have hv' : v ∈ LinearMap.ker (r (insert y S)) := heq ▸ hv
        rw [LinearMap.mem_ker] at hv'
        exact hy (congrFun hv' ⟨y, Finset.mem_insert_self y S⟩)
    have h1 := Submodule.finrank_lt_finrank_of_lt hlt
    have h2 := hmin (insert y S)
    omega
  obtain ⟨L, hL⟩ := LinearMap.exists_leftInverse_of_injective (r S) hker
  let e : X → X → ℂ := fun x =>
    if hx : x ∈ S then (L (Pi.single ⟨x, hx⟩ 1) : X → ℂ) else 0
  refine ⟨S, e, fun x => ?_, fun v hv y => ?_⟩
  · by_cases hx : x ∈ S
    · simp only [e, hx, ↓reduceDIte]
      exact (L _).2
    · simp only [e, hx, ↓reduceDIte]
      exact W.zero_mem
  · have h1 : (⟨v, hv⟩ : W) = L (r S ⟨v, hv⟩) := by
      rw [← LinearMap.comp_apply, hL, LinearMap.id_apply]
    have h2 : r S ⟨v, hv⟩ = ∑ x : S, v x • Pi.single x (1 : ℂ) := by
      funext z
      simp [r, Finset.sum_apply, Pi.single_apply]
    have h3 := congrFun (congrArg Subtype.val h1) y
    rw [h2, map_sum, Submodule.coe_sum, Finset.sum_apply] at h3
    simp only [map_smul, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul] at h3
    rw [h3, ← Finset.sum_coe_sort S]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [e, x.2, ↓reduceDIte, Subtype.coe_eta]

/-- Grid interpolation with given interpolation data `(S i, e i)` of the coordinate spaces
`W i`: a function whose partial functions lie in the `W i` is determined by its values on the
grid `∏_i S i`. -/
theorem grid_interpolation {ι : Type*} [Fintype ι] [DecidableEq ι] {X : ι → Type*}
    (W : ∀ i, Submodule ℂ (X i → ℂ)) (S : ∀ i, Finset (X i)) (e : ∀ i, X i → X i → ℂ)
    (hint : ∀ i, ∀ v ∈ W i, ∀ y, v y = ∑ x ∈ S i, v x * e i x y)
    (Φ : (∀ i, X i) → ℂ)
    (hΦ : ∀ i (m : ∀ i, X i), (fun x => Φ (Function.update m i x)) ∈ W i) (m : ∀ i, X i) :
    Φ m = ∑ p ∈ Fintype.piFinset S, Φ p * ∏ i, e i (p i) (m i) := by
  classical
  have hP : ∀ j m, Φ m = ∑ x ∈ S j, Φ (Function.update m j x) * e j x (m j) := by
    intro j m
    have := hint j _ (hΦ j m) (m j)
    rwa [Function.update_eq_self] at this
  have key : ∀ J : Finset ι, ∀ m,
      Φ m = ∑ p ∈ Fintype.piFinset (fun i => if i ∈ J then S i else {m i}),
        Φ p * ∏ i ∈ J, e i (p i) (m i) := by
    intro J
    induction J using Finset.induction_on with
    | empty => intro m; simp [Fintype.piFinset_singleton]
    | insert j J hj ih =>
      intro m
      have h2 : ∀ x ∈ S j, Φ (Function.update m j x) * e j x (m j) =
          ∑ p ∈ Fintype.piFinset
              (fun i => if i ∈ J then S i else {Function.update m j x i}),
            Φ p * ∏ i ∈ insert j J, e i (p i) (m i) := by
        intro x _
        rw [ih (Function.update m j x), Finset.sum_mul]
        refine Finset.sum_congr rfl fun p hp => ?_
        rw [Fintype.mem_piFinset] at hp
        have hpj : p j = x := by simpa [hj] using hp j
        rw [Finset.prod_insert hj, hpj, mul_assoc, mul_comm (e j x (m j))]
        congr 2
        refine Finset.prod_congr rfl fun i hi => ?_
        rw [Function.update_of_ne (ne_of_mem_of_not_mem hi hj)]
      rw [hP j m, Finset.sum_congr rfl h2,
        Finset.sum_comm' (t' := Fintype.piFinset fun i => if i ∈ insert j J then S i else {m i})
          (s' := fun p => {p j})]
      · simp only [Finset.sum_singleton]
      · intro x p
        simp only [Fintype.mem_piFinset, Finset.mem_singleton]
        constructor
        · rintro ⟨hx, hp⟩
          have hpj : p j = x := by simpa [hj] using hp j
          refine ⟨hpj.symm, fun i => ?_⟩
          by_cases hij : i = j
          · subst hij; simp [hpj, hx]
          · have := hp i
            by_cases hiJ : i ∈ J
            · rw [ite_eq_left hiJ] at this
              rwa [ite_eq_left (Finset.mem_insert_of_mem hiJ)]
            · rw [ite_eq_right hiJ, Function.update_of_ne hij] at this
              rwa [ite_eq_right (by simp [hij, hiJ])]
        · rintro ⟨rfl, hp⟩
          refine ⟨by simpa using hp j, fun i => ?_⟩
          by_cases hij : i = j
          · subst hij; simp [hj]
          · have := hp i
            by_cases hiJ : i ∈ J
            · rw [ite_eq_left (Finset.mem_insert_of_mem hiJ)] at this
              rwa [ite_eq_left hiJ]
            · rw [ite_eq_right (by simp [hij, hiJ])] at this
              rwa [ite_eq_right hiJ, Function.update_of_ne hij]
  simpa using key Finset.univ m

/-- Grid interpolation: a function on a finite product whose partial functions in each variable
`i` lie in a finite-dimensional space `W i` is the grid sum
`Φ m = ∑_{p ∈ s} Φ p * ∏_i e i (p i) (m i)` with `e i x ∈ W i`. -/
theorem exists_grid_interpolation {ι : Type*} [Fintype ι] [DecidableEq ι] {X : ι → Type*}
    (W : ∀ i, Submodule ℂ (X i → ℂ)) [∀ i, FiniteDimensional ℂ (W i)]
    (Φ : (∀ i, X i) → ℂ)
    (hΦ : ∀ i (m : ∀ i, X i), (fun x => Φ (Function.update m i x)) ∈ W i) :
    ∃ (s : Finset (∀ i, X i)) (e : ∀ i, X i → X i → ℂ), (∀ i x, e i x ∈ W i) ∧
      ∀ m, Φ m = ∑ p ∈ s, Φ p * ∏ i, e i (p i) (m i) := by
  classical
  choose S e he hint using fun i => exists_finset_interpolation (W i)
  exact ⟨Fintype.piFinset S, e, he, grid_interpolation W S e hint Φ hΦ⟩

/-- A function on a finite product whose partial functions in each variable `i` lie in a
finite-dimensional space `W i` is a finite sum of products `m ↦ a t * ∏_i w t i (m i)` with
`w t i ∈ W i`. -/
theorem exists_sum_prod_of_separately_mem {ι : Type u} [Fintype ι] [DecidableEq ι]
    {X : ι → Type v} (W : ∀ i, Submodule ℂ (X i → ℂ)) [∀ i, FiniteDimensional ℂ (W i)]
    (Φ : (∀ i, X i) → ℂ)
    (hΦ : ∀ i (m : ∀ i, X i), (fun x => Φ (Function.update m i x)) ∈ W i) :
    ∃ (T : Type (max u v)) (_ : Fintype T) (a : T → ℂ) (w : T → ∀ i, X i → ℂ),
      (∀ t i, w t i ∈ W i) ∧ ∀ m, Φ m = ∑ t, a t * ∏ i, w t i (m i) := by
  obtain ⟨s, e, he, hs⟩ := exists_grid_interpolation W Φ hΦ
  refine ⟨s, inferInstance, fun p => Φ p.1, fun p i => e i (p.1 i), fun p i => he i _,
    fun m => ?_⟩
  rw [hs m, ← Finset.sum_coe_sort s]

end Langlands.NormalizedIntertwining.Archimedean
