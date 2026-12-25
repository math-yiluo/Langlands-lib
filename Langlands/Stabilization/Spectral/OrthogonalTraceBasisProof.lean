import Langlands.Stabilization.Spectral.OrthogonalTraceBasis

/-! # Finiteness under orthogonal change of elliptic basis

The theorem `orthogonal_change` proves `OrthogonalStatement`: the finite
coordinate change between two algebraic bases represents the traces, and for
orthogonal bases finiteness at a fixed type and label, and the orbit block
conditions, pass from one basis to the other. -/

noncomputable section
set_option autoImplicit false
open scoped InnerProductSpace
open Module MulAction

namespace Langlands.Stabilization.Spectral.TraceBasis

universe x t i j e c g

variable {X : Type x} {T : Type t} {I : Type i} {J : Type j}
  {E : Type e} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {U : T → X → Prop} {L : X → E →ₗ[ℂ] ℂ} {P : Basis I ℂ E} {Q : Basis J ℂ E}

private theorem column_eq (P : Basis I ℂ E) (Q : Basis J ℂ E) (i : I) :
    column (coordinates P Q) i = Q.repr (P i) := by
  change Q.repr (P.repr.symm (Finsupp.single i 1)) = _
  rw [P.repr_symm_single, one_smul]

/-- Expanding `P i` in the basis `Q` and applying `L f` gives the finite trace
identity. No orthogonality is needed. -/
theorem represents_coordinates (L : X → E →ₗ[ℂ] ℂ) (P : Basis I ℂ E) (Q : Basis J ℂ E) :
    Represents (tests L P) (tests L Q) (coordinates P Q) := by
  intro i f
  rw [column_eq]
  change L f (P i) = _
  conv_lhs => rw [← Q.linearCombination_repr (P i)]
  rw [Finsupp.linearCombination_apply, Finsupp.sum, map_sum, Finsupp.sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, smul_eq_mul]
  rfl

private theorem repr_ne_iff (hp : Pairwise fun i k => ⟪P i, P k⟫_ℂ = 0) (i : I) (x : E) :
    P.repr x i ≠ 0 ↔ ⟪P i, x⟫_ℂ ≠ 0 := by
  have he : ⟪P i, x⟫_ℂ = P.repr x i * ⟪P i, P i⟫_ℂ := by
    conv_lhs => rw [← P.linearCombination_repr x]
    rw [Finsupp.linearCombination_apply, Finsupp.sum, inner_sum, Finset.sum_eq_single i]
    · exact inner_smul_right _ _ _
    · intro k _ hk
      rw [inner_smul_right, hp hk.symm, mul_zero]
    · intro hi
      rw [Finsupp.notMem_support_iff.mp hi, zero_smul, inner_zero_right]
  rw [he, mul_ne_zero_iff]
  exact ⟨fun h => ⟨h, inner_self_ne_zero.mpr (P.ne_zero i)⟩, And.left⟩

/-- A visible vector has a visible neighbour in the other orthogonal basis. -/
private theorem visible_neighbour (hp : Pairwise fun i k => ⟪P i, P k⟫_ℂ = 0)
    {j : J} {t : T} (hj : j ∈ visible U (tests L Q) t) :
    ∃ i ∈ visible U (tests L P) t, ⟪P i, Q j⟫_ℂ ≠ 0 := by
  obtain ⟨f, hf, hv⟩ := hj
  rw [represents_coordinates L Q P j f, column_eq, Finsupp.sum] at hv
  obtain ⟨i, hi, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero hv
  exact ⟨i, ⟨f, hf, right_ne_zero_of_mul h⟩, (repr_ne_iff hp i _).mp (Finsupp.mem_support_iff.mp hi)⟩

private theorem fixed_label (hp : Pairwise fun i k => ⟪P i, P k⟫_ℂ = 0)
    (hq : Pairwise fun j l => ⟪Q j, Q l⟫_ℂ = 0)
    {C : Type c} {p : I → C} {q : J → C} (hc : ∀ i j, ⟪P i, Q j⟫_ℂ ≠ 0 → p i = q j)
    {t : T} {μ : C} (h : {i | i ∈ visible U (tests L P) t ∧ p i = μ}.Finite) :
    {j | j ∈ visible U (tests L Q) t ∧ q j = μ}.Finite := by
  refine (h.biUnion fun i _ => (Q.repr (P i)).support.finite_toSet).subset ?_
  rintro j ⟨hj, he⟩
  obtain ⟨i, hi, hne⟩ := visible_neighbour hp hj
  have hiμ : i ∈ {k | k ∈ visible U (tests L P) t ∧ p k = μ} := ⟨hi, (hc i j hne).trans he⟩
  refine Set.mem_biUnion hiμ ?_
  exact Finsupp.mem_support_iff.mpr ((repr_ne_iff hq j _).mpr (inner_eq_zero_symm.not.mpr hne))

section Orbits

variable {Γ : Type g} [Group Γ] [MulAction Γ I] [MulAction Γ J]

private theorem orbit_sources (hp : Pairwise fun i k => ⟪P i, P k⟫_ℂ = 0)
    (hq : Pairwise fun j l => ⟪Q j, Q l⟫_ℂ = 0)
    (he : ∀ γ : Γ, ∀ (i : I) (j : J), ⟪P (γ • i), Q (γ • j)⟫_ℂ = 0 ↔ ⟪P i, Q j⟫_ℂ = 0) :
    FiniteSources (orbit Γ) (orbit Γ) (coordinates P Q) := by
  intro d
  by_cases hd : ∃ j : J, orbit Γ j = d
  · obtain ⟨k, rfl⟩ := hd
    refine ((P.repr (Q k)).support.finite_toSet.image (orbit Γ)).subset ?_
    rintro _ ⟨i, j, rfl, hj, hcol⟩
    rw [column_eq] at hcol
    have hne : ⟪P i, Q j⟫_ℂ ≠ 0 := inner_eq_zero_symm.not.mpr ((repr_ne_iff hq j _).mp hcol)
    obtain ⟨γ, hγ⟩ := mem_orbit_iff.mp (show k ∈ orbit Γ j from hj.symm ▸ mem_orbit_self k)
    refine ⟨γ • i, Finsupp.mem_support_iff.mpr ((repr_ne_iff hp _ _).mpr ?_), orbit_smul γ i⟩
    rw [← hγ]
    exact (he γ i j).not.mpr hne
  · refine Set.finite_empty.subset ?_
    rintro _ ⟨_, j, _, hj, _⟩
    exact (hd ⟨j, hj⟩).elim

private theorem orbit_visible (hp : Pairwise fun i k => ⟪P i, P k⟫_ℂ = 0)
    (hs : FiniteSources (orbit Γ) (orbit Γ) (coordinates Q P))
    {t : T} (h : (orbit Γ '' visible U (tests L P) t).Finite) :
    (orbit Γ '' visible U (tests L Q) t).Finite := by
  refine (h.biUnion fun d _ => hs d).subset ?_
  rintro _ ⟨j, hj, rfl⟩
  obtain ⟨i, hi, hne⟩ := visible_neighbour hp hj
  refine Set.mem_biUnion (Set.mem_image_of_mem (orbit Γ) hi) ⟨j, i, rfl, rfl, ?_⟩
  rw [column_eq]
  exact (repr_ne_iff hp _ _).mpr hne

private theorem orbit_blocks {φ : I → X → ℂ}
    (h : ∀ t, (orbit Γ '' visible U φ t).Finite)
    (hd : ∀ i : I, ∃ t, ∀ γ : Γ, γ • i ∈ visible U φ t) : Blocks U φ (orbit Γ) := by
  classical
  refine ⟨h, ?_⟩
  intro b
  by_cases hb : ∃ i : I, orbit Γ i = b
  · obtain ⟨i, rfl⟩ := hb
    obtain ⟨t, ht⟩ := hd i
    refine ⟨{t}, fun k hk => ⟨t, Finset.mem_singleton_self _, ?_⟩⟩
    have hk' : k ∈ orbit Γ i := by
      rw [← hk]
      exact mem_orbit_self k
    obtain ⟨γ, rfl⟩ := mem_orbit_iff.mp hk'
    exact ht γ
  · exact ⟨∅, fun i hi => (hb ⟨i, hi⟩).elim⟩

end Orbits

/-- Orthogonal change of basis in the elliptic character space, after
Mœglin–Waldspurger, vol. 2, X.5.4, p. 1211, with the uniform orbit criterion. -/
theorem orthogonal_change : OrthogonalStatement.{x,t,i,j,e,c,g} := by
  intro X T I J E _ _ U L P Q hp hq
  refine ⟨represents_coordinates L P Q, ?_, ?_⟩
  · intro C p q hc t μ
    exact ⟨fixed_label hp hq hc,
      fixed_label hq hp fun j i hn => (hc i j (inner_eq_zero_symm.not.mpr hn)).symm⟩
  · intro Γ _ _ _ he hP hQ h
    have hs := orbit_sources hp hq he
    have ht := orbit_sources hq hp (Γ := Γ) fun γ j i =>
      inner_eq_zero_symm.trans ((he γ i j).trans inner_eq_zero_symm)
    exact ⟨orbit_blocks h hP, orbit_blocks (fun t => orbit_visible hp ht (h t)) hQ, hs, ht⟩

end Langlands.Stabilization.Spectral.TraceBasis
