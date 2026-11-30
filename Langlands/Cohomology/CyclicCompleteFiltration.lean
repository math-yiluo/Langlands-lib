import Langlands.Cohomology.HerbrandQuotient

/-! # Cohomology of finite cyclic groups with complete filtrations -/

namespace Langlands.Cohomology.CyclicFiltration

open CategoryTheory groupCohomology Langlands.Cohomology.Herbrand

universe u

section Approximation

variable {R : Type*} [Ring R] {X : Type*} [AddCommGroup X] [Module R X]

/-- Successive approximation along a separated complete filtration. -/
theorem mem_range_of_approx (V : ℕ → Submodule R X)
    (hsep : ∀ x, (∀ n, x ∈ V n) → x = 0)
    (hcomplete : ∀ b : ℕ → X, (∀ n, b n ∈ V n) →
      ∃ s, ∀ n, s - ∑ i ∈ Finset.range n, b i ∈ V n)
    (φ ψ : X →ₗ[R] X) (hφ : ∀ n x, x ∈ V n → φ x ∈ V n) (hψφ : ∀ x, ψ (φ x) = 0)
    (hstep : ∀ n z, z ∈ V n → ψ z = 0 → ∃ b ∈ V n, z - φ b ∈ V (n + 1))
    (z : X) (hz0 : z ∈ V 0) (hz : ψ z = 0) : z ∈ LinearMap.range φ := by
  choose! b hbV hb using hstep
  let w : ℕ → X := fun n => Nat.rec (motive := fun _ => X) z (fun k wk => wk - φ (b k wk)) n
  have hw_succ : ∀ n, w (n + 1) = w n - φ (b n (w n)) := fun _ => rfl
  have hP : ∀ n, w n ∈ V n ∧ ψ (w n) = 0 := by
    intro n
    induction n with
    | zero => exact ⟨hz0, hz⟩
    | succ n ih =>
      rw [hw_succ]
      exact ⟨hb n (w n) ih.1 ih.2, by rw [map_sub, ih.2, hψφ, sub_zero]⟩
  let c : ℕ → X := fun n => b n (w n)
  have hc : ∀ n, c n ∈ V n := fun n => hbV n (w n) (hP n).1 (hP n).2
  have hwc : ∀ n, w n = z - φ (∑ i ∈ Finset.range n, c i) := by
    intro n
    induction n with
    | zero => simp [w]
    | succ n ih =>
      rw [hw_succ, Finset.sum_range_succ, map_add, ← sub_sub, ← ih]
  obtain ⟨s, hs⟩ := hcomplete c hc
  refine ⟨s, ?_⟩
  have key : ∀ n, z - φ s ∈ V n := by
    intro n
    have h1 := (hP n).1
    have h2 := hφ n _ (hs n)
    have := (V n).sub_mem h1 h2
    rwa [hwc, map_sub, sub_sub_sub_cancel_right] at this
  exact (sub_eq_zero.1 (hsep _ key)).symm

end Approximation

section Graded

variable {k Q : Type u} [CommRing k] [Group Q] (A : Rep.{u} k Q)
  (W₁ W₂ : Submodule k A) (h₁ : ∀ q, W₁ ≤ W₁.comap (A.ρ q)) (h₂ : ∀ q, W₂ ≤ W₂.comap (A.ρ q))

/-- The subquotient representation on `W₁ ⧸ W₂`. -/
def gradedRep : Representation k Q (W₁ ⧸ W₂.submoduleOf W₁) :=
  (A.ρ.subrepresentation W₁ h₁).quotient (W₂.submoduleOf W₁) fun q _ hx => h₂ q hx

theorem gradedRep_mk (q : Q) (x : W₁) :
    gradedRep A W₁ W₂ h₁ h₂ q (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk ⟨A.ρ q x, h₁ q x.2⟩ := rfl

theorem gradedRep_norm_mk [Fintype Q] (x : W₁) :
    (gradedRep A W₁ W₂ h₁ h₂).norm (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk ⟨A.ρ.norm x, by
        simp only [Representation.norm, LinearMap.sum_apply]
        exact W₁.sum_mem fun q _ => h₁ q x.2⟩ := by
  simp only [Representation.norm, LinearMap.sum_apply, gradedRep_mk]
  simp only [← Submodule.mkQ_apply]
  rw [← map_sum]
  congr 1
  ext
  simp

theorem mk_eq_mk_iff (x y : W₁) :
    (Submodule.Quotient.mk x : W₁ ⧸ W₂.submoduleOf W₁) = Submodule.Quotient.mk y ↔
      (x : A) - y ∈ W₂ :=
  Submodule.Quotient.eq _

theorem mk_eq_zero_iff (x : W₁) :
    (Submodule.Quotient.mk x : W₁ ⧸ W₂.submoduleOf W₁) = 0 ↔ (x : A) ∈ W₂ :=
  Submodule.Quotient.mk_eq_zero _

/-- Approximation of cocycles modulo `W₂` by coboundaries of elements of `W₁`. -/
def CocycleApprox : Prop :=
  ∀ f : Q → A, (∀ q, f q ∈ W₁) → (∀ q q', f (q * q') - (A.ρ q (f q') + f q) ∈ W₂) →
    ∃ b ∈ W₁, ∀ q, f q - (A.ρ q b - b) ∈ W₂

theorem subsingleton_H1_gradedRep (hcoc : CocycleApprox A W₁ W₂) :
    Subsingleton (H1 (Rep.of (gradedRep A W₁ W₂ h₁ h₂))) := by
  refine subsingleton_of_forall_eq 0 fun y => ?_
  induction y using H1_induction_on with
  | h x =>
  rw [H1π_eq_zero_iff]
  have hx := (mem_cocycles₁_iff (A := Rep.of (gradedRep A W₁ W₂ h₁ h₂)) x).1 x.2
  choose f hf using fun q => Submodule.Quotient.mk_surjective (W₂.submoduleOf W₁) (x q)
  obtain ⟨b, hb, hfb⟩ := hcoc (fun q => (f q : A)) (fun q => (f q).2) (fun q q' => by
    have := hx q q'
    rw [← hf, ← hf, ← hf, Rep.of_ρ, gradedRep_mk, ← Submodule.Quotient.mk_add,
      mk_eq_mk_iff] at this
    simpa using this)
  refine ⟨Submodule.Quotient.mk ⟨b, hb⟩, funext fun q => ?_⟩
  rw [d₀₁_hom_apply, Rep.of_ρ, gradedRep_mk, ← Submodule.Quotient.mk_sub, ← hf,
    mk_eq_mk_iff]
  have := (W₂).neg_mem (hfb q)
  simpa using this

variable [Fintype Q] {g : Q} (hg : ∀ x, x ∈ Subgroup.zpowers g)
include hg h₁ h₂

theorem subsingleton_subquotient_norm (hcoc : CocycleApprox A W₁ W₂) :
    Subsingleton (Subquotient (gradedRep A W₁ W₂ h₁ h₂).norm (gradedRep A W₁ W₂ h₁ h₂ g - 1)) := by
  have := subsingleton_H1_gradedRep A W₁ W₂ h₁ h₂ hcoc
  obtain ⟨e⟩ := nonempty_linearEquiv_one hg (Rep.of (gradedRep A W₁ W₂ h₁ h₂))
  exact e.symm.toEquiv.subsingleton

theorem graded_step_odd (hcoc : CocycleApprox A W₁ W₂) (z : A) (hz : z ∈ W₁)
    (hNz : A.ρ.norm z ∈ W₂) : ∃ b ∈ W₁, z - (A.ρ g - 1) b ∈ W₂ := by
  have hsq := subsingleton_subquotient_norm A W₁ W₂ h₁ h₂ hg hcoc
  have hzz : (gradedRep A W₁ W₂ h₁ h₂).norm (Submodule.Quotient.mk ⟨z, hz⟩) = 0 := by
    rw [gradedRep_norm_mk, mk_eq_zero_iff]
    exact hNz
  obtain ⟨y, hy⟩ := (Subquotient.mk_eq_zero_iff (ψ := gradedRep A W₁ W₂ h₁ h₂ g - 1) _ hzz).1
    (Subsingleton.elim _ _)
  obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  refine ⟨b, b.2, ?_⟩
  rw [LinearMap.sub_apply, Module.End.one_apply, gradedRep_mk, ← Submodule.Quotient.mk_sub,
    mk_eq_mk_iff] at hy
  have := (W₂).neg_mem hy
  simpa using this

theorem graded_step_even [Finite (W₁ ⧸ W₂.submoduleOf W₁)] (hcoc : CocycleApprox A W₁ W₂)
    (z : A) (hz : z ∈ W₁) (hDz : (A.ρ g - 1) z ∈ W₂) : ∃ b ∈ W₁, z - A.ρ.norm b ∈ W₂ := by
  have hsq := subsingleton_subquotient_norm A W₁ W₂ h₁ h₂ hg hcoc
  have hcard := card_subquotient_eq_of_finite (φ := gradedRep A W₁ W₂ h₁ h₂ g - 1)
    (ψ := (gradedRep A W₁ W₂ h₁ h₂).norm) (sub_one_norm_apply _ g) (norm_sub_one_apply _ g)
  have h1 : Nat.card (Subquotient (gradedRep A W₁ W₂ h₁ h₂).norm
      (gradedRep A W₁ W₂ h₁ h₂ g - 1)) = 1 :=
    Nat.card_eq_one_iff_unique.2 ⟨hsq, ⟨0⟩⟩
  rw [h1] at hcard
  have hsq' := (Nat.card_eq_one_iff_unique.1 hcard).1
  have hzz : (gradedRep A W₁ W₂ h₁ h₂ g - 1) (Submodule.Quotient.mk ⟨z, hz⟩) = 0 := by
    rw [LinearMap.sub_apply, Module.End.one_apply, gradedRep_mk, ← Submodule.Quotient.mk_sub,
      mk_eq_zero_iff]
    simpa using hDz
  obtain ⟨y, hy⟩ := (Subquotient.mk_eq_zero_iff (ψ := (gradedRep A W₁ W₂ h₁ h₂).norm) _ hzz).1
    (Subsingleton.elim _ _)
  obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  refine ⟨b, b.2, ?_⟩
  rw [gradedRep_norm_mk, mk_eq_mk_iff] at hy
  have := (W₂).neg_mem hy
  simpa using this

end Graded

section AllDegrees

theorem subsingleton_subquotient {R : Type*} [Ring R] {X : Type*} [AddCommGroup X] [Module R X]
    {φ ψ : X →ₗ[R] X} (h : ∀ x, φ x = 0 → x ∈ LinearMap.range ψ) :
    Subsingleton (Subquotient φ ψ) := by
  refine subsingleton_of_forall_eq 0 fun z => ?_
  obtain ⟨x, hx, rfl⟩ := Subquotient.mk_surjective z
  exact (Subquotient.mk_eq_zero_iff x hx).2 (h x hx)

private theorem epi_iso_inv {C : Type*} [Category C] {X Y : C} (e : X ≅ Y) : Epi e.inv :=
  inferInstance

variable {k G : Type u} [CommRing k] [Group G] [Fintype G] {g : G}
  (hg : ∀ x, x ∈ Subgroup.zpowers g) (A : Rep.{u} k G)
include hg

/-- For a finite cyclic group generated by `g` and nonzero even `i`,
`Hⁱ(G, A) ≅ ker (ρ(g) - 1) ⧸ range N`. -/
theorem nonempty_linearEquiv_even (i : ℕ) [NeZero i] (hi : Even i) :
    Nonempty (groupCohomology A i ≃ₗ[k] Subquotient (A.ρ g - 1) A.ρ.norm) := by
  have : IsCyclic G := isCyclic_iff_exists_zpowers_eq_top.2 ⟨g, eq_top_iff.2 fun x _ => hg x⟩
  let : CommGroup G := IsCyclic.commGroup
  exact nonempty_linearEquiv_subquotient (φ := (Rep.applyAsHom A g - 𝟙 A).hom.toLinearMap)
    (ψ := A.norm.asHom.hom.toLinearMap)
    (Rep.FiniteCyclicGroup.groupCohomologyπEven A g hg i hi).hom (by
      exact (ModuleCat.epi_iff_surjective _).1
        (epi_comp' (epi_iso_inv _) (epi_comp' inferInstance inferInstance)))
    (Rep.FiniteCyclicGroup.groupCohomologyπEven_eq_zero_iff A g hg i hi)

/-- For a finite cyclic group generated by `g` and odd `i`,
`Hⁱ(G, A) ≅ ker N ⧸ range (ρ(g) - 1)`. -/
theorem nonempty_linearEquiv_odd (i : ℕ) (hi : Odd i) :
    Nonempty (groupCohomology A i ≃ₗ[k] Subquotient A.ρ.norm (A.ρ g - 1)) := by
  have : IsCyclic G := isCyclic_iff_exists_zpowers_eq_top.2 ⟨g, eq_top_iff.2 fun x _ => hg x⟩
  let : CommGroup G := IsCyclic.commGroup
  exact nonempty_linearEquiv_subquotient (φ := A.norm.asHom.hom.toLinearMap)
    (ψ := (Rep.applyAsHom A g - 𝟙 A).hom.toLinearMap)
    (Rep.FiniteCyclicGroup.groupCohomologyπOdd A g hg i hi).hom (by
      exact (ModuleCat.epi_iff_surjective _).1
        (epi_comp' (epi_iso_inv _) (epi_comp' inferInstance inferInstance)))
    (Rep.FiniteCyclicGroup.groupCohomologyπOdd_eq_zero_iff A g hg i hi)

end AllDegrees

section Main

variable {k Q : Type u} [CommRing k] [Group Q] [Finite Q] [IsCyclic Q] (A : Rep.{u} k Q)
  (V : ℕ → Submodule k A)

/-- A representation of a finite cyclic group with a separated, complete, stable filtration
whose graded pieces are finite and satisfy graded cocycle approximation has vanishing
cohomology in every positive degree. -/
theorem subsingleton_groupCohomology_of_completeFiltration
    (hVρ : ∀ n q, V n ≤ (V n).comap (A.ρ q)) (hV0 : V 0 = ⊤)
    (hsep : ∀ x, (∀ n, x ∈ V n) → x = 0)
    (hcomplete : ∀ b : ℕ → A, (∀ n, b n ∈ V n) →
      ∃ s, ∀ n, s - ∑ i ∈ Finset.range n, b i ∈ V n)
    (hfin : ∀ n, Finite (V n ⧸ (V (n + 1)).submoduleOf (V n)))
    (hcoc : ∀ n, CocycleApprox A (V n) (V (n + 1)))
    (i : ℕ) (hi : 0 < i) : Subsingleton (groupCohomology A i) := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Q)
  let := Fintype.ofFinite Q
  have hD : ∀ n x, x ∈ V n → (A.ρ g - 1) x ∈ V n := fun n x hx => by
    rw [LinearMap.sub_apply, Module.End.one_apply]
    exact (V n).sub_mem (hVρ n g hx) hx
  have hN : ∀ n x, x ∈ V n → A.ρ.norm x ∈ V n := fun n x hx => by
    simp only [Representation.norm, LinearMap.sum_apply]
    exact (V n).sum_mem fun q _ => hVρ n q hx
  have hz0 : ∀ z, z ∈ V 0 := fun z => hV0 ▸ Submodule.mem_top
  rcases Nat.even_or_odd i with he | ho
  · have : NeZero i := ⟨hi.ne'⟩
    obtain ⟨e⟩ := nonempty_linearEquiv_even hg A i he
    have : Subsingleton (Subquotient (A.ρ g - 1) A.ρ.norm) := subsingleton_subquotient
      fun z hz => mem_range_of_approx V hsep hcomplete A.ρ.norm (A.ρ g - 1) hN
        (sub_one_norm_apply A.ρ g) (fun n z hz hDz => by
          have := hfin n
          exact graded_step_even A (V n) (V (n + 1)) (hVρ n) (hVρ (n + 1)) hg (hcoc n) z hz
            (by rw [hDz]; exact zero_mem _)) z (hz0 z) hz
    exact e.toEquiv.subsingleton
  · obtain ⟨e⟩ := nonempty_linearEquiv_odd hg A i ho
    have : Subsingleton (Subquotient A.ρ.norm (A.ρ g - 1)) := subsingleton_subquotient
      fun z hz => mem_range_of_approx V hsep hcomplete (A.ρ g - 1) A.ρ.norm hD
        (norm_sub_one_apply A.ρ g) (fun n z hz hNz =>
          graded_step_odd A (V n) (V (n + 1)) (hVρ n) (hVρ (n + 1)) hg (hcoc n) z hz
            (by rw [hNz]; exact zero_mem _)) z (hz0 z) hz
    exact e.toEquiv.subsingleton

end Main

end Langlands.Cohomology.CyclicFiltration
