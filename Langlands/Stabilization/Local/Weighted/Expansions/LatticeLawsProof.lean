import Langlands.Stabilization.Local.Weighted.Expansions.LatticeLaws

/-! # Restricting the roots of a lattice class -/

open Filter Langlands.Endoscopy.Weighted.LogGerm
namespace Langlands.Stabilization.Local.Weighted.Expansions

universe u
variable {I : Type} {S : Finset (I → ℤ)} {n : ℕ} {J K : Submodule ℤ (I → ℤ)}

lemma mem_classes : J ∈ classes S n ↔ ∃ α : Fin n → I → ℤ, Permitted S α ∧ lattice α = J := by
  classical
  unfold classes
  rw [Finset.mem_image]
  constructor
  · rintro ⟨α, hα, e⟩
    exact ⟨Subtype.val ∘ α, (Finset.mem_filter.mp hα).2, e⟩
  · rintro ⟨α, hα, e⟩
    exact ⟨fun i => ⟨α i, hα.1 i⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hα⟩, e⟩

lemma lattice_le {α : Fin n → I → ℤ} : lattice α ≤ J ↔ ∀ i, α i ∈ J := by
  rw [lattice, Submodule.span_le]
  exact Set.range_subset_iff

lemma permitted_rootsIn {α : Fin n → I → ℤ} :
    Permitted (rootsIn S J) α ↔ Permitted S α ∧ lattice α ≤ J := by
  classical
  simp only [Permitted, rootsIn, Finset.mem_filter, lattice_le, forall_and]
  tauto

lemma mem_classes_rootsIn : K ∈ classes (rootsIn S J) n ↔ K ∈ classes S n ∧ K ≤ J := by
  simp only [mem_classes, permitted_rootsIn]
  constructor
  · rintro ⟨α, ⟨h, hle⟩, rfl⟩
    exact ⟨⟨α, h, rfl⟩, hle⟩
  · rintro ⟨⟨α, h, rfl⟩, hle⟩
    exact ⟨α, ⟨h, hle⟩, rfl⟩

lemma le_of_mem_classes (hK : K ∈ classes S n) (h : ∀ α ∈ S, α ∈ J) : K ≤ J := by
  obtain ⟨α, hα, rfl⟩ := mem_classes.mp hK
  exact lattice_le.mpr fun i => h _ (hα.1 i)

theorem classRestriction : ClassRestrictionStatement := by
  intro I S n J
  refine ⟨mem_classes, fun _ => mem_classes_rootsIn, ?_, ?_⟩
  · intro hJ
    exact ⟨mem_classes_rootsIn.mpr ⟨hJ, le_rfl⟩, fun _ h => (mem_classes_rootsIn.mp h).2⟩
  · intro hJ hS
    exact ⟨J, ⟨hJ, hS⟩, fun _ hK => le_antisymm (le_of_mem_classes hK.1 hS)
      (le_of_mem_classes hJ hK.2)⟩

lemma permitted_zero (α : Fin 0 → I → ℤ) : Permitted S α :=
  ⟨fun i => Fin.elim0 i, linearIndependent_empty_type⟩

lemma lattice_zero (α : Fin 0 → I → ℤ) : lattice α = ⊥ :=
  le_bot_iff.mp (lattice_le.mpr fun i => Fin.elim0 i)

lemma classes_zero (S : Finset (I → ℤ)) : classes S 0 = {⊥} := by
  ext J
  rw [mem_classes, Finset.mem_singleton]
  constructor
  · rintro ⟨α, _, rfl⟩
    exact lattice_zero α
  · rintro rfl
    exact ⟨0, permitted_zero _, lattice_zero _⟩

variable (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [Fintype I]

lemma U_zero (S : Finset (I → ℤ)) :
    U F S 0 ⊥ = Submodule.span ℂ ({1} : Set (Germ (atOne F I) ℂ)) := by
  have he (α : Fin 0 → I → ℤ) : (monomial α : Torus F I → ℂ) = 1 := by
    ext a
    simp [monomial]
  rw [U, representatives, Submodule.map_span]
  congr 1
  ext g
  rw [Set.mem_image, Set.mem_singleton_iff]
  constructor
  · rintro ⟨_, ⟨α, _, _, rfl⟩, rfl⟩
    rw [he]
    rfl
  · rintro rfl
    exact ⟨1, ⟨0, permitted_zero _, lattice_zero _, (he _).symm⟩, rfl⟩

lemma U_finite (S : Finset (I → ℤ)) (n : ℕ) (J : Submodule ℤ (I → ℤ)) :
    FiniteDimensional ℂ (U F S n J) := by
  classical
  rw [U, representatives, Submodule.map_span]
  apply FiniteDimensional.span_of_finite
  apply Set.Finite.image
  apply (Set.finite_range (fun α : Fin n → S => (monomial (Subtype.val ∘ α) : Torus F I → ℂ))).subset
  rintro _ ⟨α, hα, _, rfl⟩
  exact ⟨fun i => ⟨α i, hα.1 i⟩, rfl⟩

lemma representatives_rootsIn (S : Finset (I → ℤ)) (n : ℕ) (hK : K ≤ J) :
    representatives F (rootsIn S J) n K = representatives F S n K := by
  unfold representatives
  congr 1
  ext f
  simp only [Set.mem_ofPred_eq, permitted_rootsIn]
  constructor
  · rintro ⟨α, ⟨hα, _⟩, h, rfl⟩
    exact ⟨α, hα, h, rfl⟩
  · rintro ⟨α, hα, rfl, rfl⟩
    exact ⟨α, ⟨hα, hK⟩, rfl, rfl⟩

theorem germSpace : GermSpaceStatement.{u} := by
  intro F _ _ _ _ _ I _ S
  refine ⟨classes_zero S, U_zero F S, U_finite F S, ?_⟩
  intro n J K hK
  rw [U, representatives_rootsIn F S n hK]
  rfl

theorem latticeLaws : LatticeLawsStatement.{u} := ⟨classRestriction, germSpace⟩

end Langlands.Stabilization.Local.Weighted.Expansions
