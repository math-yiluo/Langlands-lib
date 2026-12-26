import Langlands.Stabilization.Local.CharacterFiniteness
import Langlands.ClassFieldTheory.Global.Artin.OpenSubgroupFiniteIndex

/-! # Bounded ramification and a common finite idèle class quotient -/

namespace Langlands.Stabilization.Local.CharacterFiniteness

open Langlands.Global Langlands.GaloisCohomology

variable {K : Type*} [Field K] [NumberField K] {S : Set (FinitePlace K)}

theorem level_open_finiteIndex (hS : S.Finite) (n : ℕ) (hn : n ≠ 0) :
    IsOpen (level S n : Set (IdeleClasses K)) ∧ (level S n).FiniteIndex := by
  have ho : IsOpen (level S n : Set (IdeleClasses K)) := by
    rw [← (QuotientGroup.isQuotientMap_mk (principalIdeles K)).isOpen_preimage]
    apply isOpen_of_pow_mem_of_positiveUnitIdelesOutside_le hS hn
      ((level S n).comap (ideleClassMap K).toMonoidHom)
    · intro x
      rw [Subgroup.mem_comap, map_pow]
      exact (show Subgroup.closure (Set.range fun y : IdeleClasses K => y ^ n) ≤ level S n
        from le_sup_left) (Subgroup.subset_closure ⟨_, rfl⟩)
    · intro x hx
      exact (show (positiveUnitIdelesOutside S).map (ideleClassMap K).toMonoidHom ≤ level S n
        from le_sup_right) ⟨x, hx, rfl⟩
  exact ⟨ho, ClassFieldTheory.Global.Artin.openSubgroup_finiteIndex K ⟨level S n, ho⟩⟩

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [T2Space G]
  {A : Subgroup G} [Finite A] {ψ : IdeleClasses K →* G}

/-- Regard the ratio as a character into a finite discrete group. -/
private noncomputable def ratio (χ : family S A ψ) : IdeleClasses K →ₜ* A where
  toMonoidHom := (χ.val / ψ).codRestrict A χ.property.2.1
  continuous_toFun := χ.property.1.subtype_mk _

private theorem ratio_ker (χ : family S A ψ) :
    level S (Nat.card A) ≤ (ratio χ).toMonoidHom.ker := by
  refine sup_le ((Subgroup.closure_le _).mpr ?_) ?_
  · rintro _ ⟨x, rfl⟩
    rw [SetLike.mem_coe, MonoidHom.mem_ker, map_pow]
    exact pow_card_eq_one'
  · have h := positiveUnitIdelesOutside_le_ker ((ratio χ).comp (ideleClassMap K))
      (Nat.card_pos (α := A)).ne' (fun _ => pow_card_eq_one') (S := S) (by
        intro v hv a ha
        apply Subtype.ext
        exact div_eq_one.mpr (χ.property.2.2 v hv a ha))
    rintro _ ⟨x, hx, rfl⟩
    exact h hx

/-- Distinct characters give distinct functions from the finite quotient to `A`. -/
theorem family_finite (hS : S.Finite) : (family S A ψ).Finite := by
  let H := level S (Nat.card A)
  have : H.FiniteIndex := (level_open_finiteIndex hS _ Nat.card_pos.ne').2
  have : H.Normal := ⟨fun n hn g => by rwa [mul_comm g, mul_inv_cancel_right]⟩
  let f : family S A ψ → (IdeleClasses K ⧸ H) → A := fun χ =>
    QuotientGroup.lift H (ratio χ).toMonoidHom (ratio_ker χ)
  apply Set.finite_coe_iff.mp
  apply Finite.of_injective f
  intro χ χ' h
  apply Subtype.ext
  apply MonoidHom.ext
  intro x
  have he : χ.val x / ψ x = χ'.val x / ψ x :=
    congrArg Subtype.val (congrFun h (QuotientGroup.mk x))
  exact div_left_inj.mp he

/-- The arithmetic finiteness implication of X.7.5. -/
theorem finiteness : Statement := by
  intro E _ _ V hV
  refine ⟨level_open_finiteIndex hV, ?_⟩
  intro B _ _ _ A _ ψ
  refine ⟨?_, family_finite hV⟩
  intro χ hχ x hx
  exact congrArg Subtype.val (show ratio (⟨χ, hχ⟩ : family V A ψ) x = 1 from
    ratio_ker (⟨χ, hχ⟩ : family V A ψ) hx)

end Langlands.Stabilization.Local.CharacterFiniteness
