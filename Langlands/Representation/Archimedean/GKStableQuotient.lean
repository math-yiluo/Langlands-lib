import Langlands.Representation.Archimedean.GKCompositionSeries
import Langlands.Representation.Archimedean.GKConstituentExactSequence
import Langlands.Representation.Archimedean.GKModuleIndependentFamilyFinite

/-! # Simple intervals of stable subspaces -/

set_option autoImplicit false

namespace Langlands.Archimedean

open Langlands.Automorphic.PlaceComponent (restrictCompact restrictLie)

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K L M : Type*} [Group K] [LieRing L] [LieAlgebra ℂ L]
  [AddCommGroup M] [Module ℂ M]
  {ρ : Representation ℂ K M} {π : L →ₗ⁅ℂ⁆ Module.End ℂ M}

/-- Invariant subspaces restrict to invariant subspaces. -/
theorem isGKSubmodule_comap_restrict {U W : Submodule ℂ M}
    (hU : IsGKSubmodule ρ π U) (hW : IsGKSubmodule ρ π W) :
    IsGKSubmodule (restrictCompact hW) (restrictLie hW) (U.comap W.subtype) :=
  ⟨fun k x hx => hU.1 k x hx, fun X x hx => hU.2 X x hx⟩

/-- The quotient for a cover in the stable subspace lattice is irreducible. -/
theorem isIrreducibleGKModule_stableQuotient_of_covBy
    {U W : GKStableSubspaces ρ π} (h : U ⋖ W) :
    let R := U.val.comap W.val.subtype
    let hR := isGKSubmodule_comap_restrict U.prop W.prop
    IsIrreducibleGKModule ((restrictCompact W.prop).quotient R hR.1)
      (quotientLieAction (restrictLie W.prop) R hR.2) := by
  intro R hR
  refine ⟨?_, ?_⟩
  · have hnot : ¬ W.val ≤ U.val := not_le_of_gt h.lt
    obtain ⟨x, hxW, hxU⟩ : ∃ x ∈ W.val, x ∉ U.val := by
      by_contra! hle
      exact hnot hle
    exact ⟨⟨R.mkQ ⟨x, hxW⟩, 0, fun he => hxU ((Submodule.Quotient.mk_eq_zero R).mp he)⟩⟩
  · intro S hSK hSL
    let T := (S.comap R.mkQ).map W.val.subtype
    have hT : IsGKSubmodule ρ π T := by
      constructor
      · rintro k _ ⟨x, hx, rfl⟩
        exact ⟨restrictCompact W.prop k x, hSK k (R.mkQ x) hx, rfl⟩
      · rintro X _ ⟨x, hx, rfl⟩
        exact ⟨restrictLie W.prop X x, hSL X (R.mkQ x) hx, rfl⟩
    let T' : GKStableSubspaces ρ π := ⟨T, hT⟩
    have hUT : U ≤ T' := by
      intro x hx
      refine ⟨⟨x, h.le hx⟩, ?_, rfl⟩
      change R.mkQ ⟨x, h.le hx⟩ ∈ S
      rw [show R.mkQ ⟨x, h.le hx⟩ = 0 from (Submodule.Quotient.mk_eq_zero R).mpr hx]
      exact S.zero_mem
    have hTW : T' ≤ W := by
      rintro _ ⟨x, _, rfl⟩
      exact x.2
    rcases eq_or_lt_of_le hUT with he | hlt
    · left
      apply le_antisymm ?_ bot_le
      intro y hy
      obtain ⟨x, rfl⟩ := R.mkQ_surjective y
      have hx : (x : M) ∈ T := ⟨x, hy, rfl⟩
      have hxU : (x : M) ∈ U.val := (congrArg Subtype.val he.symm) ▸ hx
      change Submodule.Quotient.mk x ∈ (⊥ : Submodule ℂ (W.val ⧸ R))
      rw [Submodule.mem_bot]
      exact (Submodule.Quotient.mk_eq_zero R).mpr hxU
    · have he : T' = W := eq_of_le_of_not_lt hTW (h.2 hlt)
      right
      apply le_antisymm le_top
      intro y _
      obtain ⟨x, rfl⟩ := R.mkQ_surjective y
      have hx : (x : M) ∈ T := by
        have heval : T = W.val := congrArg Subtype.val he
        rw [heval]
        exact x.2
      obtain ⟨z, hz, hez⟩ := hx
      have hezx : z = x := Subtype.ext hez
      subst z
      exact hz

/-- Find a stable interval whose upper end has a given property and whose lower
end lacks it. Both ends are below the original witness. -/
theorem exists_covBy_of_wellFounded {α : Type*} [PartialOrder α] [OrderBot α]
    (h₁ : WellFoundedLT α) (h₂ : WellFoundedGT α) (P : α → Prop)
    (hbot : ¬ P ⊥) {A : α} (hA : P A) :
    ∃ U W : α, W ≤ A ∧ U ⋖ W ∧ P W ∧ ¬ P U := by
  obtain ⟨W, hW, hmin⟩ := h₁.has_min {W | W ≤ A ∧ P W} ⟨A, le_rfl, hA⟩
  have hbotW : ⊥ < W := bot_lt_iff_ne_bot.mpr fun he => hbot (he ▸ hW.2)
  obtain ⟨U, hU, hmax⟩ := h₂.has_min {U | U < W} ⟨⊥, hbotW⟩
  refine ⟨U, W, hW.1, ⟨hU, ?_⟩, hW.2, ?_⟩
  · intro S hUS hSW
    exact hmax S hSW hUS
  · intro hPU
    exact hmin U ⟨hU.le.trans hW.1, hPU⟩ hU

section Constituents

open ConstituentCompression

variable {J : Type*} [AddCommGroup J] [Module ℂ J]
  {σ : Representation ℂ K J} {τ : L →ₗ⁅ℂ⁆ Module.End ℂ J}

/-- A simple constituent in a monotone family of stable subspaces occurs
in the quotient corresponding to a cover below the given index. -/
theorem exists_covBy_of_stableSubspace_constituent {α : Type*} [PartialOrder α]
    [OrderBot α] (h₁ : WellFoundedLT α) (h₂ : WellFoundedGT α)
    (I : α →o GKStableSubspaces ρ π) (hI : I ⊥ = ⊥)
    (hJ : IsIrreducibleGKModule σ τ) {A : α}
    (hA : IsOperatorConstituent (Sum.elim (fun k => restrictCompact (I A).prop k)
      (restrictLie (I A).prop)) (Sum.elim (fun k => σ k) τ)) :
    ∃ U W : α, W ≤ A ∧ U ⋖ W ∧
      let R := (I U).val.comap (I W).val.subtype
      let hR := isGKSubmodule_comap_restrict (I U).prop (I W).prop
      IsOperatorConstituent
        (Sum.elim (fun k => (restrictCompact (I W).prop).quotient R hR.1 k)
          (quotientLieAction (restrictLie (I W).prop) R hR.2))
        (Sum.elim (fun k => σ k) τ) := by
  let H : K ⊕ L → Module.End ℂ J := Sum.elim (fun k => σ k) τ
  let P (W : α) : Prop := IsOperatorConstituent
    (Sum.elim (fun k => restrictCompact (I W).prop k) (restrictLie (I W).prop)) H
  have hbot : ¬ P ⊥ := by
    intro h
    dsimp only [P] at h
    rw [hI] at h
    obtain ⟨S, _, q, hq, _⟩ := h
    let : Nontrivial J := hJ.1
    obtain ⟨y, hy⟩ := exists_ne (0 : J)
    obtain ⟨x, rfl⟩ := hq y
    have hx0 : x.val.val = 0 := by
      have hxmem : x.val.val ∈ (⊥ : Submodule ℂ M) := x.val.prop
      exact (Submodule.mem_bot (R := ℂ)).mp hxmem
    have hx : x = 0 := Subtype.ext (Subtype.ext hx0)
    exact hy (by simp [hx])
  obtain ⟨U, W, hWA, hUW, hW, hU⟩ := exists_covBy_of_wellFounded h₁ h₂ P hbot hA
  refine ⟨U, W, hWA, hUW, ?_⟩
  let R := (I U).val.comap (I W).val.subtype
  let hR := isGKSubmodule_comap_restrict (I U).prop (I W).prop
  let A_W : K ⊕ L → Module.End ℂ (I W).val :=
    Sum.elim (fun k => restrictCompact (I W).prop k) (restrictLie (I W).prop)
  let A_Q : K ⊕ L → Module.End ℂ ((I W).val ⧸ R) :=
    Sum.elim (fun k => (restrictCompact (I W).prop).quotient R hR.1 k)
      (quotientLieAction (restrictLie (I W).prop) R hR.2)
  have hq : ∀ i x, R.mkQ (A_W i x) = A_Q i (R.mkQ x) := by
    rintro (k | X) x <;> rfl
  have hstable : ∀ i x, x ∈ R → A_W i x ∈ R := by
    rintro (k | X)
    · exact hR.1 k
    · exact hR.2 X
  have hsimple (S : Submodule ℂ J) (hS : ∀ i x, x ∈ S → H i x ∈ S) :
      S = ⊥ ∨ S = ⊤ := hJ.2 S (fun k => hS (.inl k)) (fun X => hS (.inr X))
  rcases IsOperatorConstituent.ker_or_target hW R.mkQ hq R.ker_mkQ hstable hsimple with
    hconst | hconst
  · exfalso
    apply hU
    let t : (I U).val →ₗ[ℂ] R :=
      ((I U).val.inclusion (I.monotone hUW.le)).codRestrict R fun x => x.prop
    have ht : Function.Surjective t := by
      intro y
      exact ⟨⟨y.val.val, y.prop⟩, rfl⟩
    apply IsOperatorConstituent.of_surjective hconst t ht
    rintro (k | X) x <;> rfl
  · exact hconst

end Constituents

end Langlands.Archimedean
