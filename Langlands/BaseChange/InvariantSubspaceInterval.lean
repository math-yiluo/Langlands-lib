import Langlands.BaseChange.InvariantSubspaceComplement
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

namespace Langlands.BaseChange

universe u v

open Module

/-- Invariant intermediate subspaces of relative dimension `d` above `L`. -/
abbrev InvariantSubspaceInterval {K : Type u} [Field K] {V : Type v}
    [AddCommGroup V] [Module K V] (T : Module.End K V) (L U : Submodule K V) (d : ℕ) :=
  {W : Submodule K V // L ≤ W ∧ W ≤ U ∧ (∀ x ∈ W, T x ∈ W) ∧
    finrank K W = finrank K L + d}

/-- Invariant intermediate subspaces occur in complementary relative dimensions. -/
def InvariantSubspaceIntervalStatement : Prop :=
  ∀ (K : Type u) [Field K] (V : Type v) [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (T : Module.End K V) (L U : Submodule K V)
    (a b : ℕ), L ≤ U → (∀ x ∈ L, T x ∈ L) → (∀ x ∈ U, T x ∈ U) →
    finrank K U = finrank K L + a + b →
      Nonempty (InvariantSubspaceInterval T L U a ≃ InvariantSubspaceInterval T L U b)

/-- Pass to the intervening quotient, apply duality, and lift back. -/
theorem invariantSubspaceInterval : InvariantSubspaceIntervalStatement.{u, v} := by
  intro K _ V _ _ _ T L U a b hLU hL hU hdim
  let B := L.comap U.subtype
  let TU : Module.End K U := T.restrict hU
  let TQ : Module.End K (U ⧸ B) := B.mapQ B TU fun x hx => hL x hx
  let project (W : Submodule K V) : Submodule K (U ⧸ B) :=
    (W.comap U.subtype).map B.mkQ
  let lift (S : Submodule K (U ⧸ B)) : Submodule K V :=
    (S.comap B.mkQ).map U.subtype
  have hlift_lower (S : Submodule K (U ⧸ B)) : L ≤ lift S := by
    intro x hx
    exact Submodule.mem_map.mpr
      ⟨⟨x, hLU hx⟩, B.le_comap_mkQ S (show (⟨x, hLU hx⟩ : U) ∈ B from hx), rfl⟩
  have hlift_upper (S : Submodule K (U ⧸ B)) : lift S ≤ U := by
    intro x hx
    obtain ⟨y, _, rfl⟩ := Submodule.mem_map.mp hx
    exact y.2
  have hproject_lift (S : Submodule K (U ⧸ B)) : project (lift S) = S := by
    change (((S.comap B.mkQ).map U.subtype).comap U.subtype).map B.mkQ = S
    rw [Submodule.comap_map_eq_of_injective U.subtype_injective,
      Submodule.map_comap_eq_of_surjective B.mkQ_surjective]
  have hlift_project {W : Submodule K V} (hLW : L ≤ W) (hWU : W ≤ U) :
      lift (project W) = W := by
    change (((W.comap U.subtype).map B.mkQ).comap B.mkQ).map U.subtype = W
    rw [Submodule.comap_map_mkQ, sup_eq_right.mpr (Submodule.comap_mono hLW),
      Submodule.map_comap_subtype, inf_eq_right.mpr hWU]
  have hB : finrank K B = finrank K L := (Submodule.comapSubtypeEquivOfLe hLU).finrank_eq
  have hproject_dim {W : Submodule K V} (hLW : L ≤ W) (hWU : W ≤ U) :
      finrank K (project W) + finrank K L = finrank K W := by
    let WU := W.comap U.subtype
    have hBW : B ≤ WU := Submodule.comap_mono hLW
    have hrank := (B.mkQ.domRestrict WU).finrank_range_add_finrank_ker
    rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict, B.ker_mkQ,
      (Submodule.comapSubtypeEquivOfLe hBW).finrank_eq, hB,
      (Submodule.comapSubtypeEquivOfLe hWU).finrank_eq] at hrank
    exact hrank
  let quotientEquiv (d : ℕ) :
      InvariantSubspaceInterval T L U d ≃
        {S : Submodule K (U ⧸ B) // (∀ x ∈ S, TQ x ∈ S) ∧ finrank K S = d} := by
    refine ⟨fun W => ⟨project W.1, ?_, ?_⟩, fun S => ⟨lift S.1, ?_, ?_, ?_, ?_⟩,
      fun W => Subtype.ext (hlift_project W.2.1 W.2.2.1),
      fun S => Subtype.ext (hproject_lift S.1)⟩
    · intro x hx
      obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.mp hx
      exact Submodule.mem_map.mpr ⟨TU y, W.2.2.2.1 y hy, rfl⟩
    · have h := hproject_dim W.2.1 W.2.2.1
      have hW := W.2.2.2.2
      omega
    · exact hlift_lower S.1
    · exact hlift_upper S.1
    · intro x hx
      obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.mp hx
      exact Submodule.mem_map.mpr ⟨TU y, S.2.1 (B.mkQ y) hy, rfl⟩
    · have h := hproject_dim (hlift_lower S.1) (hlift_upper S.1)
      rw [hproject_lift, S.2.2, add_comm] at h
      exact h.symm
  have hQ : finrank K (U ⧸ B) = a + b := by
    have h := B.finrank_quotient_add_finrank
    rw [hB, hdim] at h
    omega
  obtain ⟨e⟩ := invariantSubspaceComplement K (U ⧸ B) TQ a (by omega)
  rw [show finrank K (U ⧸ B) - a = b by omega] at e
  exact ⟨(quotientEquiv a).trans (e.trans (quotientEquiv b).symm)⟩

end Langlands.BaseChange
