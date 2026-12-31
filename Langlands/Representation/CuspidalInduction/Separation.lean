import Langlands.Representation.CuspidalInduction.Induction
import Langlands.Representation.CuspidalInduction.Depth

/-! The separated summand at a point of the terminal orbit is already simple.
The argument uses the value at the identity coset of an inverse image of a vector. -/
noncomputable section
namespace CuspidalInduction
universe uk
variable {κ : Type uk} [Field κ]
open Langlands Langlands.Induction
open scoped NNReal
universe u v w
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {X : Type v} [MulAction G X]
  {V : Type w} [AddCommGroup V] [Module κ V]
  {π : Representation κ G V} {x : X} {P : X → Module.End κ V}
local notation "Hₓ" => MulAction.stabilizer G x

theorem range_eq_of_separation (hπ : IsSmooth π) (hirr : π.IsIrreducible)
    (hH : IsOpen (Hₓ : Set G))
    (W : Subrepresentation (π.comp (Hₓ).subtype)) (hw : W.toSubmodule ≠ ⊥)
    (sep : Separates π x W.toSubmodule P) :
    LinearMap.range (P x) = W.toSubmodule := by
  apply le_antisymm
  · rintro _ ⟨v, rfl⟩
    obtain ⟨f, rfl⟩ := inducedInclusion_surjective hπ hirr hH W hw v
    have e := recover_value hH W sep f 1
    simp only [inv_one, one_smul, map_one, Module.End.one_apply] at e
    rw [e]
    exact (eval Hₓ W.toRepresentation f.1 1).property
  · intro v hv
    exact ⟨v, by simpa only [one_smul, map_one, Module.End.one_apply] using sep.fixes 1 v hv⟩

theorem irreducible_of_separation (hπ : IsSmooth π) (hirr : π.IsIrreducible)
    (hH : IsOpen (Hₓ : Set G))
    (W : Subrepresentation (π.comp (Hₓ).subtype)) (hw : W.toSubmodule ≠ ⊥)
    (sep : Separates π x W.toSubmodule P) : W.toRepresentation.IsIrreducible := by
  obtain ⟨v,hv,hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hw
  refine (isSimpleOrder_iff _).2 ⟨?_, ?_⟩
  · refine ⟨⊤, ⊥, ?_⟩
    intro e
    have hx : (⟨v,hv⟩ : W.toSubmodule) ∈ (⊤ : Subrepresentation W.toRepresentation) :=
      Submodule.mem_top
    rw [e] at hx
    have ez : (⟨v,hv⟩ : W.toSubmodule) = 0 := (Submodule.mem_bot κ).mp hx
    exact hv0 (congrArg Subtype.val ez)
  · intro U
    by_cases ha : U.toSubmodule = ⊥
    · exact Or.inl (Subrepresentation.ext ha)
    right
    let S : Subrepresentation (π.comp (Hₓ).subtype) :=
      { toSubmodule := U.toSubmodule.map W.toSubmodule.subtype
        apply_mem_toSubmodule := by
          intro h y hy
          obtain ⟨z,hz,rfl⟩ := hy
          exact ⟨W.toRepresentation h z,U.apply_mem_toSubmodule h hz,rfl⟩ }
    have le : S.toSubmodule ≤ W.toSubmodule := by
      rintro y ⟨z,hz,rfl⟩
      exact z.property
    have sn : S.toSubmodule ≠ ⊥ := by
      obtain ⟨z,hz,hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot ha
      intro hs
      have hm : z.val ∈ S.toSubmodule := ⟨z,hz,rfl⟩
      rw [hs] at hm
      exact hz0 (Subtype.ext ((Submodule.mem_bot κ).mp hm))
    have ss : Separates π x S.toSubmodule P :=
      ⟨fun g y hy => sep.fixes g y (le hy),fun j g y hy => sep.kills j g y (le hy)⟩
    have same : W.toSubmodule = S.toSubmodule :=
      (range_eq_of_separation hπ hirr hH W hw sep).symm.trans
        (range_eq_of_separation hπ hirr hH S sn ss)
    apply Subrepresentation.ext
    apply top_unique
    intro y _
    have hy : y.val ∈ S.toSubmodule := same ▸ y.property
    obtain ⟨z,hz,he⟩ := hy
    exact (show z = y from Subtype.ext he) ▸ hz

theorem realizes_of_separation (hπ : IsSmooth π) (hirr : π.IsIrreducible)
    {K : X → ℝ≥0 → Subgroup G} (minimum : IsLeast (depths π K) (depth π K))
    (hH : IsOpen (Hₓ : Set G))
    (W : Subrepresentation (π.comp (Hₓ).subtype)) (hw : W.toSubmodule ≠ ⊥)
    (sep : Separates π x W.toSubmodule P)
    (fixed : W.toSubmodule ≤ fixedVectors π (K x (depth π K)))
    (adm : FiniteDimensional κ (fixedVectors π (K x (depth π K)))) :
    Realizes π K (orbitOf π x W.toSubmodule) := by
  let _ := adm
  exact ⟨minimum,x,hH,W,hw,fixed,Submodule.finiteDimensional_of_le fixed,
    smooth_subspace hπ W,irreducible_of_separation hπ hirr hH W hw sep,
    inducedInclusion_bijective hπ hirr hH W hw sep,rfl⟩

end CuspidalInduction
