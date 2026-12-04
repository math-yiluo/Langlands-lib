import Langlands.Correspondence.Laumon.EndWildInertiaPGroup
import Langlands.Correspondence.Laumon.InfinityMonodromyBaseChange
import Langlands.Correspondence.Laumon.OriginCompletionComparison

/-!
# Wild inertia under finite extension of the constants

The map on wild inertia is surjective. Completion compares it with restriction along
the unramified extension of Laurent-series fields. Changing the embedding of the
separable generic closures conjugates the restriction map.
-/

noncomputable section

universe u

open ValuativeRel
open Langlands.Ramification.Local

namespace Langlands.Henniart.Laumon

attribute [local instance] Langlands.LocalField.Laurent.valuativeRel laurentSeriesAlgebra

local notation "K[" k "]" => LaurentSeries k
local notation "Ω[" k "]" => SeparableClosure (LaurentSeries k)
local notation "G[" k "]" => Gal(endGenericClosure k/endField k)

variable (k : Type u) [Field k] [Fintype k]

/-- Wild inertia on the end trait is precisely the image of wild inertia of the completion. -/
theorem localWildInertia_map_completionRestriction :
    (localWildInertia K[k] Ω[k]).map (completionRestriction k) = endWildInertia k := by
  apply le_antisymm
  · rintro _ ⟨σ, hσ, rfl⟩
    exact mem_endWildInertia_completionRestriction k hσ
  · exact fun _ hg => mem_map_localWildInertia_of_mem_endWildInertia k hg

/-- The wild inertia of the end field is normal. -/
instance endWildInertia_normal : (endWildInertia k).Normal := by
  rw [← localWildInertia_map_completionRestriction]
  exact Subgroup.Normal.map inferInstance (completionRestriction k) (henselianCompletionGalois k).surjective

variable (k₁ : Type u) [Field k₁] [Fintype k₁] [Algebra k k₁]

set_option maxHeartbeats 600000 in
/-- The unramified extension of completed end fields preserves wild inertia under restriction. -/
theorem localWildInertia_map_laurentGaloisMap :
    (localWildInertia K[k₁] Ω[k₁]).map (laurentGaloisMap k k₁) = localWildInertia K[k] Ω[k] := by
  have := isSepClosure_laurentSeries k k₁
  have := laurentSeries_valuativeExtension k k₁
  have := laurentSeries_finiteDimensional k k₁
  let e := laurentSepClosureEquiv k k₁
  let c := AlgEquiv.autCongr e.symm
  have hτ : ∀ x : K[k], e.symm (algebraMap K[k] Ω[k₁] x) = algebraMap K[k] Ω[k] x :=
    fun x => e.symm.commutes x
  have hc : ∀ σ x, c σ (e.symm x) = e.symm (σ x) := by
    intro σ x
    simp [c]
  have hv : ∀ a b : K[k], RingEquiv.refl K[k] a ≤ᵥ RingEquiv.refl K[k] b ↔ a ≤ᵥ b :=
    fun _ _ => Iff.rfl
  change (localWildInertia K[k₁] Ω[k₁]).map
      (c.toMonoidHom.comp (AlgEquiv.restrictScalarsHom K[k])) = _
  rw [← Subgroup.map_map, map_restrictScalarsHom_localWildInertia (laurentSeries_adjoin_rootsOfUnity k k₁),
    map_localWildInertia_of_semilinear (RingEquiv.refl _) hv _ hτ c hc]

/-- Wild inertia is preserved by the comparison of the end fields through their completions. -/
theorem endWildInertia_map_laurentEndGaloisRestrict :
    (endWildInertia k₁).map (laurentEndGaloisRestrict k k₁) = endWildInertia k := by
  rw [← localWildInertia_map_completionRestriction k₁, ← localWildInertia_map_completionRestriction k,
    Subgroup.map_map, ← localWildInertia_map_laurentGaloisMap k k₁, Subgroup.map_map]
  have h : (laurentEndGaloisRestrict k k₁).comp (completionRestriction k₁) =
      (completionRestriction k).comp (laurentGaloisMap k k₁) :=
    MonoidHom.ext (laurentEndGaloisRestrict_completionRestriction k k₁)
  rw [h]

/-- Finite constant extension preserves wild inertia along every compatible embedding of
separable generic closures. This is the wild inertia comparison used for the tame assertions
in Laumon (1987), (2.5.3). -/
def EndWildInertiaBaseChangeStatement : Prop :=
  ∀ (k k₁ : Type u) [Field k] [Fintype k] [Field k₁] [Fintype k₁] [Algebra k k₁]
    (ι : endGenericClosure k →+* endGenericClosure k₁)
    (hι : ∀ a : endField k, ι (algebraMap (endField k) (endGenericClosure k) a) =
      algebraMap (endField k₁) (endGenericClosure k₁) (endFieldMap k k₁ a)),
    (endWildInertia k₁).map (galoisRestrictAlong (endFieldMap k k₁) ι hι) = endWildInertia k

private theorem galoisRestrictAlong_eq_conj {K K₁ Ω Ω₁ : Type*}
    [Field K] [Field K₁] [Field Ω] [Field Ω₁] [Algebra K Ω] [Algebra K₁ Ω₁]
    [IsSepClosure K Ω] (j : K →+* K₁) (i ι : Ω →+* Ω₁)
    (hi : ∀ a : K, i (algebraMap K Ω a) = algebraMap K₁ Ω₁ (j a))
    (hι : ∀ a : K, ι (algebraMap K Ω a) = algebraMap K₁ Ω₁ (j a)) :
    ∃ e : Gal(Ω/K), galoisRestrictAlong j ι hι =
      (MulAut.conj e⁻¹).toMonoidHom.comp (galoisRestrictAlong j i hi) := by
  let _ : Algebra K Ω₁ := ((algebraMap K₁ Ω₁).comp j).toAlgebra
  let _ : Algebra Ω Ω₁ := i.toAlgebra
  have _ : IsScalarTower K Ω Ω₁ := IsScalarTower.of_algebraMap_eq fun a => (hi a).symm
  have _ : Normal K Ω := IsGalois.to_normal (self := IsSepClosure.isGalois)
  let f : Ω →ₐ[K] Ω₁ := { ι with commutes' := hι }
  let e : Gal(Ω/K) := f.restrictNormal' Ω
  have he (x : Ω) : i (e x) = ι x := AlgHom.restrictNormal_commutes f Ω x
  let r := galoisRestrictAlong j ι hι
  let s := galoisRestrictAlong j i hi
  refine ⟨e, MonoidHom.ext fun τ => ?_⟩
  have hm : e * r τ = s τ * e := by
    refine AlgEquiv.ext fun x => i.injective ?_
    change i (e (r τ x)) = i (s τ (e x))
    calc
      i (e (r τ x)) = ι (r τ x) := he _
      _ = τ (ι x) := galoisRestrictAlong_apply j ι hι τ x
      _ = τ (i (e x)) := congrArg τ (he x).symm
      _ = i (s τ (e x)) := (galoisRestrictAlong_apply j i hi τ (e x)).symm
  change r τ = e⁻¹ * s τ * (e⁻¹)⁻¹
  rw [inv_inv, mul_assoc, ← hm, inv_mul_cancel_left]

set_option maxHeartbeats 150000 in
/-- The two restrictions through different embeddings differ by conjugation. Wild inertia is
normal, so the equality for the comparison through the completions holds for both maps. -/
theorem endWildInertiaBaseChange : EndWildInertiaBaseChangeStatement.{u} := by
  intro k k₁ _ _ _ _ _ ι hι
  obtain ⟨e, he⟩ := galoisRestrictAlong_eq_conj (endFieldMap k k₁) (laurentEndClosureMap k k₁) ι
    (laurentEndClosureMap_algebraMap k k₁) hι
  change galoisRestrictAlong (endFieldMap k k₁) ι hι =
    (MulAut.conj e⁻¹).toMonoidHom.comp (laurentEndGaloisRestrict k k₁) at he
  rw [he, ← Subgroup.map_map, endWildInertia_map_laurentEndGaloisRestrict]
  exact Subgroup.Normal.map_conj_eq _ _

end Langlands.Henniart.Laumon
