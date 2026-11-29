import Langlands.AllField.Representation.CuspidalSupport.LocalFieldMinimalRefinedJacquetStatement
import Langlands.AllField.Representation.Parabolic.RefinementCharacter
import Langlands.Representation.CuspidalSupport.RefinedQuasicuspidalEmbeddingProof

/-! Quasicuspidal descent along a maximal nonzero block refinement. -/

noncomputable section

namespace Langlands.AllField.CuspidalSupport

open Langlands.GeneralLinear Langlands.Geometric
open Langlands.CuspidalSupport.MinimalRefinedJacquet
open Langlands.CuspidalSupport.RefinedQuasicuspidalEmbedding
  (flattenedLeviEquiv_eq_leviRefinementEquiv)

universe uF uV

private theorem wholeRefinement_nontrivial {F : Type uF} [Field F] {n : ℕ}
    (B : BlockShape n) {V : Type uV} [AddCommGroup V] [Module ℂ V] [Nontrivial V]
    (ρ : Representation ℂ (B.Levi F) V) :
    Nontrivial (RefinedJacquetModule B (wholeRefinement B) ρ) := by
  have hinj : Function.Injective (refinedJacquetMk B (wholeRefinement B) ρ) := by
    rw [← LinearMap.ker_eq_bot, Jacquet.ker_mk, Jacquet.relations_eq_span,
      Submodule.span_eq_bot]
    rintro _ ⟨⟨u, v⟩, rfl⟩
    have hu : (u : B.Levi F) = 1 :=
      eq_one_of_mem_refinedUnipotent_wholeRefinement B u.property
    simp [hu]
  exact hinj.nontrivial

/-- The direct quotient surjects onto the iterated coinvariants of the normalized action. -/
private theorem nontrivial_composeRefinement {F : Type uF} [Field F] (T : LocalFieldData F)
    {n : ℕ} (B : BlockShape n) (S : BlockRefinement B) (R : BlockRefinement (B.flatten S))
    {V : Type uV} [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ (B.Levi F) V)
    (h : Nontrivial (RefinedJacquetModule (B.flatten S) R
      ((T.normalizedRefinedJacquet B S ρ).comp (flattenedLeviEquiv F B S).toMonoidHom))) :
    Nontrivial (RefinedJacquetModule B (B.composeRefinement S R) ρ) := by
  let σ := (T.normalizedRefinedJacquet B S ρ).comp (flattenedLeviEquiv F B S).toMonoidHom
  have invariant (g : refinedUnipotent F B (B.composeRefinement S R)) (v : V) :
      refinedJacquetMk (B.flatten S) R σ (refinedJacquetMk B S ρ (ρ g v)) =
        refinedJacquetMk (B.flatten S) R σ (refinedJacquetMk B S ρ v) := by
    let q : refinedParabolic F B S :=
      ⟨g.val, composeRefinement_refinedUnipotent_le B S R g.property⟩
    let m := refinedLeviProjection F B S q
    have hm := refinedLeviEquiv_symm_mem B S R g.property
    have hu : ((refinedUnipotentPart F B S q).val : B.Levi F) ∈ refinedUnipotent F B S :=
      (mem_refinedUnipotentRadical F B S _).mp (refinedUnipotentPart F B S q).property
    have hsplit : g.val = ((refinedUnipotentPart F B S q).val : B.Levi F) * m.val :=
      congrArg Subtype.val (inv_mul_cancel_right q (refinedLeviSection F B S m)).symm
    have houter : refinedJacquetMk B S ρ (ρ g v) = refinedJacquetMk B S ρ (ρ m.val v) := by
      rw [hsplit, map_mul, Module.End.mul_apply]
      exact Jacquet.mk_apply_subgroup ρ (refinedUnipotent F B S) ⟨_, hu⟩ _
    have hmodulus : T.refinedLeviModulus B S m = 1 := by
      rw [T.refinedLeviModulus_apply B S]
      exact Finset.prod_eq_one fun i _ =>
        T.leviModulus_refinedUnipotent (S i) (B.refinementWithin S R i) ⟨_, hm i⟩
    have hhalf : T.refinedLeviInverseHalfModulus B S m = 1 :=
      (Jacquet.inverseHalfCharacter_eq_one _ m).mpr hmodulus
    let l := (flattenedLeviEquiv F B S).symm m
    have hl : l ∈ refinedUnipotent F (B.flatten S) R := by
      dsimp only [l]
      rw [flattenedLeviEquiv_eq_leviRefinementEquiv]
      exact flattenLeviEquiv_symm_mem B S R m hm
    have hinner : σ l (refinedJacquetMk B S ρ v) = refinedJacquetMk B S ρ (ρ m.val v) := by
      change T.normalizedRefinedJacquet B S ρ ((flattenedLeviEquiv F B S) l) _ = _
      rw [show flattenedLeviEquiv F B S l = m from MulEquiv.apply_symm_apply _ _,
        T.normalizedRefinedJacquet_mk, hhalf, Units.val_one, one_smul]
    rw [houter, ← hinner]
    exact Jacquet.mk_apply_subgroup σ (refinedUnipotent F (B.flatten S) R) ⟨l, hl⟩ _
  let f := Jacquet.lift ρ (refinedUnipotent F B (B.composeRefinement S R))
    (refinedJacquetMk (B.flatten S) R σ ∘ₗ refinedJacquetMk B S ρ)
    (fun g => LinearMap.ext (invariant g))
  have hf : Function.Surjective f := by
    intro y
    obtain ⟨x, rfl⟩ := Jacquet.mk_surjective σ (refinedUnipotent F (B.flatten S) R) y
    obtain ⟨v, rfl⟩ := Jacquet.mk_surjective ρ (refinedUnipotent F B S) x
    exact ⟨refinedJacquetMk B (B.composeRefinement S R) ρ v, rfl⟩
  exact hf.nontrivial

/-- A maximal nonzero refinement gives a nonzero normalized quasicuspidal Jacquet module. -/
theorem localFieldMinimalRefinedJacquet : LocalFieldMinimalRefinedJacquetStatement.{uF, uV} := by
  intro F _ T n B
  let := T.topology
  intro A hA
  let : Nontrivial A := hA
  classical
  let P : ℕ → Prop := fun k => ∃ S : BlockRefinement B, (B.flatten S).length = k ∧
    Nontrivial (RefinedJacquetModule B S A.representation)
  have hwhole : P (B.flatten (wholeRefinement B)).length :=
    ⟨wholeRefinement B, rfl, wholeRefinement_nontrivial B A.representation⟩
  obtain ⟨S, hlength, hS⟩ := Nat.findGreatest_spec (P := P)
    (B.flatten (wholeRefinement B)).length_le hwhole
  refine ⟨S, hS, fun R hproper => not_nontrivial_iff_subsingleton.mp ?_⟩
  intro hR
  have hlt : Nat.findGreatest P n < (B.flatten (B.composeRefinement S R)).length := by
    rw [← hlength, ← B.flatten_composeRefinement S R]
    exact (B.flatten S).length_lt_flatten R F hproper
  exact Nat.findGreatest_is_greatest hlt (B.flatten (B.composeRefinement S R)).length_le
    ⟨B.composeRefinement S R, rfl, nontrivial_composeRefinement T B S R A.representation hR⟩

end Langlands.AllField.CuspidalSupport
