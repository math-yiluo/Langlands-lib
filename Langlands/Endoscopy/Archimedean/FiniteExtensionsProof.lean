import Langlands.Endoscopy.Archimedean.FiniteExtensions
import Langlands.Representation.RealReductive.CayleyWallConstituent

noncomputable section

open Langlands.RealReductive Langlands.Archimedean
open scoped InnerProductSpace

set_option autoImplicit false

namespace Langlands.Endoscopy.Archimedean

universe v w i

namespace FiniteExtensions

variable {G : Type v} [Group G] [TopologicalSpace G]

open HilbertRepresentation ContinuousLinearMap

private theorem frobenius_ne_zero (H : Subgroup G) [H.Normal] [Fintype (G ⧸ H)]
    (σ : HilbertRepresentation.{v,w} H) (π : HilbertRepresentation.{v,i} G)
    (j : σ.Space →L[ℂ] π.Space) (hn : j ≠ 0)
    (hj : ∀ (h : H) x, j (σ.action h x) = π.action (h : G) (j x)) :
    finiteIndexFrobeniusSum H π j ≠ 0 := by
  intro h
  apply hn
  refine ContinuousLinearMap.ext fun x => ?_
  have hx := finiteIndexFrobeniusSum_apply H π j
    (finiteIndexInducedIdentityInclusion H σ.action x)
  rw [h, zero_apply, Finset.sum_eq_single (1 : G ⧸ H)] at hx
  · rw [finiteIndexInducedIdentityInclusion_apply, ite_eq_left rfl, hj,
      ← mul_apply_eq_comp, ← map_mul, show (1 : G ⧸ H).out⁻¹ *
        (finiteIndexIdentityRepresentative H : G) = 1 from inv_mul_cancel _, map_one,
      one_apply_eq_self] at hx
    exact hx.symm
  · intro q _ hq
    rw [finiteIndexInducedIdentityInclusion_apply, ite_eq_right hq, map_zero, map_zero]
  · simp

private theorem nonzero_on_summand {P : Type*} [NormedAddCommGroup P]
    [InnerProductSpace ℂ P] {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (s : Finset (Submodule ℂ P)) (hs : s.sup id = ⊤) (T : P →L[ℂ] E) (hn : T ≠ 0) :
    ∃ U : ↥s, T.comp U.val.subtypeL ≠ 0 := by
  by_contra! h
  have hker : s.sup id ≤ LinearMap.ker T.toLinearMap := by
    refine Finset.sup_le fun U hU x hx => ?_
    exact DFunLike.congr_fun (h ⟨U,hU⟩) (⟨x,hx⟩ : U)
  rw [hs] at hker
  exact hn (ContinuousLinearMap.ext fun x => hker (Submodule.mem_top (x := x)))

end FiniteExtensions

open FiniteExtensions HilbertRepresentation

/-- Finiteness over a fixed constituent by finite-index induction. -/
theorem finiteExtensions : FiniteExtensionsStatement.{v,w,i} := by
  classical
  intro G _ _ _ H _ _ σ hi hu Q hQ
  let _ := Fintype.ofFinite (G ⧸ H)
  let ρ := finiteIndexInducedAction H σ.action
  obtain ⟨s,hs⟩ := exists_finiteOrthogonalIrreducibleDecomposition_finiteIndexInducedAction
    H σ.action hu hi
  let stable (U : ↥s) := (hs.1 U.val U.property).2.choose
  let act (U : ↥s) := invariantSubmoduleRepresentation ρ U.val (stable U)
  let realizes (U : ↥s) (π : HilbertRepresentation.{v,i} G) :=
    ∃ e : U.val ≃ₗᵢ[ℂ] π.Space, ∀ g x, e (act U g x) = π.action g (e x)
  have hmodel (π) (hπ : π ∈ Q) : ∃ U, realizes U π := by
    obtain ⟨hπi,hπu,j,hn,hj⟩ := hQ π hπ
    let T := finiteIndexFrobeniusSum H π j
    obtain ⟨U,hU⟩ := nonzero_on_summand s hs.2.2 T (frobenius_ne_zero H σ π j hn hj)
    let _ : CompleteSpace U.val := (hs.1 U.val U.property).1.completeSpace_coe
    have he : T.comp U.val.subtypeL ∈ boundedIntertwiners (act U) π.action :=
      fun g x => finiteIndexFrobeniusSum_intertwines H σ.action π j hj g x.val
    exact ⟨U, exists_linearIsometryEquiv_of_nonzero_boundedIntertwiner (act U) π.action
      (inner_invariantSubmoduleRepresentation ρ U.val (stable U)
        (inner_finiteIndexInducedAction H σ.action hu)) hπu
      (hs.1 U.val U.property).2.choose_spec hπi ⟨_, he⟩ hU⟩
  let A := {U : ↥s // ∃ π ∈ Q, realizes U π}
  have hex : ∀ U : A, ∃ π ∈ Q, realizes U.val π := fun U => U.property
  choose r hr he using hex
  refine ⟨Set.range r, ?_, Set.finite_range r, ?_⟩
  · rintro _ ⟨U,rfl⟩
    exact hr U
  intro π hπ
  obtain ⟨U,hU⟩ := hmodel π hπ
  let a : A := ⟨U,π,hπ,hU⟩
  obtain ⟨e,he₁⟩ := hU
  obtain ⟨f,hf⟩ := he a
  refine ⟨r a, Set.mem_range_self a, e.symm.trans f, fun g x => ?_⟩
  have h : e.symm (π.action g x) = act U g (e.symm x) := by
    apply e.injective
    rw [e.apply_symm_apply, he₁, e.apply_symm_apply]
  change f (e.symm (π.action g x)) = _
  rw [h]
  exact hf g (e.symm x)

end Langlands.Endoscopy.Archimedean
