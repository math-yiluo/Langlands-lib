import Langlands.Representation.RealReductive.OrthogonalSumCommutant
import Langlands.Representation.RealReductive.UnitaryFiniteCommutantDecomposition
import Langlands.Representation.RealReductive.FullSliceCharacterSum
import Langlands.Representation.RealReductive.VoganRefinedTransport
import Langlands.Representation.RealReductive.CompactCentreTraceTransfer
import Mathlib.Algebra.Module.Shrink
import Mathlib.Analysis.Normed.Module.Shrink

/-! # Decomposing unitary representations from a finite sum on a subgroup -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Langlands.Archimedean
open scoped InnerProductSpace
namespace Langlands.RealReductive.HilbertRepresentation
universe v w z i k
variable {G : Type v} [Group G] [TopologicalSpace G]
  {π : HilbertRepresentation.{v,z} G} {τ : HilbertRepresentation.{v,k} G}
  {ι : Type i} [Fintype ι] {δ : ι → HilbertRepresentation.{v,w} G}

section Embedding
variable (j : τ.Space →ₗᵢ[ℂ] π.Space) (hj : ∀ g x, j (τ.action g x) = π.action g (j x))
  (hu : π.IsUnitary)

include hj hu in
theorem isUnitary_of_isometricEmbedding : τ.IsUnitary := by
  intro g x y
  rw [← j.inner_map_map, hj, hj, hu, j.inner_map_map]

/-- Extend a commuting operator on a closed subrepresentation by zero on
the orthogonal complement. -/
def extendCommutant (hj : ∀ g x, j (τ.action g x) = π.action g (j x)) (hu : π.IsUnitary) :
    τ.commutant →ₗ[ℂ] π.commutant where
  toFun T := by
    let p := j.toContinuousLinearMap.adjoint
    have hp : ∀ g x, p (π.action g x) = τ.action g (p x) :=
      adjoint_mem_boundedIntertwiners τ.action π.action (isUnitary_of_isometricEmbedding j hj hu)
        hu ⟨j.toContinuousLinearMap,hj⟩
    refine ⟨j.toContinuousLinearMap.comp (T.val.comp p),
      (Subalgebra.mem_centralizer_iff ℂ).mpr ?_⟩
    rintro _ ⟨g,rfl⟩
    apply ContinuousLinearMap.ext
    intro x
    have ht : τ.action g (T.val (p x)) = T.val (τ.action g (p x)) :=
      DFunLike.congr_fun ((Subalgebra.mem_centralizer_iff ℂ).mp T.property _ ⟨g,rfl⟩) (p x)
    change π.action g (j (T.val (p x))) = j (T.val (p (π.action g x)))
    rw [hp,← hj,ht]
  map_add' := by intros; ext; simp
  map_smul' := by intros; ext; simp

theorem extendCommutant_injective : Function.Injective (extendCommutant j hj hu) := by
  intro T U he
  apply Subtype.ext
  apply ContinuousLinearMap.ext
  intro x
  have hx : j.toContinuousLinearMap.adjoint (j x) = x := DFunLike.congr_fun j.adjoint_comp_self x
  have h := DFunLike.congr_fun (congrArg Subtype.val he) (j x)
  change j (T.val (j.toContinuousLinearMap.adjoint (j x))) =
    j (U.val (j.toContinuousLinearMap.adjoint (j x))) at h
  rw [hx] at h
  exact j.injective h

include hj hu in
/-- An irreducible subrepresentation is isometrically equivalent to one
of the summands, even when the Hilbert spaces have different universes. -/
theorem IsOrthogonalSumOf.exists_equiv_of_embedding (hs : π.IsOrthogonalSumOf δ)
    (hi : τ.IsIrreducible) : ∃ a, ∃ e : (δ a).Space ≃ₗᵢ[ℂ] τ.Space,
      ∀ g x, e ((δ a).action g x) = τ.action g (e x) := by
  obtain ⟨b,hb,_,hsum⟩ := hs
  have ht := isUnitary_of_isometricEmbedding j hj hu
  let p := j.toContinuousLinearMap.adjoint
  have hp : ∀ g x, p (π.action g x) = τ.action g (p x) :=
    adjoint_mem_boundedIntertwiners τ.action π.action ht hu ⟨j.toContinuousLinearMap,hj⟩
  have : Nontrivial τ.Space := hi.1
  obtain ⟨x,hx⟩ := exists_ne (0 : τ.Space)
  obtain ⟨y,hy⟩ := hsum (j x)
  change ∑ a, b a (y a) = j x at hy
  obtain ⟨a,ha⟩ : ∃ a, p (b a (y a)) ≠ 0 := by
    by_contra! h
    have he : p (j x) = x := DFunLike.congr_fun j.adjoint_comp_self x
    rw [← hy, map_sum, Finset.sum_eq_zero (fun a _ => h a)] at he
    exact hx he.symm
  let T : boundedIntertwiners (δ a).action τ.action :=
    ⟨p.comp (b a).toContinuousLinearMap,fun g z => by
      change p (b a ((δ a).action g z)) = _
      rw [(hb a).2,hp]; rfl⟩
  exact ⟨a,exists_linearIsometryEquiv_of_nonzero_boundedIntertwiner _ _
    (isUnitary_of_isometricEmbedding (b a) (hb a).2 hu) ht (hb a).1 hi T
    (fun h => ha (DFunLike.congr_fun h (y a)))⟩

include hj hu in
/-- A subrepresentation of a finite orthogonal sum has a finite orthogonal
decomposition using the given Hilbert models. -/
theorem IsOrthogonalSumOf.exists_subrepresentation_sum (hs : π.IsOrthogonalSumOf δ) :
    ∃ (n : ℕ) (a : Fin n → ι), τ.IsOrthogonalSumOf (fun k => δ (a k)) := by
  let := hs.finiteDimensional_commutant hu
  let := FiniteDimensional.of_injective _ (extendCommutant_injective j hj hu)
  obtain ⟨n,ρ,_,_,hρ⟩ := τ.exists_isOrthogonalSumOf_of_finiteDimensional_commutant
    (isUnitary_of_isometricEmbedding j hj hu)
  obtain ⟨b,hb,_,_⟩ := id hρ
  choose a e he using fun k => hs.exists_equiv_of_embedding (j.comp (b k))
    (fun g x => (congrArg j ((hb k).2 g x)).trans (hj g _)) hu (hb k).1
  exact ⟨n,a,hρ.of_summandIsometries e he⟩
end Embedding

theorem IsOrthogonalSumOf.small (hs : π.IsOrthogonalSumOf δ) : Small.{w} π.Space := by
  obtain ⟨_,_,_,hsum⟩ := hs.reindex (Fintype.equivFin ι).symm
  exact small_of_surjective hsum

private theorem exists_small_model (τ : HilbertRepresentation.{v,k} G) [Small.{w} τ.Space] :
    ∃ σ : HilbertRepresentation.{v,w} G, ∃ e : σ.Space ≃ₗᵢ[ℂ] τ.Space,
      ∀ g x, e (σ.action g x) = τ.action g (e x) := by
  let E := Shrink.{w} τ.Space
  let l : E ≃ₗ[ℂ] τ.Space := Shrink.linearEquiv ℂ τ.Space
  let : InnerProductSpace ℂ E :=
    { toNormedSpace := inferInstance
      inner := fun x y => ⟪l x, l y⟫_ℂ
      norm_sq_eq_re_inner := fun x => InnerProductSpace.norm_sq_eq_re_inner (l x)
      conj_inner_symm := fun x y => InnerProductSpace.conj_inner_symm (l x) (l y)
      add_left := fun x y t => by
        change ⟪l (x + y), l t⟫_ℂ = ⟪l x, l t⟫_ℂ + ⟪l y, l t⟫_ℂ
        rw [l.map_add, inner_add_left]
      smul_left := fun x y c => by
        change ⟪l (c • x), l y⟫_ℂ = (starRingEnd ℂ) c * ⟪l x, l y⟫_ℂ
        rw [l.map_smul, inner_smul_left] }
  let L : E ≃ₗᵢ[ℂ] τ.Space := { l with norm_map' := fun _ => rfl }
  let : CompleteSpace E := L.toIsometryEquiv.completeSpace
  exact ⟨τ.transport L.symm,(τ.transportEquiv L.symm).symm,τ.transportEquiv_symm_intertwines L.symm⟩

theorem IsOrthogonalSumOf.exists_small_summands [Small.{k} π.Space]
    (hs : π.IsOrthogonalSumOf δ) :
    ∃ ρ : ι → HilbertRepresentation.{v,k} G, π.IsOrthogonalSumOf ρ := by
  obtain ⟨j,_,_,_⟩ := id hs
  have (a : ι) : Small.{k} (δ a).Space := small_of_injective (j a).injective
  choose ρ e he using fun a => exists_small_model.{v,k,w} (δ a)
  exact ⟨ρ,hs.of_summandIsometries e he⟩

section Restrict
variable {H : Subgroup G} {σ : ι → HilbertRepresentation.{v,w} H}

/-- A finite decomposition on a subgroup bounds the commutant on the
whole group by the dimension of the commutant on the subgroup. -/
theorem finiteDimensional_commutant_of_restrict (hu : π.IsUnitary)
    (hs : (π.restrict H).IsOrthogonalSumOf σ) : FiniteDimensional ℂ π.commutant ∧
    Module.finrank ℂ π.commutant ≤ Module.finrank ℂ (π.restrict H).commutant := by
  have hsub : π.commutant ≤ (π.restrict H).commutant := by
    intro T ht
    refine (Subalgebra.mem_centralizer_iff ℂ).mpr ?_
    rintro _ ⟨g,rfl⟩
    exact (Subalgebra.mem_centralizer_iff ℂ).mp ht _ ⟨(g : G),rfl⟩
  let := hs.finiteDimensional_commutant (fun g => hu (g : G))
  let L : π.commutant →ₗ[ℂ] (π.restrict H).commutant :=
    Submodule.inclusion (show π.commutant.toSubmodule ≤ (π.restrict H).commutant.toSubmodule from hsub)
  have hL : Function.Injective L := Submodule.inclusion_injective _
  exact ⟨FiniteDimensional.of_injective L hL, LinearMap.finrank_le_finrank_of_injective hL⟩

/-- From a finite orthogonal sum on a subgroup, decompose the whole unitary
representation. Each irreducible summand restricts to an orthogonal sum drawn
from the given family. The output spaces have the universe of this family. -/
theorem exists_isOrthogonalSumOf_of_restrict (hu : π.IsUnitary)
    (hs : (π.restrict H).IsOrthogonalSumOf σ) :
    ∃ (n : ℕ) (ρ : Fin n → HilbertRepresentation.{v,w} G),
      n ≤ Module.finrank ℂ (π.restrict H).commutant ∧ π.IsOrthogonalSumOf ρ ∧
      ∀ a, (ρ a).IsUnitary ∧ ∃ (m : ℕ) (f : Fin m → ι),
        ((ρ a).restrict H).IsOrthogonalSumOf (fun b => σ (f b)) := by
  obtain ⟨hfin,hle⟩ := finiteDimensional_commutant_of_restrict hu hs
  obtain ⟨n,τ,hn,_,hτ⟩ := π.exists_isOrthogonalSumOf_of_finiteDimensional_commutant hu
  have : Small.{w} π.Space := hs.small
  obtain ⟨ρ,hρ⟩ := hτ.exists_small_summands
  refine ⟨n,ρ,hn.trans hle,hρ,?_⟩
  obtain ⟨j,hj,_,_⟩ := hρ
  exact fun a => ⟨isUnitary_of_isometricEmbedding (j a) (hj a).2 hu,
    hs.exists_subrepresentation_sum (π := π.restrict H) (τ := (ρ a).restrict H) (j a)
      (fun g => (hj a).2 g) (fun g => hu g)⟩
end Restrict

end Langlands.RealReductive.HilbertRepresentation
