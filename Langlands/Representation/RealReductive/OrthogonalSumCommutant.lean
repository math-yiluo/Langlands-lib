import Langlands.Representation.RealReductive.HilbertCommutantCount
import Langlands.Representation.Archimedean.FiniteIndexInductionDecomposition
import Langlands.Representation.RealReductive.VoganPrincipalSeriesDecomposition

/-! # Commutant dimension for finite orthogonal sums -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Langlands.Archimedean
open scoped Classical InnerProductSpace
namespace Langlands.RealReductive
universe u v w z i
variable {G : Type v} [Group G] [TopologicalSpace G]
namespace HilbertRepresentation
variable {π : HilbertRepresentation.{v,z} G} {σ τ : HilbertRepresentation.{v,w} G}
  {ι : Type i} [Fintype ι] {δ : ι → HilbertRepresentation.{v,w} G}

private theorem intertwiner_zero_of_not_equivalent
    (hu : σ.IsUnitary) (hv : τ.IsUnitary) (hi : σ.IsIrreducible) (hj : τ.IsIrreducible)
    (hn : ¬σ.IsEquivalent τ) (T : boundedIntertwiners σ.action τ.action) : T.val = 0 := by
  by_contra he
  obtain ⟨e,he⟩ := exists_linearIsometryEquiv_of_nonzero_boundedIntertwiner
    σ.action τ.action hu hv hi hj T he
  exact hn ⟨e.toContinuousLinearEquiv, he⟩

private theorem exists_intertwiner_test
    (hu : σ.IsUnitary) (hv : τ.IsUnitary) (hi : σ.IsIrreducible) (hj : τ.IsIrreducible) :
    ∃ f : (σ.Space →L[ℂ] τ.Space) →ₗ[ℂ] ℂ,
      ∀ T : boundedIntertwiners σ.action τ.action, f T.val = 0 → T.val = 0 := by
  by_cases he : σ.IsEquivalent τ
  · obtain ⟨e, he⟩ := he
    let : Nontrivial σ.Space := hi.1
    obtain ⟨x,hx⟩ := exists_ne (0 : σ.Space)
    let f : (σ.Space →L[ℂ] τ.Space) →ₗ[ℂ] ℂ :=
      { toFun := fun T => ⟪x, e.symm (T x)⟫_ℂ
        map_add' := by intros; simp
        map_smul' := by intros; simp }
    refine ⟨f, fun T hT => ?_⟩
    let B := e.symm.toContinuousLinearMap.comp T.val
    have hc (g : G) : Commute B (σ.action g) := by
      apply ContinuousLinearMap.ext
      intro y
      change e.symm (T.val (σ.action g y)) = σ.action g (e.symm (T.val y))
      apply e.injective
      rw [he, e.apply_symm_apply, e.apply_symm_apply, T.property]
    obtain ⟨c,hc⟩ := exists_eq_scalar_of_unitary_commute σ.action hu hi B hc
    have heq (y : σ.Space) : e.symm (T.val y) = c • y := DFunLike.congr_fun hc y
    change ⟪x, e.symm (T.val x)⟫_ℂ = 0 at hT
    rw [heq, inner_smul_right] at hT
    have hz := (mul_eq_zero.mp hT).resolve_right (mt inner_self_eq_zero.mp hx)
    apply ContinuousLinearMap.ext
    intro y
    apply e.symm.injective
    simp [heq, hz]
  · exact ⟨0, fun T _ => intertwiner_zero_of_not_equivalent hu hv hi hj he T⟩

/-- The entry of a bounded operator between two summands, in their given Hilbert models. -/
def summandEntry (a : σ.Space →ₗᵢ[ℂ] π.Space) (b : τ.Space →ₗᵢ[ℂ] π.Space) :
    π.commutant →ₗ[ℂ] (σ.Space →L[ℂ] τ.Space) where
  toFun T := b.toContinuousLinearMap.adjoint.comp (T.val.comp a.toContinuousLinearMap)
  map_add' := by intros; ext; simp
  map_smul' := by intros; ext; simp

theorem summandEntry_mem_boundedIntertwiners
    (a : σ.Space →ₗᵢ[ℂ] π.Space) (b : τ.Space →ₗᵢ[ℂ] π.Space)
    (ha : ∀ g x, a (σ.action g x) = π.action g (a x))
    (hb : ∀ g x, b (τ.action g x) = π.action g (b x))
    (hπ : π.IsUnitary) (hτ : τ.IsUnitary) (T : π.commutant) :
    summandEntry a b T ∈ boundedIntertwiners σ.action τ.action := by
  have hB := adjoint_mem_boundedIntertwiners τ.action π.action hτ hπ ⟨b.toContinuousLinearMap, hb⟩
  intro g x
  have ht : π.action g (T.val (a x)) = T.val (π.action g (a x)) :=
    DFunLike.congr_fun ((Subalgebra.mem_centralizer_iff ℂ).mp T.property _ ⟨g,rfl⟩) (a x)
  change b.toContinuousLinearMap.adjoint (T.val (a (σ.action g x))) = _
  rw [ha, ← ht]
  exact hB g _

/-- Each ordered pair of equivalent summands contributes at most one independent
scalar to the commutant. A finite superset of these pairs suffices. -/
theorem IsOrthogonalSumOf.commutant_bound (h : π.IsOrthogonalSumOf δ) (hu : π.IsUnitary)
    (s : Finset (ι × ι)) (hs : ∀ a b, (δ a).IsEquivalent (δ b) → (a,b) ∈ s) :
    FiniteDimensional ℂ π.commutant ∧ Module.finrank ℂ π.commutant ≤ s.card := by
  obtain ⟨j,hj,_,hsum⟩ := h
  have hu' (a : ι) : (δ a).IsUnitary := by
    intro g x y
    rw [← (j a).inner_map_map, (hj a).2 g x, (hj a).2 g y, hu, (j a).inner_map_map]
  choose f hf using fun a b => exists_intertwiner_test (hu' a) (hu' b) (hj a).1 (hj b).1
  let L : π.commutant →ₗ[ℂ] (↥s → ℂ) := LinearMap.pi fun p =>
    (f p.val.1 p.val.2).comp (summandEntry (j p.val.1) (j p.val.2))
  have hL : Function.Injective L := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro T hzero
    have he (a b : ι) : summandEntry (j a) (j b) T = 0 := by
      have hm := summandEntry_mem_boundedIntertwiners (j a) (j b) (hj a).2 (hj b).2 hu (hu' b) T
      by_cases hp : (a,b) ∈ s
      · exact hf a b ⟨_,hm⟩ (congrFun hzero ⟨(a,b),hp⟩)
      · exact intertwiner_zero_of_not_equivalent (hu' a) (hu' b) (hj a).1 (hj b).1
          (fun h => hp (hs a b h)) ⟨_,hm⟩
    apply Subtype.ext
    change T.val = 0
    apply ContinuousLinearMap.ext
    intro x
    apply ext_inner_left ℂ
    intro y
    obtain ⟨z,rfl⟩ := hsum x
    obtain ⟨w,rfl⟩ := hsum y
    rw [zero_apply, inner_zero_right, map_sum, inner_sum]
    apply Finset.sum_eq_zero
    intro a _
    rw [sum_inner]
    apply Finset.sum_eq_zero
    intro b _
    change ⟪(j b).toContinuousLinearMap (w b), T.val (j a (z a))⟫_ℂ = 0
    rw [← ContinuousLinearMap.adjoint_inner_right]
    change ⟪w b, summandEntry (j a) (j b) T (z a)⟫_ℂ = 0
    rw [he, zero_apply, inner_zero_right]
  let := FiniteDimensional.of_injective L hL
  refine ⟨inferInstance, ?_⟩
  simpa using LinearMap.finrank_le_finrank_of_injective hL

theorem IsOrthogonalSumOf.finiteDimensional_commutant (h : π.IsOrthogonalSumOf δ)
    (hu : π.IsUnitary) : FiniteDimensional ℂ π.commutant :=
  (h.commutant_bound hu Finset.univ (fun _ _ _ => Finset.mem_univ _)).1

end HilbertRepresentation

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] [IsTopologicalGroup G] {R : RealReductiveGroup A G}

/-- Finiteness of the commutant in the imaginary unitary induction problem. -/
theorem ParabolicPair.finiteDimensional_commutant_normalizedInduction (P : ParabolicPair R)
    (σ : HilbertRepresentation.{v,w} P.zeroLeviSubgroup) (ν : P.ComplexDual)
    (hI : R.IsInnerType) (hi : σ.IsIrreducible) (hu : σ.IsUnitary)
    (hν : ∀ H, (ν H).re = 0) : FiniteDimensional ℂ (P.normalizedInduction σ ν).commutant := by
  obtain ⟨_, _, h⟩ := P.exists_isOrthogonalSumOf_normalizedInduction σ ν hI hi hu hν
  exact h.finiteDimensional_commutant (P.isUnitary_normalizedInduction σ ν hI hu hν)

end Langlands.RealReductive
