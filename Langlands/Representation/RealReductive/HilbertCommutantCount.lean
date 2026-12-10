import Langlands.Representation.RealReductive.Vogan.PrincipalSeries
import Langlands.Representation.Unitary.IrreducibleIntertwining
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! # Counting orthogonal summands by the commutant -/

noncomputable section

set_option autoImplicit false

open scoped BigOperators InnerProductSpace

namespace Langlands.RealReductive.HilbertRepresentation

universe u v w i

variable {G : Type u} [Group G] [TopologicalSpace G]
  (π : HilbertRepresentation.{u, v} G)

/-- The algebra of bounded complex-linear operators commuting with the action. -/
abbrev commutant : Subalgebra ℂ (π.Space →L[ℂ] π.Space) :=
  Subalgebra.centralizer ℂ (Set.range π.action)

private def commutingProjection (hπ : π.IsUnitary) (U : Submodule ℂ π.Space)
    [U.HasOrthogonalProjection] (hU : ∀ g, ∀ x ∈ U, π.action g x ∈ U) :
    π.commutant := by
  refine ⟨U.starProjection, (Subalgebra.mem_centralizer_iff ℂ).mpr ?_⟩
  rintro _ ⟨g, rfl⟩
  let ρ : Representation ℂ G π.Space :=
    ContinuousLinearMap.toLinearMapRingHom.toMonoidHom.comp π.action
  have hρ (g : G) (x : π.Space) : ‖ρ g x‖ = ‖x‖ := by
    change ‖π.action g x‖ = ‖x‖
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    simpa only [inner_self_eq_norm_sq] using congrArg (fun z : ℂ => RCLike.re z) (hπ g x x)
  ext x
  exact (Langlands.Analysis.starProjection_map_of_invariant ρ hρ U hU g x).symm

/-- A finite orthogonal sum of nonzero unitary subrepresentations has irreducible
summands if their number reaches the dimension bound for the ambient commutant. -/
theorem isOrthogonalSumOf_of_finrank_commutant_le {ι : Type i} [Fintype ι]
    (pieces : ι → HilbertRepresentation.{u, w} G)
    (hπ : π.IsUnitary) [FiniteDimensional ℂ π.commutant]
    (hbound : Module.finrank ℂ π.commutant ≤ Fintype.card ι)
    (hne : ∀ a, Nontrivial (pieces a).Space)
    (j : (a : ι) → (pieces a).Space →ₗᵢ[ℂ] π.Space)
    (hj : ∀ a g x, j a ((pieces a).action g x) = π.action g (j a x))
    (horth : ∀ a b, a ≠ b → ∀ x y, ⟪j a x, j b y⟫_ℂ = 0)
    (hsum : Function.Surjective (fun x : (a : ι) → (pieces a).Space =>
      ∑ a, j a (x a))) :
    π.IsOrthogonalSumOf pieces := by
  classical
  let V (a : ι) : Submodule ℂ π.Space := LinearMap.range (j a).toLinearMap
  let (a : ι) : CompleteSpace (V a) :=
    (j a).isometry.isClosedEmbedding.isClosed_range.completeSpace_coe
  have hV (a : ι) (g : G) (x : π.Space) (hx : x ∈ V a) : π.action g x ∈ V a := by
    obtain ⟨y, rfl⟩ := hx
    exact ⟨(pieces a).action g y, hj a g y⟩
  let p (a : ι) : π.commutant := π.commutingProjection hπ (V a) (hV a)
  have hsame (a : ι) (x : (pieces a).Space) :
      (p a : π.Space →L[ℂ] π.Space) (j a x) = j a x :=
    Submodule.starProjection_eq_self_iff.mpr ⟨x, rfl⟩
  have hother (a b : ι) (hab : a ≠ b) (x : (pieces b).Space) :
      (p a : π.Space →L[ℂ] π.Space) (j b x) = 0 := by
    have hx : j b x ∈ (V a)ᗮ := by
      rw [Submodule.mem_orthogonal]
      rintro _ ⟨y, rfl⟩
      exact horth a b hab y x
    change (↑((V a).orthogonalProjectionOnto (j b x)) : π.Space) = 0
    rw [Submodule.orthogonalProjectionOnto_apply_of_mem_orthogonal hx]
    rfl
  have hdiag (c : ι → ℂ) (a : ι) (x : (pieces a).Space) :
      ((∑ b, c b • p b : π.commutant) : π.Space →L[ℂ] π.Space) (j a x) =
        c a • j a x := by
    change ((π.commutant.val (∑ b, c b • p b)) : π.Space →L[ℂ] π.Space) (j a x) = _
    rw [map_sum, sum_apply, Finset.sum_eq_single a]
    · exact congrArg (c a • ·) (hsame a x)
    · exact fun b _ hba => by
        change c b • (p b : π.Space →L[ℂ] π.Space) (j a x) = 0
        rw [hother b a hba x, smul_zero]
    · exact fun ha => (ha (Finset.mem_univ _)).elim
  have hp : LinearIndependent ℂ p := by
    refine Fintype.linearIndependent_iff.mpr fun c hc a => ?_
    let := hne a
    obtain ⟨x, hx⟩ := exists_ne (0 : (pieces a).Space)
    have hjx : j a x ≠ 0 := fun h => hx ((j a).injective (h.trans (map_zero (j a)).symm))
    have hz : c a • j a x = 0 := by
      rw [← hdiag c a x, hc]
      rfl
    exact (smul_eq_zero.mp hz).resolve_right hjx
  let b := basisOfLinearIndependentOfCardEqFinrank' p hp
    (le_antisymm hp.fintype_card_le_finrank hbound)
  refine ⟨j, fun a => ⟨⟨hne a, ?_⟩, hj a⟩, horth, hsum⟩
  intro W hWc hWi
  by_cases hW0 : W = ⊥
  · exact Or.inl hW0
  right
  let U := W.map (j a).toLinearMap
  have hUc : IsClosed (U : Set π.Space) :=
    (j a).isometry.isClosedEmbedding.isClosedMap _ hWc
  let : CompleteSpace U := hUc.completeSpace_coe
  have hUi (g : G) (x : π.Space) (hx : x ∈ U) : π.action g x ∈ U := by
    obtain ⟨y, hy, rfl⟩ := hx
    exact ⟨(pieces a).action g y, hWi g y hy, hj a g y⟩
  let q := π.commutingProjection hπ U hUi
  have hq : ∑ k, (b.repr q k) • p k = q := by
    simpa only [b, coe_basisOfLinearIndependentOfCardEqFinrank'] using b.sum_repr q
  have hscalar (x : (pieces a).Space) :
      U.starProjection (j a x) = b.repr q a • j a x := by
    change (q : π.Space →L[ℂ] π.Space) (j a x) = _
    conv_lhs => rw [← hq]
    exact hdiag (fun k => b.repr q k) a x
  obtain ⟨x, hxW, hx⟩ := W.ne_bot_iff.mp hW0
  have hjx : j a x ≠ 0 := fun h => hx ((j a).injective (h.trans (map_zero (j a)).symm))
  have hqx : U.starProjection (j a x) = j a x :=
    Submodule.starProjection_eq_self_iff.mpr ⟨x, hxW, rfl⟩
  have hcoeff : b.repr q a = 1 := by
    apply smul_left_injective ℂ hjx
    change b.repr q a • j a x = (1 : ℂ) • j a x
    rw [one_smul, ← hscalar, hqx]
  refine Submodule.eq_top_iff'.mpr fun y => ?_
  have hy : j a y ∈ U :=
    Submodule.starProjection_eq_self_iff.mp (by rw [hscalar y, hcoeff, one_smul])
  obtain ⟨z, hz, heq⟩ := hy
  exact (j a).injective heq ▸ hz

end Langlands.RealReductive.HilbertRepresentation
