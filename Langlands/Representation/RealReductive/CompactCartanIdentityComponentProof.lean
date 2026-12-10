import Langlands.Representation.RealReductive.CompactCartanIdentityComponentStatement
import Langlands.Representation.RealReductive.CartanDecompositionProof
import Langlands.Representation.RealReductive.PolarFactors

/-! # The compact Cartan criterion on the identity component -/

set_option autoImplicit false

namespace Langlands.RealReductive

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup 𝔸 G)

/-- The Cartan factorization places a compact point in every component. The
compact Cartan criterion depends only on the common Lie algebra and involution. -/
theorem compactCartanIdentityComponent : CompactCartanIdentityComponentStatement R := by
  let H := Subgroup.connectedComponentOfOne G
  have hnormal : H.Normal := by
    constructor
    intro x hx a
    have hc : Continuous fun y : G => a * y * a⁻¹ :=
      (continuous_const.mul continuous_id).mul continuous_const
    have h := hc.image_connectedComponent_subset (1 : G)
    rw [mul_one, mul_inv_cancel] at h
    exact h ⟨x, hx, rfl⟩
  have hsurj (q : G ⧸ H) : ∃ k : R.maximalCompact, ((k : G) : G ⧸ H) = q := by
    obtain ⟨Φ, hΦ⟩ := (cartanDecomposition 𝔸 G R).1
    obtain ⟨⟨k, X⟩, hk⟩ := Φ.surjective q.out
    have hfactor : (k : G) * R.exp (X : R.lieAlgebra) = q.out := by
      rw [← R.cartanMap_apply, ← congrFun hΦ (k, X)]
      exact hk
    have hq := QuotientGroup.out_eq' q
    rw [← hfactor, QuotientGroup.mk_mul,
      (QuotientGroup.eq_one_iff _).2 (R.exp_mem_connectedComponentOfOne _), mul_one] at hq
    exact ⟨k, hq⟩
  have hfinite : Finite (G ⧸ H) := by
    let : DiscreteTopology (G ⧸ H) := QuotientGroup.discreteTopology
      R.isOpen_connectedComponentOfOne
    have himage : (QuotientGroup.mk : G → G ⧸ H) '' (R.maximalCompact : Set G) = Set.univ :=
      Set.eq_univ_of_forall fun q => by
        obtain ⟨k, hk⟩ := hsurj q
        exact ⟨k, k.property, hk⟩
    have hc := R.isCompact_maximalCompact.image (QuotientGroup.continuous_mk (N := H))
    rw [himage, isCompact_iff_finite] at hc
    exact Set.finite_univ_iff.mp hc
  let criterion (L : LieSubalgebra ℝ 𝔸) : Prop :=
    ∃ h : LieSubalgebra ℝ L, h.IsCartanSubalgebra ∧
      ∀ x ∈ h, R.dagger (x : 𝔸) = -(x : 𝔸)
  have hcriterion {D : Type v} [Group D] [TopologicalSpace D] [IsTopologicalGroup D]
      (S : RealReductiveGroup 𝔸 D) (hd : S.dagger = R.dagger) :
      S.HasCompactCartan ↔ criterion S.lieAlgebra := by
    change (∃ h : LieSubalgebra ℝ S.lieAlgebra, h.IsCartanSubalgebra ∧ h ≤ S.realKAlgebra) ↔ _
    refine exists_congr fun h => and_congr_right fun _ => ?_
    constructor
    · exact fun hh x hx => hd ▸ S.mem_realKAlgebra.mp (hh hx)
    · exact fun hh x hx => S.mem_realKAlgebra.mpr (hd ▸ hh x hx)
  refine ⟨hnormal, hsurj, hfinite, ?_, ?_⟩
  · rw [hcriterion R.identityComponent rfl, hcriterion R rfl, R.identityComponent_lieAlgebra]
  · ext g
    rw [R.identityComponent.mem_maximalCompact_iff_dagger_mul_self, Subgroup.mem_comap,
      R.mem_maximalCompact_iff_dagger_mul_self]
    rfl

end Langlands.RealReductive
