import Langlands.Representation.RealReductive.ParabolicRefinementStructureStatement
import Langlands.Representation.RealReductive.ParabolicRefinementLevi
import Langlands.Representation.RealReductive.ParabolicRefinementRho

/-! # Proof of the Langlands decomposition of a refined parabolic pair -/

set_option autoImplicit false

namespace Langlands.RealReductive

open scoped Pointwise

universe u v

namespace ParabolicPair

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} (P : ParabolicPair R) (Q : ParabolicPair P.zeroLevi)

/-- The zero Levi subgroup of the refinement is `M_Q`, seen in `G` through `M_P`. -/
theorem refinement_zeroLeviSubgroup_eq_map :
    (P.refinement Q).zeroLeviSubgroup = Q.zeroLeviSubgroup.map P.zeroLeviSubgroup.subtype := by
  ext g
  constructor
  · intro hg
    let m := (P.refinementZeroLeviEquiv Q).symm ⟨g, hg⟩
    refine Subgroup.mem_map.mpr ⟨m.val, m.prop, ?_⟩
    have h : (P.refinementZeroLeviEquiv Q m : G) = g :=
      congrArg Subtype.val ((P.refinementZeroLeviEquiv Q).apply_symm_apply ⟨g, hg⟩)
    exact (P.coe_refinementZeroLeviEquiv Q m).symm.trans h
  · rintro ⟨m, hm, rfl⟩
    exact (P.refinementZeroLeviEquiv Q ⟨m, hm⟩).prop

/-- On `𝔞_Q`, the half-sum of the refinement is `ρ_Q`. -/
theorem rho_refinement_left (X : Q.splitPart) :
    (P.refinement Q).rho (P.refinementSplitEquiv Q (X, 0)) = Q.rho X := by
  rw [P.rho_refinement Q X 0, map_zero, add_zero]

/-- On `𝔞_P`, the half-sum of the refinement is `ρ_P`. -/
theorem rho_refinement_right (Y : P.splitPart) :
    (P.refinement Q).rho (P.refinementSplitEquiv Q (0, Y)) = P.rho Y := by
  rw [P.rho_refinement Q 0 Y, map_zero, zero_add]

end ParabolicPair

/-- The refinement `P.refinement Q` has Langlands decomposition `M_Q (A_Q A_P) (N_Q N_P)` and
half-sum `ρ_Q` on `𝔞_Q`, `ρ_P` on `𝔞_P`. -/
theorem parabolicRefinementStructureStatement : ParabolicRefinementStructureStatement.{u, v} := by
  intro 𝔸 _ _ _ _ _ G _ _ _ R P Q
  exact ⟨P.refinement_splitSubgroup Q, P.refinement_nilradicalSubgroup Q,
    P.refinement_zeroLeviSubgroup_eq_map Q, P.rho_refinement_left Q, P.rho_refinement_right Q⟩

end Langlands.RealReductive
