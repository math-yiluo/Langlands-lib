import Mathlib.Topology.IsLocalHomeomorph
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.GroupTheory.Subgroup.Center

/-! # Finite central coverings of real reductive groups

Wallach's real reductive groups (Wallach 1988, §2.1.1, printed p. 42) are finite coverings
of open subgroups of the real points of a self-adjoint algebraic group. The module
`Langlands.Representation.RealReductive.Basic` describes the linear group `G` through
`RealReductiveGroup 𝔸 G`; a covering group enters as a topological group `Gcov` with a
surjective homomorphism `p : Gcov →* G` that is a local homeomorphism and has finite
central kernel. The linear group is the case `p = id`.
-/

namespace Langlands.RealReductive

universe u v

/-- **A finite central covering** `p : Gcov →* G` of topological groups (Wallach 1988, §2.1.1,
printed p. 42, where the covering of the linear group is finite): `p` is surjective, a local
homeomorphism, and its kernel is a finite subgroup of the centre of `Gcov`. -/
structure IsFiniteCentralCover {Gcov : Type u} {G : Type v} [Group Gcov] [TopologicalSpace Gcov]
    [Group G] [TopologicalSpace G] (p : Gcov →* G) : Prop where
  /-- `p` is onto. -/
  surjective : Function.Surjective p
  /-- `p` is a local homeomorphism. -/
  isLocalHomeomorph : IsLocalHomeomorph p
  /-- The kernel of `p` is finite. -/
  finite_ker : (p.ker : Set Gcov).Finite
  /-- The kernel of `p` is central. -/
  ker_le_center : p.ker ≤ Subgroup.center Gcov

/-- **The trivial covering**: the identity of a topological group is a finite central
covering. Linear real reductive groups are this case. -/
theorem isFiniteCentralCover_id (G : Type v) [Group G] [TopologicalSpace G] :
    IsFiniteCentralCover (MonoidHom.id G) where
  surjective := Function.surjective_id
  isLocalHomeomorph := (Homeomorph.refl G).isLocalHomeomorph
  finite_ker := by
    have h : (MonoidHom.id G).ker = ⊥ := MonoidHom.ker_eq_bot_iff _ |>.mpr Function.injective_id
    rw [h]
    exact Set.finite_singleton 1
  ker_le_center := by
    have h : (MonoidHom.id G).ker = ⊥ := MonoidHom.ker_eq_bot_iff _ |>.mpr Function.injective_id
    rw [h]
    exact bot_le

end Langlands.RealReductive
