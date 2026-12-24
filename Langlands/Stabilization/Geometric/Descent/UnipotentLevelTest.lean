import Langlands.Stabilization.Geometric.Descent.UnipotentIndices
import Langlands.Stabilization.Geometric.Descent.IntegralLevels
import Langlands.Stabilization.Geometric.UnipotentOutside
import Langlands.GroupScheme.IntegralModel.LocalIntegralSeparation

/-! # Unipotent representatives and the outside levels of a descendant -/

noncomputable section

open CategoryTheory _root_.AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj ValuativeRel Classical

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u

namespace Langlands.Stabilization.Geometric.Descent

open GroupScheme GroupScheme.GaloisPointComparison Global Global.AdelicGroupPoints
open Langlands.AlgebraicGeometry.PointTopology

variable {F : Type u} [Field F] [NumberField F] {M : GroupScheme (Spec (CommRingCat.of F))}
    {G H Q : GlobalKGroup F} {S : Finset (Place F)} {i : G.Index} {l : H.Index}

/-- Every adelic point lies in the indicated subgroups almost everywhere. -/
def AdelicLevels (K : Levels M) : Prop :=
  ∀ a : AdelicGroupPoints F M, ∀ᶠ v in cofinite, atPlace F M v a ∈ K v

theorem integralLevels_adelic (G : GlobalKGroup F) (i : G.Index) :
    AdelicLevels (G.integralLevels i) := G.eventually_mem_integralLevels i

theorem GlobalDescendant.adelicLevels {q : GlobalCentralExtension G Q}
    {s : (G.component i).points} (E : GlobalDescendant q s H l)
    {K : Levels (G.component i).G} (h : AdelicLevels K) (g : AdelicGroupPoints F (G.component i).G) :
    AdelicLevels (E.levels K g) := by
  intro a
  filter_upwards [h (g * AdelicGroupPoints.map F _ _ E.inclusion a * g⁻¹)] with v hv
  rw [E.mem_levels]
  rwa [map_mul, map_mul, map_inv, atPlace_map] at hv

section Finite

attribute [local instance] completionValuativeRel completionLocalField

theorem IsHyperspecial.isOpen [IsAffine M.X.left] {v : FinitePlace F}
    {K : Subgroup (FinitePlaceGroupPoints F M v)} (h : IsHyperspecial v K) :
    IsOpen (K : Set (FinitePlaceGroupPoints F M v)) := by
  obtain ⟨A, _, rfl⟩ := h
  let := rationalPointTopology (FiniteCompletion F v) (baseChanged F (FiniteCompletion F v) M).X
  rw [A.coefficientIntegralPoints_eq_map, Subgroup.coe_map]
  exact (baseChangeCoeffContinuousMulEquiv F (FiniteCompletion F v) M).toHomeomorph.isOpenMap _
    A.isOpen_integralPoints_localField

end Finite

theorem UnipotentIndices.meets {Z : GlobalCentralTorus H} {ζ : Z.Character}
    {T : GeometricTests ζ S} (D : DistributionBasis ζ S T)
    (hb : UnipotentBoundedStatement.{u}) (ho : UnipotentOutsideStatement.{u})
    (hS : ∀ w : NumberField.InfinitePlace F, Sum.inl w ∈ S)
    (U : ∀ V : Finset (Place F), Nonempty (H.UnipotentRepresentatives V))
    {K : Levels (H.component l).G} (hK : HyperspecialOutside S K) (ha : AdelicLevels K)
    (b : ↥(UnipotentIndices H S l)) : ∃ a, ConjugatesOutside S K (rep b) a := by
  have hint : ∀ᶠ v in cofinite, localSection (rep b) v ∈ K v := ha _
  let V := (eventually_cofinite.mp hint).toFinset
  refine (ho.2 (F := F)).2 D (orbit b ζ hb hS) K
    (D.ΓunipAt_subset _ (orbital_mem b hb hS D)) hK V (U V) ?_ ?_ ?_
  · intro v _ hv
    exact by_contra fun h => hv ((eventually_cofinite.mp hint).mem_toFinset.mpr h)
  · intro v _
    change ((H.localGroup v.val).component (H.indices V l v)).Unipotent
      (H.rationalAt V l (1⁻¹ * rep b) v)
    rw [inv_one, one_mul]
    exact (unipotent b).localize ((H.localization v.val).component l)
  · rintro ⟨w|v, _⟩ hv
    · exact (hv (hS w)).elim
    · let := (H.component l).reductive.isAffineHom
      have : IsAffine (H.component l).G.X.left := isAffine_of_isAffineHom (H.component l).G.X.hom
      exact (hK v hv).isOpen

end Langlands.Stabilization.Geometric.Descent
