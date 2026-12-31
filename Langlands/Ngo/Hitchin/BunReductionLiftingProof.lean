import Langlands.Ngo.Hitchin.BunReductionLifting
import Langlands.Ngo.Hitchin.Cameral
import Langlands.Ngo.Hitchin.ReductionLifting.BundleMaps
import Langlands.Ngo.Hitchin.ReductionLifting.CurveOpens

/-! # Infinitesimal lifting of reductions of structure group on a curve -/

universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace Langlands.Ngo.Hitchin
open ReductionLifting

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

/-- A reduction along a smooth surjective homomorphism of smooth affine groups
on a proper smooth curve lifts across an affine square-zero thickening. -/
theorem bunReductionLifting : BunReductionLiftingStatement.{u} := by
  intro k _ X _ _ J K _ _ _ _ i hi _ C I hI s j S S₀ q t Q P₀ a₀
  let D : Param.{u} := ⟨C, I, by
    intro x hx y hy
    have h : x * y ∈ I ^ 2 := by rw [sq]; exact Ideal.mul_mem_mul hx hy
    rwa [hI, Ideal.mem_bot] at h⟩
  have : CompactSpace X.left := QuasiCompact.compactSpace_of_compactSpace X.hom
  have : IsNoetherian X.left := isNoetherian_of_locallyOfFiniteType X.hom
  have : X.left.IsSeparated := separated_source X.hom
  have : IsAffineHom (family X S).hom :=
    MorphismProperty.pullback_snd (P := @IsAffineHom) s X.hom inferInstance
  have : CompactSpace (family X S).left := QuasiCompact.compactSpace_of_compactSpace (family X S).hom
  have : IsSeparated (family X S).hom := IsSeparated.of_isAffineHom _
  have : (family X S).left.IsSeparated := separated_source (family X S).hom
  exact lift_bundles (D := D) (t := t) (s := projection X S) (s₀ := projection X S₀)
    i (curve_intersection X.hom) (family_isPullback X q).flip Q P₀ a₀

end Langlands.Ngo.Hitchin
