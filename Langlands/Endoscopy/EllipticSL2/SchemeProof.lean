import Langlands.Endoscopy.EllipticSL2.SchemeStatement
import Langlands.Endoscopy.EllipticSL2.RegularProof
import Langlands.GroupScheme.Torus.WeilRestrictionNormOneAnisotropyProof
import Langlands.GroupScheme.Torus.MaximalSelfCentralizing
import Langlands.GroupScheme.Dynamic.RepresentedStructure

/-! # The regular centralizer and maximality of the quadratic norm-one torus -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.EllipticSL2

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

variable {F : Type u} [Field F] (d : F)

local notation "G" => SpecialLinear.groupScheme (Fin 2) (CommRingCat.of F)

/-- A nonzero imaginary coefficient stays a unit on each test, so the matrix
commutant recovers the entire centralizer functor. -/
theorem range_schemeEmbed (z : Torus d) (hz : z.val.val.im ≠ 0) :
    SubgroupFunctor.range (schemeEmbed d) = pointCentralizer G (rationalSection d z) := by
  let := (schemeTorus d).comm
  apply range_eq_pointCentralizer
  intro X g hg
  rw [mem_pointCentralizer] at hg
  let φ := SpecialLinear.pointsEquiv (Fin 2) (CommRingCat.of F) X
  let f := algebraMap F (testRing X)
  have hb : IsUnit (mapTorus f d z).val.val.im := (isUnit_iff_ne_zero.mpr hz).map f
  have hc : Commute (φ g) (embed (f d) (mapTorus f d z)) := by
    have he := congrArg φ hg
    rw [map_mul, map_mul] at he
    rw [← pointsEquiv_rationalSection d X z]
    exact he
  obtain ⟨w, hw, -⟩ := ((regular.1 (testRing X) (f d) (mapTorus f d z) hb).2.2 (φ g)).mp hc
  apply SubgroupFunctor.mem_range.mpr
  refine ⟨(schemePointsEquiv d X).symm w, φ.injective ?_⟩
  dsimp only [φ]
  rw [pointsEquiv_schemeEmbed, MulEquiv.apply_symm_apply]
  exact hw

/-- The point with coordinates `((1+d)/(1-d), 2/(1-d))` is regular. -/
theorem exists_regular_torus_point [CharZero F] [hd : Fact (¬ IsSquare d)] :
    ∃ z : Torus d, z.val.val.im ≠ 0 := by
  have hn : 1 - d ≠ 0 := sub_ne_zero.mpr (fun h => hd.out (h ▸ IsSquare.one))
  let w : Extension d := ⟨(1 + d) / (1 - d), 2 / (1 - d)⟩
  have hw : w.norm = 1 := by
    simp only [w, QuadraticAlgebra.norm_def]
    field_simp
    ring
  have h : w * star w = 1 := by
    rw [← QuadraticAlgebra.algebraMap_norm_eq_mul_star, hw, map_one]
  let u : (Extension d)ˣ := ⟨w, star w, h, (mul_comm _ _).trans h⟩
  have hu : u ∈ Torus d := by
    apply MonoidHom.mem_ker.mpr
    apply Units.ext
    exact (norm_eq w).trans hw
  exact ⟨⟨u, hu⟩, div_ne_zero (by norm_num : (2 : F) ≠ 0) hn⟩

private theorem closed_of_regular (z : Torus d)
    (he : SubgroupFunctor.range (schemeEmbed d) = pointCentralizer G (rationalSection d z)) :
    IsClosedSubgroup (schemeEmbed d) := by
  have hrep : (pointCentralizer G (rationalSection d z)).IsRepresentedBy (schemeEmbed d) :=
    ⟨mono_schemeEmbed d, he⟩
  have : IsAffineHom (G).X.hom := SpecialLinear.isAffineHom_groupScheme (Fin 2) (CommRingCat.of F)
  have : IsSeparated (G).X.hom := IsSeparated.of_isAffineHom _
  obtain ⟨_, _, hj, hclosed⟩ := pointCentralizer_isClosedRepresentable G (rationalSection d z)
  exact hrep.isClosedSubgroup hj hclosed

private theorem selfCentralizing_of_regular (z : Torus d)
    (he : SubgroupFunctor.range (schemeEmbed d) = pointCentralizer G (rationalSection d z)) :
    torusCentralizer (T := schemeTorus d) (schemeEmbed d) = SubgroupFunctor.range (schemeEmbed d) := by
  refine le_antisymm ?_ (range_le_torusCentralizer _)
  rw [he]
  intro X g hg
  rw [mem_pointCentralizer]
  have h := hg X (𝟙 X) (toUnit X ≫ (rationalTorusEquiv d).symm z)
  rw [Category.id_comp, Category.assoc] at h
  exact h.eq

theorem scheme : SchemeStatement.{u} := by
  intro K _ _ a _
  obtain ⟨z, hz⟩ := exists_regular_torus_point a
  have he := range_schemeEmbed a z hz
  have hc := closed_of_regular a z he
  refine ⟨hc, WeilGm.normOneAnisotropy K (Extension a) inferInstance, ?_, range_schemeEmbed a⟩
  exact isMaximalTorus_of_torusCentralizer_eq
    (WeilGm.normOne_isTorus_of_finite_separable K (Extension a)) hc
    (selfCentralizing_of_regular a z he)

end Langlands.Endoscopy.EllipticSL2
