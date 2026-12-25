import Langlands.Stabilization.Singular.SL2ProductElliptic
import Langlands.GroupScheme.Torus.WeilRestrictionNormOneAnisotropyProof
import Langlands.GroupScheme.Torus.ConnectedReductive
import Langlands.GroupScheme.Rational.NontrivialCocharacterRank
import Langlands.GroupScheme.Dynamic.ParabolicLieCriterion

/-! # Ellipticity via the two cocharacter projections -/

universe u

namespace Langlands.Stabilization.Singular

open _root_.AlgebraicGeometry _root_.CategoryTheory GroupScheme Endoscopy.EllipticSL2
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open scoped MatrixGroups CategoryTheory.MonObj

set_option autoImplicit false

namespace SL2Product

/-- In degree two every central determinant-one matrix belongs to the image
of the norm kernel for any quadratic parameter. -/
theorem central_mem_embed {R : Type u} [CommRing R] (d : R) (g : SL(2, R))
    (hg : g ∈ Subgroup.center (SL(2, R))) : ∃ w : Torus d, embed d w = g := by
  obtain ⟨r, _, hr⟩ := Matrix.SpecialLinearGroup.mem_center_iff.mp hg
  let a : Extension d := ⟨r, 0⟩
  have ha : matrix d a = g.val := by
    change matrix d (algebraMap R (Extension d) r) = g.val
    rw [AlgHom.commutes]
    exact hr
  have hn : Algebra.norm R a = 1 := by rw [← det_matrix, ha, g.property]
  have hu : IsUnit a := QuadraticAlgebra.isUnit_iff_norm_isUnit.mpr (by
    rw [← norm_eq, hn]
    exact isUnit_one)
  exact ⟨⟨hu.unit, MonoidHom.mem_ker.mpr (Units.ext hn)⟩, Subtype.ext ha⟩

section Product

variable {B : Scheme.{u}} {T G H : GroupScheme B}

/-- If all maps to `T` from `H` vanish, and the center of `G` is contained in a
copy of `T`, then central maps from `H` to `T × G` vanish. -/
theorem central_eq_zero_of_range (i : T ⟶ G) (hi : Mono i.hom.hom)
    (hc : ∀ (X : Over B) (v : X ⟶ G.X), v ∈ Subgroup.center (X ⟶ G.X) →
      v ∈ (SubgroupFunctor.range i).carrier X)
    (ht : ∀ χ : H ⟶ T, χ = 0) (m : H ⟶ T ⊗ G) (hm : IsCentral m) : m = 0 := by
  have h : SubgroupFunctor.range (m ≫ snd T G) ≤ SubgroupFunctor.range i := by
    rw [SubgroupFunctor.le_def]
    intro X v hv
    obtain ⟨x, rfl⟩ := SubgroupFunctor.mem_range.mp hv
    apply hc
    rw [Subgroup.mem_center_iff]
    intro y
    let p := productPointsEquiv T G X
    have hxy := congrArg p (commute_of_mem_center (hm X x) (p.symm (1, y))).symm.eq
    rw [map_mul, map_mul, MulEquiv.apply_symm_apply] at hxy
    have hs := congrArg Prod.snd hxy
    change y * (productPointsEquiv T G X (x ≫ m.hom.hom)).2 =
      (productPointsEquiv T G X (x ≫ m.hom.hom)).2 * y at hs
    rw [productPointsEquiv_snd, Category.assoc] at hs
    exact hs
  have hr : (SubgroupFunctor.range i).IsRepresentedBy i := ⟨hi, rfl⟩
  have hl := hr.liftOfLE_comp (m ≫ snd T G) h
  rw [ht (hr.liftOfLE _ h), Limits.zero_comp] at hl
  apply CartesianMonoidalCategory.hom_ext
  · rw [ht (m ≫ fst T G), Limits.zero_comp]
  · rw [Limits.zero_comp, hl]

end Product

variable {F : Type u} [Field F]

local notation "A" => CommRingCat.of F
local notation "S" => SpecialLinear.groupScheme (Fin 2) A

theorem central_mem_range (d : F) (X : Over (Spec A)) (v : X ⟶ (S).X)
    (hv : v ∈ Subgroup.center (X ⟶ (S).X)) :
    v ∈ (SubgroupFunctor.range (schemeEmbed d)).carrier X := by
  let e : (X ⟶ (S).X) ≃* SL(2, testRing X) := SpecialLinear.pointsEquiv (Fin 2) A X
  have he : e v ∈ Subgroup.center (SL(2, testRing X)) := by
    rw [Subgroup.mem_center_iff]
    intro g
    obtain ⟨y, rfl⟩ := e.surjective g
    exact (map_mul e y v).symm.trans ((congrArg e (Subgroup.mem_center_iff.mp hv y)).trans
      (map_mul e v y))
  obtain ⟨a, ha⟩ := central_mem_embed (R := testRing X) (algebraMap F (testRing X) d) (e v) he
  refine SubgroupFunctor.mem_range.mpr ⟨(schemePointsEquiv d X).symm a, e.injective ?_⟩
  exact (pointsEquiv_schemeEmbed d X ((schemePointsEquiv d X).symm a)).trans
    ((congrArg (embed (algebraMap F (testRing X) d))
      ((schemePointsEquiv d X).apply_symm_apply a)).trans ha)

theorem cocharacter_eq_zero [CharZero F] (d : F) [Fact (¬ IsSquare d)]
    (χ : (Gm (Spec A)).toGrp ⟶ (schemeTorus d).toGrp) : χ = 0 := by
  have ht := WeilGm.normOne_isTorus_of_finite_separable F (Extension d)
  have ha : IsAffineHom (schemeTorus d).toGrp.X.hom :=
    ht.isConnectedReductive_of_fieldSplitting.isAffineHom
  have h : IsAnisotropic (schemeTorus d).toGrp :=
    WeilGm.normOneAnisotropy F (Extension d) inferInstance
  exact h.cocharacter_eq_zero χ

end SL2Product

theorem sl2ProductElliptic : SL2ProductEllipticStatement.{u} := by
  intro F _ _ d _ m hm
  exact SL2Product.central_eq_zero_of_range (schemeEmbed d) (mono_schemeEmbed d)
    (SL2Product.central_mem_range d) (SL2Product.cocharacter_eq_zero d) m hm

end Langlands.Stabilization.Singular
