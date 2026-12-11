import Langlands.AbelianScheme.PDivisibleGroup
import Langlands.AbelianScheme.Rational
import Langlands.CategoryTheory.RationalizationLift
import Langlands.Geometry.FormalGroup.PDivisibleRationalHom

/-! # The abelian p-divisible group functor -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Padic

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.PDivisibleGroup.RationalCategory

variable {R : CommRingCat.{u}} {p : ℕ} [Fact p.Prime]

/-- The rational category of towers is linear over the rational numbers. -/
instance ratLinear : Linear ℚ (RationalCategory R p) where
  homModule X Y := inferInstanceAs (Module ℚ (RationalHom X.val Y.val))
  smul_comp X Y Z r f g := by
    let : Module ℚ (X ⟶ Y) := inferInstanceAs (Module ℚ (RationalHom X.val Y.val))
    let : Module ℚ (X ⟶ Z) := inferInstanceAs (Module ℚ (RationalHom X.val Z.val))
    exact map_rat_smul (Preadditive.rightComp X g) r f
  comp_smul X Y Z f r g := by
    let : Module ℚ (Y ⟶ Z) := inferInstanceAs (Module ℚ (RationalHom Y.val Z.val))
    let : Module ℚ (X ⟶ Z) := inferInstanceAs (Module ℚ (RationalHom X.val Z.val))
    exact map_rat_smul (Preadditive.leftComp Z f) r g

end Langlands.PDivisibleGroup.RationalCategory

namespace Langlands.AbelianScheme

open GroupScheme

variable (R : CommRingCat.{u}) (p : ℕ) [Fact p.Prime]

local notation "pn" n:max => ((p ^ n : ℕ) : ℤ)

/-- A homomorphism of abelian schemes acts on the tower by its restriction to each kernel. -/
def pDivisibleGroupFunctor : AbelianScheme (Spec R) ⥤ PDivisibleGroup R p where
  obj A := A.pDivisibleGroup p
  map {A B} f := PDivisibleGroup.Hom.ofNaturalTransformation
    { app n := Additive.ofMul (torsionMap (groupHom f) (pn n))
      naturality m n i := by
        let d := pow_dvd_pow p (leOfHom i)
        change Additive.ofMul (torsionInclusionOfDvd (H := A.toGrp) d ≫
          torsionMap (groupHom f) (pn n)) =
            Additive.ofMul (torsionMap (groupHom f) (pn m) ≫
              torsionInclusionOfDvd (H := B.toGrp) d)
        apply congrArg Additive.ofMul
        apply torsion_hom_ext (pn n)
        simp only [Category.assoc, torsionMap_ι, torsionInclusionOfDvd_ι,
          torsionInclusionOfDvd_ι_assoc] }
  map_id A := by
    apply PDivisibleGroup.Hom.ext
    intro n
    change Additive.ofMul (torsionMap (𝟙 A.toGrp) (pn n)) =
      Additive.ofMul (𝟙 (torsion A.toGrp (pn n)))
    rw [torsionMap_id]
  map_comp f g := by
    apply PDivisibleGroup.Hom.ext
    intro n
    change Additive.ofMul (torsionMap (groupHom f ≫ groupHom g) (pn n)) =
      Additive.ofMul (torsionMap (groupHom f) (pn n) ≫ torsionMap (groupHom g) (pn n))
    rw [torsionMap_comp]

variable {R}

@[simp]
theorem pDivisibleGroupFunctor_map_app_toMul {A B : AbelianScheme (Spec R)}
    (f : A ⟶ B) (n : ℕ) :
    (((pDivisibleGroupFunctor R p).map f).app n).toMul = torsionMap (groupHom f) (pn n) :=
  rfl

instance : (pDivisibleGroupFunctor R p).Additive where
  map_add {_ _ f g} := by
    apply PDivisibleGroup.Hom.ext
    intro n
    change Additive.ofMul (torsionMap (groupHom f * groupHom g) (pn n)) =
      Additive.ofMul (torsionMap (groupHom f) (pn n) * torsionMap (groupHom g) (pn n))
    rw [torsionMap_mul]

variable (R)

/-- The tower functor sends rational abelian homomorphisms to rational tower homomorphisms. -/
def rationalPDivisibleGroupFunctor : RationalCategory (Spec R) ⥤
    PDivisibleGroup.RationalCategory R p :=
  Rationalization.lift (pDivisibleGroupFunctor R p ⋙ PDivisibleGroup.RationalCategory.inclusion)

variable {R}

@[simp]
theorem rationalPDivisibleGroupFunctor_map_homToHom0 {A B : AbelianScheme (Spec R)}
    (f : A ⟶ B) :
    (rationalPDivisibleGroupFunctor R p).map (homToHom0 f :
        Rationalization.of A ⟶ Rationalization.of B) =
      PDivisibleGroup.RationalHom.ofHom ((pDivisibleGroupFunctor R p).map f) :=
  Rationalization.liftHom_ofHom _ f

end Langlands.AbelianScheme
