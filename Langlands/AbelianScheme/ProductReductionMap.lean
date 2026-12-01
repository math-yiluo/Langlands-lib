import Langlands.AbelianScheme.ArtinianDeRhamCompatiblePullback
import Langlands.AbelianScheme.ProductAbelianScheme
import Langlands.AlgebraicGeometry.AffineCechDeRhamActualComposition

/-! # Products of reduced morphisms on the reduction of a product of abelian schemes -/

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.AbelianScheme

open Langlands.AlgebraicGeometry.AffineCechDeRham

variable {R : Type u} [CommRing R]

lemma snd_comp_eq (C D : AbelianScheme (Spec (CommRingCat.of R))) :
    pullback.snd C.X.hom D.X.hom ≫ D.X.hom = (C.X ⊗ D.X).hom :=
  pullback.condition.symm

/-- The reduction of the first projection of the product. -/
abbrev fstReduction (C D : AbelianScheme (Spec (CommRingCat.of R))) (I : Ideal R) :=
  reductionMap I (pullback.fst C.X.hom D.X.hom) (f := (C.X ⊗ D.X).hom) rfl

/-- The reduction of the second projection of the product. -/
abbrev sndReduction (C D : AbelianScheme (Spec (CommRingCat.of R))) (I : Ideal R) :=
  reductionMap I (pullback.snd C.X.hom D.X.hom) (f := (C.X ⊗ D.X).hom) (snd_comp_eq C D)

variable {I : Ideal R} {A B A' B' : AbelianScheme (Spec (CommRingCat.of R))}

/-- A homomorphism of the reductions lies over the quotient base. -/
lemma hom_quotient_over (c : quotientBaseChange I A' ⟶ quotientBaseChange I A) :
    hom c ≫ pullback.snd A.X.hom (quotientBaseMap I) =
      pullback.snd A'.X.hom (quotientBaseMap I) :=
  (groupHom c).hom.hom.w

/-- A homomorphism of the reductions, viewed between the reductions of the
underlying schemes. -/
def reducedHom (c : quotientBaseChange I A' ⟶ quotientBaseChange I A) :
    quotientReduction A'.X.hom I ⟶ quotientReduction A.X.hom I :=
  hom c

lemma reducedHom_snd (c : quotientBaseChange I A' ⟶ quotientBaseChange I A) :
    reducedHom c ≫ pullback.snd A.X.hom (quotientBaseMap I) =
      pullback.snd A'.X.hom (quotientBaseMap I) :=
  hom_quotient_over c

private lemma reduced_point_over (C D : AbelianScheme (Spec (CommRingCat.of R)))
    (c : quotientBaseChange I C ⟶ quotientBaseChange I A) :
    (fstReduction C D I ≫ reducedHom c ≫ quotientReductionMap A.X.hom I) ≫ A.X.hom =
      pullback.snd (C.X ⊗ D.X).hom (quotientBaseMap I) ≫ quotientBaseMap I := by
  rw [Category.assoc, Category.assoc, pullback.condition, ← Category.assoc (reducedHom c),
    reducedHom_snd, ← Category.assoc, reductionMap_snd]

private lemma reduced_point_over_snd (C D : AbelianScheme (Spec (CommRingCat.of R)))
    (c : quotientBaseChange I D ⟶ quotientBaseChange I B) :
    (sndReduction C D I ≫ reducedHom c ≫ quotientReductionMap B.X.hom I) ≫ B.X.hom =
      pullback.snd (C.X ⊗ D.X).hom (quotientBaseMap I) ≫ quotientBaseMap I := by
  rw [Category.assoc, Category.assoc, pullback.condition, ← Category.assoc (reducedHom c),
    reducedHom_snd, ← Category.assoc, reductionMap_snd]

/-- The point of the product `A ×_R B` given by two reduced morphisms out of the
reduction of `A' ×_R B'`. -/
def productReductionPoint (a : quotientBaseChange I A' ⟶ quotientBaseChange I A)
    (b : quotientBaseChange I B' ⟶ quotientBaseChange I B) :
    quotientReduction (A'.X ⊗ B'.X).hom I ⟶ (A.X ⊗ B.X).left :=
  pullback.lift (fstReduction A' B' I ≫ reducedHom a ≫ quotientReductionMap A.X.hom I)
    (sndReduction A' B' I ≫ reducedHom b ≫ quotientReductionMap B.X.hom I)
    ((reduced_point_over A' B' a).trans (reduced_point_over_snd A' B' b).symm)

/-- The product of two reduced morphisms, as a morphism of the reductions of the
products. -/
def productReductionMap (a : quotientBaseChange I A' ⟶ quotientBaseChange I A)
    (b : quotientBaseChange I B' ⟶ quotientBaseChange I B) :
    quotientReduction (A'.X ⊗ B'.X).hom I ⟶ quotientReduction (A.X ⊗ B.X).hom I :=
  pullback.lift (productReductionPoint a b) (pullback.snd _ _) (by
    change productReductionPoint a b ≫ pullback.fst A.X.hom B.X.hom ≫ A.X.hom = _
    rw [← Category.assoc, productReductionPoint, pullback.lift_fst]
    exact reduced_point_over A' B' a)

lemma productReductionMap_reduction (a : quotientBaseChange I A' ⟶ quotientBaseChange I A)
    (b : quotientBaseChange I B' ⟶ quotientBaseChange I B) :
    productReductionMap a b ≫ quotientReductionMap (A.X ⊗ B.X).hom I = productReductionPoint a b :=
  pullback.lift_fst _ _ _

lemma productReductionMap_snd (a : quotientBaseChange I A' ⟶ quotientBaseChange I A)
    (b : quotientBaseChange I B' ⟶ quotientBaseChange I B) :
    productReductionMap a b ≫ pullback.snd (A.X ⊗ B.X).hom (quotientBaseMap I) =
      pullback.snd (A'.X ⊗ B'.X).hom (quotientBaseMap I) :=
  pullback.lift_snd _ _ _

lemma productReductionMap_fstReduction (a : quotientBaseChange I A' ⟶ quotientBaseChange I A)
    (b : quotientBaseChange I B' ⟶ quotientBaseChange I B) :
    productReductionMap a b ≫ fstReduction A B I = fstReduction A' B' I ≫ hom a := by
  change _ = fstReduction A' B' I ≫ reducedHom a
  apply pullback.hom_ext
  · rw [Category.assoc, reductionMap_fst, ← Category.assoc, productReductionMap_reduction,
      productReductionPoint, pullback.lift_fst, Category.assoc]
  · rw [Category.assoc, reductionMap_snd, productReductionMap_snd, Category.assoc,
      reducedHom_snd, reductionMap_snd]

lemma productReductionMap_sndReduction (a : quotientBaseChange I A' ⟶ quotientBaseChange I A)
    (b : quotientBaseChange I B' ⟶ quotientBaseChange I B) :
    productReductionMap a b ≫ sndReduction A B I = sndReduction A' B' I ≫ hom b := by
  change _ = sndReduction A' B' I ≫ reducedHom b
  apply pullback.hom_ext
  · rw [Category.assoc, reductionMap_fst, ← Category.assoc, productReductionMap_reduction,
      productReductionPoint, pullback.lift_snd, Category.assoc]
  · rw [Category.assoc, reductionMap_snd, productReductionMap_snd, Category.assoc,
      reducedHom_snd, reductionMap_snd]

/-- The reduction map of the product is the point given by the two reduced
projections. -/
lemma quotientReductionMap_product (C D : AbelianScheme (Spec (CommRingCat.of R))) :
    quotientReductionMap (C.X ⊗ D.X).hom I =
      pullback.lift (fstReduction C D I ≫ quotientReductionMap C.X.hom I)
        (sndReduction C D I ≫ quotientReductionMap D.X.hom I)
        (by rw [reductionMap_fst, reductionMap_fst, Category.assoc, Category.assoc,
          pullback.condition]) := by
  apply pullback.hom_ext
  · rw [pullback.lift_fst, reductionMap_fst]
  · rw [pullback.lift_snd, reductionMap_fst]

/-- The point of `A ×_R B` given by a reduced morphism from the second factor of
`A' ×_R B'` to `A` and one from the first factor to `B`. -/
def swappedProductReductionPoint (a : quotientBaseChange I B' ⟶ quotientBaseChange I A)
    (b : quotientBaseChange I A' ⟶ quotientBaseChange I B) :
    quotientReduction (A'.X ⊗ B'.X).hom I ⟶ (A.X ⊗ B.X).left :=
  pullback.lift (sndReduction A' B' I ≫ reducedHom a ≫ quotientReductionMap A.X.hom I)
    (fstReduction A' B' I ≫ reducedHom b ≫ quotientReductionMap B.X.hom I)
    ((reduced_point_over_snd A' B' a).trans (reduced_point_over A' B' b).symm)

/-- The reduced morphism of products interchanging the two factors. -/
def swappedProductReductionMap (a : quotientBaseChange I B' ⟶ quotientBaseChange I A)
    (b : quotientBaseChange I A' ⟶ quotientBaseChange I B) :
    quotientReduction (A'.X ⊗ B'.X).hom I ⟶ quotientReduction (A.X ⊗ B.X).hom I :=
  pullback.lift (swappedProductReductionPoint a b) (pullback.snd _ _) (by
    change swappedProductReductionPoint a b ≫ pullback.fst A.X.hom B.X.hom ≫ A.X.hom = _
    rw [← Category.assoc, swappedProductReductionPoint, pullback.lift_fst]
    exact reduced_point_over_snd A' B' a)

lemma swappedProductReductionMap_reduction (a : quotientBaseChange I B' ⟶ quotientBaseChange I A)
    (b : quotientBaseChange I A' ⟶ quotientBaseChange I B) :
    swappedProductReductionMap a b ≫ quotientReductionMap (A.X ⊗ B.X).hom I =
      swappedProductReductionPoint a b :=
  pullback.lift_fst _ _ _

lemma swappedProductReductionMap_snd (a : quotientBaseChange I B' ⟶ quotientBaseChange I A)
    (b : quotientBaseChange I A' ⟶ quotientBaseChange I B) :
    swappedProductReductionMap a b ≫ pullback.snd (A.X ⊗ B.X).hom (quotientBaseMap I) =
      pullback.snd (A'.X ⊗ B'.X).hom (quotientBaseMap I) :=
  pullback.lift_snd _ _ _

lemma swappedProductReductionMap_fstReduction
    (a : quotientBaseChange I B' ⟶ quotientBaseChange I A)
    (b : quotientBaseChange I A' ⟶ quotientBaseChange I B) :
    swappedProductReductionMap a b ≫ fstReduction A B I = sndReduction A' B' I ≫ hom a := by
  change _ = sndReduction A' B' I ≫ reducedHom a
  apply pullback.hom_ext
  · rw [Category.assoc, reductionMap_fst, ← Category.assoc, swappedProductReductionMap_reduction,
      swappedProductReductionPoint, pullback.lift_fst, Category.assoc]
  · rw [Category.assoc, reductionMap_snd, swappedProductReductionMap_snd, Category.assoc,
      reducedHom_snd, reductionMap_snd]

lemma swappedProductReductionMap_sndReduction
    (a : quotientBaseChange I B' ⟶ quotientBaseChange I A)
    (b : quotientBaseChange I A' ⟶ quotientBaseChange I B) :
    swappedProductReductionMap a b ≫ sndReduction A B I = fstReduction A' B' I ≫ hom b := by
  change _ = fstReduction A' B' I ≫ reducedHom b
  apply pullback.hom_ext
  · rw [Category.assoc, reductionMap_fst, ← Category.assoc, swappedProductReductionMap_reduction,
      swappedProductReductionPoint, pullback.lift_snd, Category.assoc]
  · rw [Category.assoc, reductionMap_snd, swappedProductReductionMap_snd, Category.assoc,
      reducedHom_snd, reductionMap_snd]

end Langlands.AbelianScheme
