import Langlands.GroupScheme.Rational.NumberFieldTotallyComplexTypeE8TowerInputs
import Langlands.GroupScheme.Rational.SplitTorus

/-! # Anisotropic maximal tori of type `E_8` split by a quintic extension

This module states that, over a field of characteristic zero over which simply connected
groups of type `A_4` have trivial cocycles, a maximal torus of a simply connected group of
type `E_8` that is anisotropic and split by a Galois extension of degree `5` has trivial
image in the cocycles of the group. The statement is not proved here.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry

namespace Langlands.GroupScheme

/-- Over the field `F`, every simply connected absolutely almost-simple group whose simple
vertices are numbered by `CartanMatrix.A 4` has trivial cocycles on every finite Galois
field cover `Spec M → Spec F`. No condition is placed on the star action. -/
def TypeAFourCocycleVanishing (F : Type u) [Field F] : Prop :=
  ∀ (H : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom H.X.hom]
    [LocallyOfFiniteType H.X.hom] (d : TitsIndexData H) (e : d.Vertex ≃ Fin 4),
    IsSimplyConnected H → IsAbsolutelyAlmostSimple H →
    (∀ a b, d.cartan a b = CartanMatrix.A 4 (e a) (e b)) →
    ∀ (M : Type u) [Field M] [Algebra F M] [FiniteDimensional F M] [IsGalois F M]
      (ζ : Cocycle H (GaloisCocycle.cover F M)), ζ.IsTrivial

/-- Platonov–Rapinchuk, Proposition 6.25. Let `F` be a field of characteristic zero over
which simply connected groups of type `A_4` have trivial cocycles, `G` a simply connected
absolutely almost-simple group of type `E_8` over `F`, and `L / F` a Galois extension of
degree `5`. Let `i : T ⟶ G` be a maximal torus which is anisotropic over `F` and split
over `L`. Then every cocycle of `T` on a finite Galois field cover `Spec M → Spec F` has
trivial image in `G`. -/
def TypeE8QuinticAnisotropicTorusCocycleStatement : Prop :=
  ∀ (F : Type u) [Field F] [CharZero F], TypeAFourCocycleVanishing F →
    ∀ (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom]
      [LocallyOfFiniteType G.X.hom] (d : TitsIndexData G) (e : d.Vertex ≃ Fin 8),
      IsSimplyConnected G → IsAbsolutelyAlmostSimple G →
      (∀ a b, d.cartan a b = CartanMatrix.E 8 (e a) (e b)) →
      ∀ (L : Type u) [Field L] [Algebra F L] [FiniteDimensional F L] [IsGalois F L],
        Module.finrank F L = 5 →
        ∀ (T : CommGroupScheme (Spec (CommRingCat.of F))) (i : T.toGrp ⟶ G),
          IsMaximalTorus i → IsAnisotropic T.toGrp →
          IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F L)).obj T).toGrp →
          ∀ (M : Type u) [Field M] [Algebra F M] [FiniteDimensional F M] [IsGalois F M]
            (ζ : Cocycle T.toGrp (GaloisCocycle.cover F M)), (ζ.map i).IsTrivial

end Langlands.GroupScheme
