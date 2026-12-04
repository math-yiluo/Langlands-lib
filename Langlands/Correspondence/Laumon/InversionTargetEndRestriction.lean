import Langlands.Correspondence.Laumon.FourierEndFunctors
import Langlands.Correspondence.Laumon.PuncturedEndReflectionSquare
import Langlands.Correspondence.Laumon.ArithmeticTateTensorInverse
import Langlands.Correspondence.Laumon.CohomologySheafRestriction
import Langlands.Correspondence.Laumon.WeilTensorDegreeZero
import Langlands.Sheaf.AdicModelTensorLeft
import WeilConjectures.TateTwist.Pullback

/-!
# Restriction of the reflected, twisted zero extension to a punctured end

For a finite field `k`, a prime `ℓ ≠ char k`, an end `e` of the line `𝔸¹_k = fourierLine k`
and `n : ℤ`, `inversionTargetEndRestrictionIso k ℓ e n` is a natural isomorphism, in the lisse
sheaf `F` on `𝔾_m = gmOpen k`,

`a'^*(𝓗^{-n}(a^*(j_!F[n]) ⊗ ℚ̄_ℓ(-1))|η_e)(1) ≅ F|η_e`,

where `j_!` is the extension by zero (`zeroExtensionFunctor`), `a(x) = -x` is
`fourierNegation k`, `η_e` is the punctured trait at `e` and `a'` is its coordinate reflection
(`puncturedEndReflection k e`). By the inversion formula of G. Laumon, *Transformation de
Fourier, constantes d'équations fonctionnelles et conjecture de Weil*, Publ. Math. IHÉS 65
(1987), Théorème (1.2.2.1), p. 141, the double Fourier transform of `K` on the line is
`a_*K(-1) = a^*K(-1)`, since `a` is an involution. In (2.5.6), p. 169, Laumon applies the
inversion formula to the unshifted zero extension `j_!F` and restricts the result to a punctured
trait. The restriction calculation here uses the target `a^*(j_!F[n])(-1)` for any shift `n`,
with cohomology in degree `-n`, and moves the reflection and the twist to the other side.
Laumon's normalization is `n = 0`. The shift `n = 1` is the perverse normalization of the
Library's exchanged case (`InversionTargetInfinityRestrictionStatement`).

The isomorphism is pasted from natural isomorphisms of functors (`pastingIso`) and is checked
after the fully faithful inclusion of lisse sheaves into `ℓ`-adic sheaves. All monoidal algebra
takes place in module objects over the condensed coefficient ring; the tensor product of
`ℓ`-adic sheaves enters only through the change of model `endAdicModelIso`.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory Limits AlgebraicGeometry
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Obj CategoryTheory.Functor

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived
attribute [local instance 20000] AlgebraicGeometry.ProEtale.sheafBraidedCategory
attribute [local instance 20000] AlgebraicGeometry.ProEtale.CondensedRing.monoidal_upperStar
attribute [local instance 2000] Mod.monoidalCategory Mod.monoidalClosed

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.Henniart.Laumon

open LocalNumerical

section ModuleObjects

variable {k : Type u} [Field k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]

local notation "Λ" => Profinite.padicAlgClRingObj ℓ

/-- Pullback commutes with tensoring by a Tate twist: `g^*(M ⊗ ℚ̄_ℓ(d)) ≅ g^*M ⊗ ℚ̄_ℓ(d)`. -/
def tensorRightTateTwistUpperStarIso {X X' : Scheme.{u}} (g : X' ⟶ X) (f : X ⟶ Spec (.of k))
    (d : ℤ) :
    tensorRight (tateTwist X ℓ d) ⋙ CondensedRing.upperStar Λ g ≅
      CondensedRing.upperStar Λ g ⋙ tensorRight (tateTwist X' ℓ d) :=
  haveI : NeZero (ℓ : k) := neZero_natCast_of_ringChar_ne ℓ
  (Functor.Monoidal.commTensorRight (CondensedRing.upperStar Λ g) _).symm ≪≫
    Functor.isoWhiskerLeft _ ((tensoringRight _).mapIso (upperStarTateTwistIso ℓ g f d))

/-- Tensoring with `ℚ̄_ℓ(-1)` and then with `ℚ̄_ℓ(1)` is the identity. -/
def tensorRightTateTwistNegOneOneIso {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) :
    tensorRight (tateTwist X ℓ (-1)) ⋙ tensorRight (tateTwist X ℓ 1) ≅ 𝟭 _ :=
  (tensorRightTensor _ _).symm ≪≫
    (tensoringRight _).mapIso ((β_ _ _) ≪≫ tateTwistTensorNegIso ℓ f 0) ≪≫
    rightUnitorNatIso _

end ModuleObjects

section Assembly

variable {Cg Cp Cd Cm Cm' Ca Ca' : Type*} [Category Cg] [Category Cp] [Category Cd] [Category Cm]
  [Category Cm'] [Category Ca] [Category Ca']

/-- The pasting of natural isomorphisms behind `inversionTargetEndRestrictionIso`. The functor
`Z ⋙ S ⋙ B ⋙ C ⋙ R` (with `C` followed by the fully faithful `ι` equal to `I ⋙ E ⋙ ε`) is
identified with `G` from: the commutation `r₃` of the shift, pullback and twist with the
cohomology functor, the change of model `r₁`, the cancellation `r₂` of the reflections and the
twists, and the computation `r₄` of the remaining composite. -/
def pastingIso (Z : Cg ⥤ Cd) (S B : Cd ⥤ Cd) (C : Cd ⥤ Cp) (R : Cp ⥤ Cp) (G : Cg ⥤ Cp)
    (ι : Cp ⥤ Ca') (hι : ι.FullyFaithful) (I I₀ : Cd ⥤ Cm) (Q : Cm ⥤ Cm) (E : Cm ⥤ Ca)
    (ε : Ca ⥤ Ca') (ρ τ : Ca' ⥤ Ca') (ε' : Cm ⥤ Cm') (ρ' τ' : Cm' ⥤ Cm') (E' : Cm' ⥤ Ca')
    (O : Cg ⥤ Ca')
    (l₁ : C ⋙ ι ≅ I ⋙ E ⋙ ε) (l₂ : R ⋙ ι ≅ ι ⋙ ρ ⋙ τ) (l₃ : G ⋙ ι ≅ O)
    (r₃ : S ⋙ B ⋙ I ≅ I₀ ⋙ Q) (r₁ : E ⋙ ε ⋙ ρ ⋙ τ ≅ ε' ⋙ ρ' ⋙ τ' ⋙ E')
    (r₂ : Q ⋙ ε' ⋙ ρ' ⋙ τ' ≅ ε') (r₄ : Z ⋙ I₀ ⋙ ε' ⋙ E' ≅ O) :
    (Z ⋙ S) ⋙ B ⋙ C ⋙ R ≅ G :=
  (hι.whiskeringRight Cg).preimageIso <|
    (Functor.isoWhiskerLeft (((Z ⋙ S) ⋙ B) ⋙ C) l₂ ≪≫
      Functor.isoWhiskerLeft ((Z ⋙ S) ⋙ B) (Functor.isoWhiskerRight l₁ (ρ ⋙ τ)) ≪≫
      Functor.isoWhiskerLeft Z (Functor.isoWhiskerRight r₃ (E ⋙ ε ⋙ ρ ⋙ τ)) ≪≫
      Functor.isoWhiskerLeft (Z ⋙ I₀ ⋙ Q) r₁ ≪≫
      Functor.isoWhiskerLeft (Z ⋙ I₀) (Functor.isoWhiskerRight r₂ E') ≪≫ r₄ ≪≫ l₃.symm :
      ((Z ⋙ S) ⋙ B ⋙ C ⋙ R) ⋙ ι ≅ G ⋙ ι)

/-- The pasting behind `endReflectionTwistCancelIso`: `(A ⋙ T) ⋙ E ⋙ A' ⋙ U ≅ E` from the
commutations `h₁`, `h₂` of the twists `T`, `T'` with `E` and `A'`, the cancellation `h₃` of the
twists and the cancellation `h₄` of the reflections. -/
def twistCancelPasting {C D : Type*} [Category C] [Category D]
    (A T : C ⥤ C) (E : C ⥤ D) (A' T' U : D ⥤ D)
    (h₁ : T ⋙ E ≅ E ⋙ T') (h₂ : T' ⋙ A' ≅ A' ⋙ T') (h₃ : T' ⋙ U ≅ 𝟭 D)
    (h₄ : A ⋙ E ⋙ A' ≅ E) :
    (A ⋙ T) ⋙ E ⋙ A' ⋙ U ≅ E :=
  Functor.isoWhiskerLeft A (Functor.isoWhiskerRight h₁ (A' ⋙ U)) ≪≫
    Functor.isoWhiskerLeft (A ⋙ E) (Functor.isoWhiskerRight h₂ U) ≪≫
    Functor.isoWhiskerLeft (A ⋙ E ⋙ A') h₃ ≪≫ Functor.rightUnitor _ ≪≫ h₄

/-- The pasting behind `zeroExtensionEndRestrictionIso`: `(L₀ ⋙ J) ⋙ H ⋙ ε ⋙ E ≅ O` from a
factorization `p₁` of `ε`, the commutation `p₂` of `H` with the restriction, the isomorphic unit
`p₃` of the extension `J` followed by the restriction `J'`, and the computation `p₄` of the
rest. -/
def zeroExtensionPasting {A DL DU ML MU MP SP : Type*} [Category A] [Category DL]
    [Category DU] [Category ML] [Category MU] [Category MP] [Category SP]
    (L₀ : A ⥤ DU) (J : DU ⥤ DL) (J' : DL ⥤ DU) (HL : DL ⥤ ML) (HU : DU ⥤ MU)
    (ε : ML ⥤ MP) (j : ML ⥤ MU) (εG : MU ⥤ MP) (E : MP ⥤ SP) (O : A ⥤ SP)
    (p₁ : ε ≅ j ⋙ εG) (p₂ : HL ⋙ j ≅ J' ⋙ HU) (p₃ : 𝟭 DU ≅ J ⋙ J')
    (p₄ : L₀ ⋙ HU ⋙ εG ⋙ E ≅ O) :
    (L₀ ⋙ J) ⋙ HL ⋙ ε ⋙ E ≅ O :=
  Functor.isoWhiskerLeft ((L₀ ⋙ J) ⋙ HL) (Functor.isoWhiskerRight p₁ E) ≪≫
    Functor.isoWhiskerLeft (L₀ ⋙ J) (Functor.isoWhiskerRight p₂ (εG ⋙ E)) ≪≫
    Functor.isoWhiskerRight (Functor.isoWhiskerLeft L₀ p₃.symm) (HU ⋙ εG ⋙ E) ≪≫
    Functor.isoWhiskerRight (Functor.rightUnitor L₀) (HU ⋙ εG ⋙ E) ≪≫ p₄

/-- The pasting behind `lisseComplexEndRestrictionIso`: `L₀ ⋙ (ι ⋙ H) ⋙ εG ⋙ E ≅ O` from the
description `q₁` of `L₀ ⋙ ι` through `s`, the retraction `q₂` of `s` by `H` and the
computation `q₃` of the rest. -/
def lisseHomologyPasting {A S M D D' MP SP : Type*} [Category A] [Category S] [Category M]
    [Category D] [Category D'] [Category MP] [Category SP]
    (L₀ : A ⥤ D) (ι : D ⥤ D') (H : D' ⥤ M) (ιU : A ⥤ S) (F : S ⥤ M) (s : M ⥤ D')
    (εG : M ⥤ MP) (E : MP ⥤ SP) (O : A ⥤ SP)
    (q₁ : L₀ ⋙ ι ≅ ιU ⋙ F ⋙ s) (q₂ : s ⋙ H ≅ 𝟭 M) (q₃ : ιU ⋙ F ⋙ εG ⋙ E ≅ O) :
    L₀ ⋙ (ι ⋙ H) ⋙ εG ⋙ E ≅ O :=
  Functor.isoWhiskerRight q₁ (H ⋙ εG ⋙ E) ≪≫
    Functor.isoWhiskerLeft (ιU ⋙ F) (Functor.isoWhiskerRight q₂ (εG ⋙ E)) ≪≫
    Functor.isoWhiskerLeft (ιU ⋙ F) (Functor.leftUnitor (εG ⋙ E)) ≪≫ q₃

end Assembly

section Pieces

variable (k : Type u) [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
  (e : FourierEnd)

local notation "Λ" => Profinite.padicAlgClRingObj ℓ

/-- **Cancellation of the reflections** on module objects: for `ε = puncturedEndToLine k e`,
`a = fourierNegation k` and `a' = puncturedEndReflection k e`, `a'^*(ε^*(a^*M)) ≅ ε^*M`,
naturally in `M`, because `a' ≫ ε ≫ a = ε`. -/
def endReflectionPullbackCancelIso :
    CondensedRing.upperStar Λ (fourierNegation k).left ⋙
        CondensedRing.upperStar Λ (puncturedEndToLine k e) ⋙
          CondensedRing.upperStar Λ (puncturedEndReflection k e) ≅
      CondensedRing.upperStar Λ (puncturedEndToLine k e) :=
  (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight
      (CondensedRing.upperStarComp Λ (puncturedEndToLine k e) (fourierNegation k).left).symm
      (CondensedRing.upperStar Λ (puncturedEndReflection k e)) ≪≫
    (CondensedRing.upperStarComp Λ (puncturedEndReflection k e)
      (puncturedEndToLine k e ≫ (fourierNegation k).left)).symm ≪≫
    CondensedRing.upperStarCongr Λ
      (puncturedEndReflection_comp_puncturedEndToLine_comp_fourierNegation k e)

/-- **Cancellation of the reflections and the twists** on module objects: for
`ε = puncturedEndToLine k e`, `a = fourierNegation k` and `a' = puncturedEndReflection k e`,
`a'^*(ε^*(a^*M ⊗ ℚ̄_ℓ(-1))) ⊗ ℚ̄_ℓ(1) ≅ ε^*M`, naturally in `M`. -/
def endReflectionTwistCancelIso :
    (CondensedRing.upperStar Λ (fourierNegation k).left ⋙
        tensorRight (tateTwist (fourierLine k).left ℓ (-1))) ⋙
      CondensedRing.upperStar Λ (puncturedEndToLine k e) ⋙
        CondensedRing.upperStar Λ (puncturedEndReflection k e) ⋙
          tensorRight (tateTwist (puncturedEnd k e) ℓ 1) ≅
      CondensedRing.upperStar Λ (puncturedEndToLine k e) :=
  twistCancelPasting (CondensedRing.upperStar Λ (fourierNegation k).left)
    (tensorRight (tateTwist (fourierLine k).left ℓ (-1)))
    (CondensedRing.upperStar Λ (puncturedEndToLine k e))
    (CondensedRing.upperStar Λ (puncturedEndReflection k e))
    (tensorRight (tateTwist (puncturedEnd k e) ℓ (-1)))
    (tensorRight (tateTwist (puncturedEnd k e) ℓ 1))
    (tensorRightTateTwistUpperStarIso ℓ (puncturedEndToLine k e) (fourierLine k).hom (-1))
    (tensorRightTateTwistUpperStarIso ℓ (puncturedEndReflection k e) (puncturedEndToBase k e) (-1))
    (tensorRightTateTwistNegOneOneIso ℓ (puncturedEndToBase k e))
    (endReflectionPullbackCancelIso k ℓ e)

/-- **Change of model** at a punctured end: pulling back along `ε` and `a'` and tensoring with
the Tate line, on `ℓ`-adic sheaves, is the same operation on module objects. -/
def endAdicModelIso :
    (adicSheafEquivCondensedMod ℓ (fourierLine k).left).inverse ⋙
        (puncturedEndToLine k e)^*ᵃ[ℓ] ⋙ (puncturedEndReflection k e)^*ᵃ[ℓ] ⋙
          CategoryTheory.Mod.tensorLeft (localFourierEndTateLine (k := k) ℓ e).obj ≅
      CondensedRing.upperStar Λ (puncturedEndToLine k e) ⋙
        CondensedRing.upperStar Λ (puncturedEndReflection k e) ⋙
          tensorRight (tateTwist (puncturedEnd k e) ℓ 1) ⋙
            (adicSheafEquivCondensedMod ℓ (puncturedEnd k e)).inverse :=
  (Functor.isoWhiskerRight (upperStarCondensedModInverseIso ℓ (puncturedEndToLine k e))
      ((puncturedEndReflection k e)^*ᵃ[ℓ] ⋙
        CategoryTheory.Mod.tensorLeft (localFourierEndTateLine (k := k) ℓ e).obj)).symm ≪≫
    Functor.isoWhiskerLeft (CondensedRing.upperStar Λ (puncturedEndToLine k e))
      ((Functor.isoWhiskerRight (upperStarCondensedModInverseIso ℓ (puncturedEndReflection k e))
          (CategoryTheory.Mod.tensorLeft (localFourierEndTateLine (k := k) ℓ e).obj)).symm ≪≫
        Functor.isoWhiskerLeft (CondensedRing.upperStar Λ (puncturedEndReflection k e))
          (adicSheafEquivCondensedModInverseTensorLeftIso ℓ (puncturedEnd k e)
            (tateTwist (puncturedEnd k e) ℓ 1)))

/-- Tensoring with the twist `ℚ̄_ℓ(-1)` placed in degree `0` commutes with the cohomology
sheaves, the twist being flat. -/
def tensorRightTateTwistHomologyIso (m : ℤ) :
    tensorRight (boundedConstructibleTateTwist ℓ (fourierLine k) (-1) 0) ⋙
        ((boundedConstructible _).ι ⋙ DerivedCategory.homologyFunctor _ m) ≅
      ((boundedConstructible _).ι ⋙ DerivedCategory.homologyFunctor _ m) ⋙
        tensorRight (tateTwist (fourierLine k).left ℓ (-1)) :=
  haveI : NeZero (ℓ : k) := neZero_natCast_of_ringChar_ne ℓ
  letI : PreservesFiniteLimits (tensorRight (tateTwist (fourierLine k).left ℓ (-1))) :=
    (isLocallyFree_tateTwist ℓ (fourierLine k).hom (-1)).flat.tensorRight.preservesFiniteLimits
  (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight
      ((Functor.Monoidal.commTensorRight (boundedConstructible _).ι
        (boundedConstructibleTateTwist ℓ (fourierLine k) (-1) 0)).symm)
      (DerivedCategory.homologyFunctor _ m) ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft (boundedConstructible _).ι
      (Functor.isoWhiskerRight
          ((tensoringRight _).mapIso ((shiftFunctorZero _ ℤ).app _) ≪≫
            derivedTensorRightSingleIso Λ (tateTwist (fourierLine k).left ℓ (-1))
              (isLocallyFree_tateTwist ℓ (fourierLine k).hom (-1)).flat)
          (DerivedCategory.homologyFunctor _ m) ≪≫
        ((tensorRight (tateTwist (fourierLine k).left ℓ (-1))).mapDerivedCategoryHomologyFunctorIso
          m).symm) ≪≫
    (Functor.associator _ _ _).symm

/-- **Shift, reflection and twist on cohomology sheaves**: `𝓗^{-n}(a^*(K[n]) ⊗ ℚ̄_ℓ(-1)) ≅
a^*𝓗⁰(K) ⊗ ℚ̄_ℓ(-1)`, naturally in `K`. -/
def shiftReflectionTwistHomologyIso (n : ℤ) :
    shiftFunctor _ n ⋙
        (boundedConstructibleUpperStar Λ ℓ (fourierNegation k) ⋙
          tensorRight (boundedConstructibleTateTwist ℓ (fourierLine k) (-1) 0)) ⋙
        ((boundedConstructible _).ι ⋙ DerivedCategory.homologyFunctor _ (-n)) ≅
      ((boundedConstructible _).ι ⋙ DerivedCategory.homologyFunctor _ 0) ⋙
        (CondensedRing.upperStar Λ (fourierNegation k).left ⋙
          tensorRight (tateTwist (fourierLine k).left ℓ (-1))) :=
  Functor.isoWhiskerLeft (shiftFunctor _ n)
      (Functor.isoWhiskerLeft (boundedConstructibleUpperStar Λ ℓ (fourierNegation k))
          (tensorRightTateTwistHomologyIso k ℓ (-n)) ≪≫
        Functor.isoWhiskerRight
          (homologyUpperStarComparison ℓ (fourierNegation k) (-n)).symm
          (tensorRight (tateTwist (fourierLine k).left ℓ (-1)))) ≪≫
    Functor.isoWhiskerRight
      ((Functor.associator _ _ _).symm ≪≫
        Functor.isoWhiskerRight ((boundedConstructible _).ι.commShiftIso n)
          (DerivedCategory.homologyFunctor _ (-n)) ≪≫
        Functor.associator _ _ _ ≪≫
        Functor.isoWhiskerLeft (boundedConstructible _).ι
          ((DerivedCategory.homologyFunctor _ 0).shiftIso n (-n) 0 (by omega)))
      (CondensedRing.upperStar Λ (fourierNegation k).left ⋙
        tensorRight (tateTwist (fourierLine k).left ℓ (-1)))

/-- The map `ε` of the punctured end to the line factors through `𝔾_m`:
`ε^* ≅ j^* ⋙ ε_G^*` on module objects, for `ε_G = puncturedEndToGm k e` and the open immersion
`j` of `𝔾_m` into the line. -/
def puncturedEndToLineUpperStarFactorIso :
    CondensedRing.upperStar Λ (puncturedEndToLine k e) ≅
      CondensedRing.upperStar Λ (openOverHom (fourierLine k) (gmOpen k)).left ⋙
        CondensedRing.upperStar Λ (puncturedEndToGm k e) :=
  CondensedRing.upperStarCongr Λ
      (IsOpenImmersion.lift_fac (gmOpen k).ι (puncturedEndToLine k e) _).symm ≪≫
    CondensedRing.upperStarComp Λ (puncturedEndToGm k e)
      (openOverHom (fourierLine k) (gmOpen k)).left

/-- The unit of `j_! ⊣ j^*` for the open immersion `j` of `𝔾_m` into the line, on bounded
constructible complexes, is an isomorphism (`j_!` is fully faithful). -/
def gmZeroExtensionUnitIso :
    𝟭 _ ≅ boundedConstructibleOpenImmersionLowerShriek Λ ℓ
        (openOverHom (fourierLine k) (gmOpen k)) ⋙
      boundedConstructibleUpperStar Λ ℓ (openOverHom (fourierLine k) (gmOpen k)) :=
  asIso (boundedConstructibleOpenImmersionLowerShriekUpperStarAdjunction Λ ℓ
    (openOverHom (fourierLine k) (gmOpen k))).unit

/-- A lisse sheaf on `𝔾_m`, as a complex, is its condensed model placed in degree `0`. -/
def lisseComplexFunctorCompιIso :
    lisseComplexFunctor ℓ (openOver (fourierLine k) (gmOpen k)).left ⋙
        (boundedConstructible _).ι ≅
      (adicLisseSheaf ℓ (gmOpen k)).ι ⋙ (adicSheafEquivCondensedMod ℓ (gmOpen k)).functor ⋙
        DerivedCategory.singleFunctor _ 0 :=
  ObjectProperty.liftCompιIso _ _ _

/-- Pulling back the condensed model of an `ℓ`-adic sheaf on `𝔾_m` to the punctured end and
returning to `ℓ`-adic sheaves is the `ℓ`-adic pullback. -/
def gmEndCondensedModelIso :
    (adicSheafEquivCondensedMod ℓ (gmOpen k)).functor ⋙
        CondensedRing.upperStar Λ (puncturedEndToGm k e) ⋙
          (adicSheafEquivCondensedMod ℓ (puncturedEnd k e)).inverse ≅
      (puncturedEndToGm k e)^*ᵃ[ℓ] :=
  Functor.isoWhiskerLeft (adicSheafEquivCondensedMod ℓ (gmOpen k)).functor
      (upperStarCondensedModInverseIso ℓ (puncturedEndToGm k e)) ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (adicSheafEquivCondensedMod ℓ (gmOpen k)).unitIso.symm
      ((puncturedEndToGm k e)^*ᵃ[ℓ]) ≪≫
    Functor.leftUnitor _

/-- The degree-`0` cohomology sheaf of a lisse sheaf on `𝔾_m`, viewed as a complex, pulled back
to the punctured end: it is the restriction `ε_G^*F` of the lisse sheaf. -/
def lisseComplexEndRestrictionIso :
    lisseComplexFunctor ℓ (openOver (fourierLine k) (gmOpen k)).left ⋙
        ((boundedConstructible _).ι ⋙ DerivedCategory.homologyFunctor _ 0) ⋙
          CondensedRing.upperStar Λ (puncturedEndToGm k e) ⋙
            (adicSheafEquivCondensedMod ℓ (puncturedEnd k e)).inverse ≅
      (adicLisseSheaf ℓ (gmOpen k)).ι ⋙ (puncturedEndToGm k e)^*ᵃ[ℓ] :=
  lisseHomologyPasting _ _ _ _ _ _ _ _ _ (lisseComplexFunctorCompιIso k ℓ)
    (DerivedCategory.singleFunctorCompHomologyFunctorIso _ 0)
    (Functor.isoWhiskerLeft (adicLisseSheaf ℓ (gmOpen k)).ι (gmEndCondensedModelIso k ℓ e))

/-- **The punctured end restriction of a zero extension**: `ε^*𝓗⁰(j_!F) ≅ ε_G^*F` for
`ε = puncturedEndToLine k e`, which factors as `ε_G = puncturedEndToGm k e` followed by the
open immersion `j` of `𝔾_m`, naturally in the lisse sheaf `F` on `𝔾_m`. -/
def zeroExtensionEndRestrictionIso :
    zeroExtensionFunctor k ℓ (fourierLine k) (gmOpen k) ⋙
        ((boundedConstructible _).ι ⋙ DerivedCategory.homologyFunctor _ 0) ⋙
          CondensedRing.upperStar Λ (puncturedEndToLine k e) ⋙
            (adicSheafEquivCondensedMod ℓ (puncturedEnd k e)).inverse ≅
      (adicLisseSheaf ℓ (gmOpen k)).ι ⋙ (puncturedEndToGm k e)^*ᵃ[ℓ] :=
  zeroExtensionPasting _ _ _ _ _ _ _ _ _ _ (puncturedEndToLineUpperStarFactorIso k ℓ e)
    (homologyUpperStarComparison ℓ (openOverHom (fourierLine k) (gmOpen k)) 0)
    (gmZeroExtensionUnitIso k ℓ) (lisseComplexEndRestrictionIso k ℓ e)

/-- The cohomology sheaf at a punctured end, as an `ℓ`-adic sheaf. -/
def lineEndCohomologyFunctorCompιIso (m : ℤ) :
    lineEndCohomologyFunctor k ℓ e m ⋙ (adicLisseSheaf ℓ (puncturedEnd k e)).ι ≅
      ((boundedConstructible _).ι ⋙ DerivedCategory.homologyFunctor _ m) ⋙
        (adicSheafEquivCondensedMod ℓ (fourierLine k).left).inverse ⋙
          (puncturedEndToLine k e)^*ᵃ[ℓ] :=
  ObjectProperty.liftCompιIso _ _ _ ≪≫ (Functor.associator _ _ _).symm

/-- The reflected Tate twist at a punctured end, as an operation on `ℓ`-adic sheaves. -/
def localFourierReflectionTateFunctorCompιIso :
    localFourierReflectionTateFunctor (k := k) ℓ e ⋙ (adicLisseSheaf ℓ (puncturedEnd k e)).ι ≅
      (adicLisseSheaf ℓ (puncturedEnd k e)).ι ⋙ (puncturedEndReflection k e)^*ᵃ[ℓ] ⋙
        CategoryTheory.Mod.tensorLeft (localFourierEndTateLine (k := k) ℓ e).obj :=
  Iso.refl _

/-- The restriction to a punctured end, as an operation on `ℓ`-adic sheaves. -/
def gmEndRestrictionCompιIso :
    gmEndRestriction k ℓ e ⋙ (adicLisseSheaf ℓ (puncturedEnd k e)).ι ≅
      (adicLisseSheaf ℓ (gmOpen k)).ι ⋙ (puncturedEndToGm k e)^*ᵃ[ℓ] :=
  Iso.refl _

end Pieces

section General

variable (k : Type u) [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]

/-- **The inversion target restricts to each end as the reflected, twisted restriction**
(Laumon 1987, (1.2.2.1), (2.5.6)). For every end `e` of the line and every shift `n`,
`a'^*(𝓗^{-n}(a^*(j_!F[n]) ⊗ ℚ̄_ℓ(-1))|η_e)(1) ≅ F|η_e`, naturally in the lisse sheaf `F` on
`𝔾_m`. -/
def inversionTargetEndRestrictionIso (e : FourierEnd) (n : ℤ) :
    (zeroExtensionFunctor k ℓ (fourierLine k) (gmOpen k) ⋙ shiftFunctor _ n) ⋙
        (boundedConstructibleUpperStar (Profinite.padicAlgClRingObj ℓ) ℓ (fourierNegation k) ⋙
          tensorRight (boundedConstructibleTateTwist ℓ (fourierLine k) (-1) 0)) ⋙
        lineEndCohomologyFunctor k ℓ e (-n) ⋙ localFourierReflectionTateFunctor ℓ e ≅
      gmEndRestriction k ℓ e :=
  pastingIso _ _ _ _ _ _ _ (ObjectProperty.fullyFaithfulι _) _ _ _ _ _ _ _ _ _ _ _ _
    (lineEndCohomologyFunctorCompιIso k ℓ e (-n))
    (localFourierReflectionTateFunctorCompιIso k ℓ e) (gmEndRestrictionCompιIso k ℓ e)
    (shiftReflectionTwistHomologyIso k ℓ n) (endAdicModelIso k ℓ e)
    (endReflectionTwistCancelIso k ℓ e) (zeroExtensionEndRestrictionIso k ℓ e)

end General

end Langlands.Henniart.Laumon
