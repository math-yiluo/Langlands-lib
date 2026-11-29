import Langlands.MathlibBase
import Langlands.Correspondence.Laumon.FourierRealization
import WeilConjectures.TateTwist.Pullback
import WeilConjectures.SixFunctors.ProEtale.GenericPoint

/-!
# The Tate twist is trivial over a separably closed field

Let `ℓ` be a prime and `K` a separably closed field in which `ℓ` is invertible. Then `K` contains
a compatible system of primitive `ℓⁿ`-th roots of unity
(`IsSepClosed.exists_isPrimitiveRoot_pow_eq`), which trivializes the Tate module `ℤ_ℓ(1)` on every
scheme over `K`. Hence, for a weakly étale morphism `g : U ⟶ X` whose source `U` is a scheme over
`K`, the pullback of the Tate twist `ℚ̄_ℓ,X(d)` along `g` is the unit module, for every `d ∈ ℤ`:

* `AlgebraicGeometry.ProEtale.upperStarTateTwistIsoUnitOfSepClosed`: `g^* ℚ̄_ℓ,X(d) ≅ 𝟙` as
  module objects over the condensed ring `ℚ̄_ℓ` on `U`;
* `AlgebraicGeometry.ProEtale.leftDerivedUpperStarTateTwistDerivedIsoUnitOfSepClosed`:
  `Lg^* ℚ̄_ℓ,X(d) ≅ 𝟙` in the derived category;
* `AlgebraicGeometry.ProEtale.leftDerivedUpperStarShiftTateTwistDerivedIsoOfSepClosed`:
  `Lg^* (ℚ̄_ℓ,X(d)⟦n⟧) ≅ 𝟙⟦n⟧`.

For a finite field `k` of characteristic different from `ℓ` this applies to
`g = Spec k̄ ⟶ Spec k`, which is weakly étale
(`AlgebraicGeometry.weaklyEtale_specMap_algebraMap_algebraicClosure`):

* `Langlands.Henniart.Laumon.geometricTateTwistIso`: the pullback to `Spec k̄` of the bounded
  constructible complex `ℚ̄_ℓ(d)⟦n⟧` on `Spec k` is `𝟙⟦n⟧`;
* `Langlands.Henniart.Laumon.geometricTateTwistZeroIso`: the pullback of `ℚ̄_ℓ(d)⟦0⟧` is `𝟙`.

Statements about the pullback to `Spec k̄` of a complex on `Spec k`, such as the rank and the
concentration in one degree of the Gauss sum complex in Laumon, *Transformation de Fourier,
constantes d'équations fonctionnelles et conjecture de Weil*, Publ. Math. IHÉS 65 (1987),
Proposition (1.4.3.2)(i), are for this reason insensitive to Tate twists.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Obj CategoryTheory.Functor

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived

namespace AlgebraicGeometry

/-- For a perfect field `k`, the morphism `Spec k̄ ⟶ Spec k` is weakly étale: `k̄` is a separable
algebraic extension of `k`, hence an ind-étale `k`-algebra. -/
theorem weaklyEtale_specMap_algebraMap_algebraicClosure (k : Type u) [Field k] [PerfectField k] :
    WeaklyEtale (Spec.map (CommRingCat.ofHom (algebraMap k (AlgebraicClosure k)))) := by
  have : Algebra.IndEtale k (AlgebraicClosure k) :=
    Algebra.IndEtale.of_isSeparable k (AlgebraicClosure k)
  infer_instance

namespace ProEtale

open Scheme

variable (ℓ : ℕ) [Fact ℓ.Prime] {X U : Scheme.{u}} (g : U ⟶ X) [WeaklyEtale g]
  {K : Type u} [Field K] [IsSepClosed K] [NeZero (ℓ : K)] (f : U ⟶ Spec (.of K))

/-- Let `g : U ⟶ X` be weakly étale and let `U` be a scheme over a separably closed field `K` in
which `ℓ` is invertible. The pullback of `ℚ̄_ℓ,X(1)` along `g` is trivial as a module over
`g^* ℚ̄_ℓ,X`: a compatible system of primitive `ℓⁿ`-th roots of unity of `K` trivializes the Tate
module. -/
def upperStarMapModTateTwistOneIsoUnitOfSepClosed :
    ((g)^*[Ab.{u + 1}].mapMod (condensedRingObj (Profinite.padicAlgClRingObj ℓ) X)).obj
      (tateTwistOne X ℓ) ≅ 𝟙_ _ :=
  upperStarMapModExtendScalarsIsoUnit g (Profinite.padicIntRingObjToPadicAlgCl ℓ) _
    (upperStarMapModTateModuleIsoUnit g f ℓ
      (IsSepClosed.exists_isPrimitiveRoot_pow_eq K ℓ).choose_spec.1
      (IsSepClosed.exists_isPrimitiveRoot_pow_eq K ℓ).choose_spec.2)

/-- **The Tate twist is trivial over a separably closed field.** Let `g : U ⟶ X` be weakly étale
and let `U` be a scheme over a separably closed field `K` in which `ℓ` is invertible. Then
`g^* ℚ̄_ℓ,X(d) ≅ 𝟙` as module objects over the condensed ring `ℚ̄_ℓ` on `U`, for every `d ∈ ℤ`. -/
def upperStarTateTwistIsoUnitOfSepClosed (d : ℤ) :
    (CondensedRing.upperStar (Profinite.padicAlgClRingObj ℓ) g).obj (tateTwist X ℓ d) ≅ 𝟙_ _ :=
  letI := Mod.extendScalarsMonoidal (condensedPullbackHom (Profinite.padicAlgClRingObj ℓ) g)
  (Mod.extendScalars (condensedPullbackHom (Profinite.padicAlgClRingObj ℓ) g)).mapIso
      (upperStarMapModTateTwistIsoUnit g ℓ
        (upperStarMapModTateTwistOneIsoUnitOfSepClosed ℓ g f) d) ≪≫
    Functor.mapUnitIsoUnit _

/-- The derived pullback of the Tate twist `ℚ̄_ℓ,X(d)`, placed in degree `0`, along a weakly étale
morphism `g : U ⟶ X` whose source is a scheme over a separably closed field in which `ℓ` is
invertible, is the unit of the derived category: the pullback of module objects is exact, so its
left derived functor is computed degreewise. -/
def leftDerivedUpperStarTateTwistDerivedIsoUnitOfSepClosed (d : ℤ) :
    (CondensedRing.upperStar (Profinite.padicAlgClRingObj ℓ) g).leftDerivedFunctor.obj
      (tateTwistDerived X ℓ d) ≅ 𝟙_ _ :=
  (CondensedRing.leftDerivedUpperStarIsoMapDerivedCategory _ g).app _ ≪≫
    ((CondensedRing.upperStar (Profinite.padicAlgClRingObj ℓ) g).mapDerivedCategorySingleFunctor
      0).app _ ≪≫
    (DerivedCategory.singleFunctor _ 0).mapIso (upperStarTateTwistIsoUnitOfSepClosed ℓ g f d) ≪≫
    DerivedCategory.singleFunctorObjUnitIso _

/-- The derived pullback of the shifted Tate twist `ℚ̄_ℓ,X(d)⟦n⟧` along a weakly étale morphism
`g : U ⟶ X` whose source is a scheme over a separably closed field in which `ℓ` is invertible is
the shifted unit `𝟙⟦n⟧`, the derived pullback commuting with the shifts. -/
def leftDerivedUpperStarShiftTateTwistDerivedIsoOfSepClosed (d n : ℤ) :
    (CondensedRing.upperStar (Profinite.padicAlgClRingObj ℓ) g).leftDerivedFunctor.obj
        ((shiftFunctor _ n).obj (tateTwistDerived X ℓ d)) ≅
      (shiftFunctor _ n).obj (𝟙_ _) :=
  ((CondensedRing.upperStar (Profinite.padicAlgClRingObj ℓ) g).leftDerivedFunctor.commShiftIso
      n).app _ ≪≫
    (shiftFunctor _ n).mapIso (leftDerivedUpperStarTateTwistDerivedIsoUnitOfSepClosed ℓ g f d)

end ProEtale

end AlgebraicGeometry

namespace Langlands.Henniart.Laumon

variable (k : Type u) [Field k] [Finite k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]

/-- For a finite field `k` of characteristic different from `ℓ`, the derived pullback to
`Spec k̄` of the bounded constructible complex `ℚ̄_ℓ(d)⟦n⟧` on `Spec k` is the shifted unit
`𝟙⟦n⟧`. -/
def geometricTateTwistIso (d n : ℤ) :
    (CondensedRing.upperStar (Profinite.padicAlgClRingObj ℓ)
        (Spec.map (CommRingCat.ofHom (algebraMap k (AlgebraicClosure k))))).leftDerivedFunctor.obj
        (boundedConstructibleTateTwist ℓ (fourierBase k) d n).obj ≅
      (shiftFunctor _ n).obj (𝟙_ _) :=
  haveI := weaklyEtale_specMap_algebraMap_algebraicClosure k
  haveI : NeZero (ℓ : k) := neZero_natCast_of_ringChar_ne ℓ
  haveI : NeZero (ℓ : AlgebraicClosure k) :=
    ‹NeZero (ℓ : k)›.of_injective (algebraMap k (AlgebraicClosure k)).injective
  AlgebraicGeometry.ProEtale.leftDerivedUpperStarShiftTateTwistDerivedIsoOfSepClosed ℓ
    (Spec.map (CommRingCat.ofHom (algebraMap k (AlgebraicClosure k))))
    (𝟙 (Spec (.of (AlgebraicClosure k)))) d n

/-- For a finite field `k` of characteristic different from `ℓ`, the derived pullback to
`Spec k̄` of the bounded constructible complex `ℚ̄_ℓ(d)⟦0⟧` on `Spec k` is the unit. -/
def geometricTateTwistZeroIso (d : ℤ) :
    (CondensedRing.upperStar (Profinite.padicAlgClRingObj ℓ)
        (Spec.map (CommRingCat.ofHom (algebraMap k (AlgebraicClosure k))))).leftDerivedFunctor.obj
        (boundedConstructibleTateTwist ℓ (fourierBase k) d 0).obj ≅ 𝟙_ _ :=
  geometricTateTwistIso k ℓ d 0 ≪≫ (shiftFunctorZero _ ℤ).app _

end Langlands.Henniart.Laumon
