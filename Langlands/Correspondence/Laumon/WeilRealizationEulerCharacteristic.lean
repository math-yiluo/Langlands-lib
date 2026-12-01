import Langlands.MathlibBase
import Langlands.Correspondence.Laumon.WeilCompactEuler
import Langlands.Correspondence.Laumon.WeilRealizationOperations
import Langlands.Correspondence.Laumon.EulerPoincare
import WeilConjectures.WeilSheaf.SmoothPurityDescentSingle
import WeilConjectures.WeilSheaf.LowerShriekFunctoriality
import WeilConjectures.DeligneLaumon.Reduction.QuasiFiniteStalk
import WeilConjectures.SixFunctors.ProEtale.Adic.CondensedModelEquivalenceFunctoriality

/-!
# Euler characteristics of Weil realizations of sheaves and extensions by zero

Let `X` be a separated scheme of finite type over a finite field `k` and `ℓ ≠ char k` a prime.
The compact-support Euler characteristic `compactEulerCharacteristic k ℓ X K` of a bounded
constructible complex `K` is by definition that of its Weil realization
(`Langlands.Henniart.Laumon.compactEulerCharacteristic_eq_weilRealization`). This file proves:

* `Langlands.Henniart.Laumon.compactEulerCharacteristic_openOverLowerShriek`: for an open
  `U ⊆ X` with inclusion `j` and a bounded constructible complex `L` on `U`,
  `χ_c(X_k̄, j_! L) = χ_c(U_k̄, L)`;
* `Langlands.Henniart.Laumon.weilRealizationLisseComplexIso`: for an open `U` on which the
  cohomology sheaf `𝓗^i K` is lisse, the Weil realization of the lisse sheaf `(𝓗^i K)|_U` is the
  `i`-th cohomology sheaf of the restriction to `U` of the Weil realization of `K`, placed in
  degree `0`.

The second rests on `AlgebraicGeometry.WeilComplex.finiteBaseNativeDescentSingleIso`: if a
complex `Q` is a sheaf `M` placed in degree `0` and `M` is the `n`-th cohomology sheaf of a complex
`P`, then the native descent of `Q` is the `n`-th cohomology sheaf of the native descent of `P`,
placed in degree `0`.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped AlgebraicGeometry.ProEtale

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived

namespace AlgebraicGeometry.WeilComplex

variable {k₀ : Type u} [Field k₀] [Finite k₀] {l : ℕ} [Fact l.Prime]
  [Fact (ringChar k₀ ≠ l)] {X : Scheme.{u}}
  [X.Over (Spec (CommRingCat.of k₀))]
  [IsSeparated (X ↘ Spec (CommRingCat.of k₀))]
  [LocallyOfFiniteType (X ↘ Spec (CommRingCat.of k₀))]
  [QuasiCompact (X ↘ Spec (CommRingCat.of k₀))]

/-- The condensed model of the `n`-th cohomology sheaf of the native descent of a bounded
constructible complex `P` on `X` is the pullback to the geometric fibre, with its canonical
Frobenius structure, of the `n`-th cohomology sheaf of `P`: the comparison
`finiteBaseNativeDescentComparison` and the exactness of the coefficient equivalence and of the
pullback to the geometric fibre. -/
def finiteBaseNativeDescentHomologyCondensedIso
    (P : Dᵇc(X)⟦Profinite.padicAlgClRingObj l⟧) (n : ℤ) :
    (ProEtaleWeilSheaf.toCondensed k₀ l X).obj
        ((homologySheaf n).obj ((finiteBaseNativeDescent (k₀ := k₀) (l := l)).obj P)).obj ≅
      (CondensedRing.geometricFiberWeilLowerStar (Profinite.padicAlgClRingObj l)
        (X ↘ Spec (CommRingCat.of k₀))).obj
        ((_root_.DerivedCategory.homologyFunctor _ n).obj P.obj) :=
  (ProEtaleWeilSheaf.homologyFunctorCompToCondensedIso k₀ l X n).app _ ≪≫
    (_root_.DerivedCategory.homologyFunctor _ n).mapIso
      ((finiteBaseNativeDescentComparison (k₀ := k₀) (l := l) (X := X)).app P) ≪≫
    ((Functor.mapDerivedCategoryHomologyFunctorIso
      (CondensedRing.geometricFiberWeilLowerStar (Profinite.padicAlgClRingObj l)
        (X ↘ Spec (CommRingCat.of k₀))) n).app P.obj).symm

/-- **Native descent of a sheaf placed in degree zero.** Let `P` and `Q` be bounded constructible
complexes on `X` with `Q` isomorphic to a sheaf `M` placed in degree `0` and `M` isomorphic to
the `n`-th cohomology sheaf of `P`. Then the native descent of `Q` is the `n`-th cohomology sheaf
of the native descent of `P`, placed in degree `0`. -/
def finiteBaseNativeDescentSingleIso (P Q : Dᵇc(X)⟦Profinite.padicAlgClRingObj l⟧) (n : ℤ)
    (M : CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1})
      (condensedRingObj (Profinite.padicAlgClRingObj l) X))
    (β : (_root_.DerivedCategory.homologyFunctor _ n).obj P.obj ≅ M)
    (e : Q.obj ≅ (_root_.DerivedCategory.singleFunctor _ 0).obj M) :
    (finiteBaseNativeDescent (k₀ := k₀) (l := l)).obj Q ≅
      WeilSheaf.toComplex.obj
        ((homologySheaf n).obj ((finiteBaseNativeDescent (k₀ := k₀) (l := l)).obj P)) :=
  finiteBaseNativeDescentShiftedSheafIso Q _ M
      (finiteBaseNativeDescentHomologyCondensedIso P n ≪≫
        (CondensedRing.geometricFiberWeilLowerStar (Profinite.padicAlgClRingObj l)
          (X ↘ Spec (CommRingCat.of k₀))).mapIso β) 0
      (e ≪≫ ((shiftFunctorZero _ ℤ).app _).symm) ≪≫
    (shiftFunctorZero _ ℤ).app _

end AlgebraicGeometry.WeilComplex

namespace Langlands.Henniart.Laumon

section Invariance

variable (k : Type u) [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
  (X : Over (Spec (.of k))) [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom]

/-- Isomorphic complexes have the same compactly supported cohomology dimensions. -/
theorem compactCohomologyDimension_congr {K K' : Dᵇc(X.left)⟦Profinite.padicAlgClRingObj ℓ⟧}
    (e : K ≅ K') (n : ℤ) :
    compactCohomologyDimension k ℓ X K n = compactCohomologyDimension k ℓ X K' n := by
  let : X.left.Over (Spec (.of k)) := ⟨X.hom⟩
  have : IsSeparated (X.left ↘ Spec (.of k)) := inferInstanceAs (IsSeparated X.hom)
  have : LocallyOfFiniteType (X.left ↘ Spec (.of k)) :=
    inferInstanceAs (LocallyOfFiniteType X.hom)
  have : QuasiCompact (X.left ↘ Spec (.of k)) := inferInstanceAs (QuasiCompact X.hom)
  exact LinearEquiv.finrank_eq (WeilComplex.compactlySupportedCohomologyEquivOfIso
    ((weilRealization k ℓ X).mapIso e) n).toLinearEquiv

/-- Isomorphic complexes have the same compact-support Euler characteristic. -/
theorem compactEulerCharacteristic_congr {K K' : Dᵇc(X.left)⟦Profinite.padicAlgClRingObj ℓ⟧}
    (e : K ≅ K') :
    compactEulerCharacteristic k ℓ X K = compactEulerCharacteristic k ℓ X K' := by
  simp only [compactEulerCharacteristic, compactCohomologyDimension_congr k ℓ X e]

end Invariance

variable {k : Type u} [Field k] [Fintype k] {ℓ : ℕ} [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]

-- For `X : Over (Spec k)`, the structure morphism `X.left ↘ Spec k` of the induced `OverClass`
-- instance is `X.hom`; these local instances transfer the finiteness hypotheses on `X.hom`.
local instance instIsSeparatedLeft (X : Over (Spec (.of k))) [IsSeparated X.hom] :
    IsSeparated (X.left ↘ Spec (.of k)) := ‹IsSeparated X.hom›

local instance instLocallyOfFiniteTypeLeft (X : Over (Spec (.of k))) [LocallyOfFiniteType X.hom] :
    LocallyOfFiniteType (X.left ↘ Spec (.of k)) := ‹LocallyOfFiniteType X.hom›

local instance instQuasiCompactLeft (X : Over (Spec (.of k))) [QuasiCompact X.hom] :
    QuasiCompact (X.left ↘ Spec (.of k)) := ‹QuasiCompact X.hom›

variable (X : Over (Spec (.of k))) [LocallyOfFiniteType X.hom] [QuasiCompact X.hom]
  [IsSeparated X.hom]

/-- The compact-support Euler characteristic of a bounded constructible complex is that of its
Weil realization. -/
theorem compactEulerCharacteristic_eq_weilRealization
    (K : Dᵇc(X.left)⟦Profinite.padicAlgClRingObj ℓ⟧) :
    compactEulerCharacteristic k ℓ X K =
      ((weilRealization k ℓ X).obj K).compactEulerCharacteristic :=
  rfl

/-- **The Euler characteristic of an extension by zero**: for an open `U ⊆ X` with inclusion
`j` and a bounded constructible complex `L` on `U`, `χ_c(X_k̄, j_!L) = χ_c(U_k̄, L)`. The Weil
realization carries `j_!` to the compactly supported direct image of Weil complexes along `j`
(`weilRealizationOpenImmersionIso`), and compactly supported direct images compose
(`WeilComplex.nonempty_derivedLowerShriek_comp_iso`). -/
theorem compactEulerCharacteristic_openOverLowerShriek (U : X.left.Opens)
    (L : Dᵇc(U)⟦Profinite.padicAlgClRingObj ℓ⟧) :
    compactEulerCharacteristic k ℓ X
        ((boundedConstructibleOpenImmersionLowerShriek (Profinite.padicAlgClRingObj ℓ) ℓ
          (openOverHom X U)).obj L) =
      compactEulerCharacteristic k ℓ (openOver X U) L := by
  have : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  have : CompactSpace X.left := QuasiCompact.compactSpace_of_compactSpace X.hom
  have : IsNoetherian X.left := {}
  have : QuasiCompact (openOverHom X U).left := inferInstanceAs (QuasiCompact U.ι)
  have : IsSeparated (openOverHom X U).left := inferInstanceAs (IsSeparated U.ι)
  have : LocallyOfFiniteType (openOverHom X U).left := inferInstanceAs (LocallyOfFiniteType U.ι)
  let E₁ : (weilRealization k ℓ X).obj
        ((boundedConstructibleOpenImmersionLowerShriek (Profinite.padicAlgClRingObj ℓ) ℓ
          (openOverHom X U)).obj L) ≅
      (WeilComplex.derivedLowerShriek k ℓ (openOverHom X U).left).obj
        ((weilRealization k ℓ (openOver X U)).obj L) :=
    (weilRealizationOpenImmersionIso ℓ (openOverHom X U)).app L
  obtain ⟨e⟩ := WeilComplex.nonempty_derivedLowerShriek_comp_iso (k₀ := k) (l := ℓ)
    (openOverHom X U).left (X.left ↘ Spec (.of k))
  let E₂ : (WeilComplex.derivedLowerShriek k ℓ (X.left ↘ Spec (.of k))).obj
        ((WeilComplex.derivedLowerShriek k ℓ (openOverHom X U).left).obj
          ((weilRealization k ℓ (openOver X U)).obj L)) ≅
      (WeilComplex.derivedLowerShriek k ℓ ((openOver X U).left ↘ Spec (.of k))).obj
        ((weilRealization k ℓ (openOver X U)).obj L) :=
    (e.app _).symm ≪≫ (WeilComplex.derivedLowerShriekCongr (comp_over _ _)).app _
  refine finsum_congr fun n ↦ ?_
  congr 2
  exact ((WeilComplex.compactlySupportedCohomologyEquivOfIso E₁ n).toLinearEquiv.trans
    (WeilSheaf.globalSectionsEquivOfIso
      ((WeilComplex.homologySheaf n).mapIso E₂)).toLinearEquiv).finrank_eq

/-- The `i`-th cohomology sheaf of the restriction of `K` to `U`, in the model of condensed
modules, is the condensed model of the restriction to `U` of the `ℓ`-adic sheaf `𝓗^i K`. -/
def homologyUpperStarIsoCurveCohomologySheaf (U : X.left.Opens)
    (K : Dᵇc(X.left)⟦Profinite.padicAlgClRingObj ℓ⟧) (i : ℤ) :
    (_root_.DerivedCategory.homologyFunctor _ i).obj
        ((boundedConstructibleUpperStar (Profinite.padicAlgClRingObj ℓ) ℓ
          (openOverHom X U)).obj K).obj ≅
      (adicSheafEquivCondensedMod ℓ U).functor.obj
        ((U.ι)^*ᵃ[ℓ].obj (curveCohomologySheaf ℓ X.left K i)) :=
  (_root_.DerivedCategory.homologyFunctor _ i).mapIso
      ((CondensedRing.leftDerivedUpperStarIsoMapDerivedCategory
        (Profinite.padicAlgClRingObj ℓ) U.ι).app K.obj) ≪≫
    ((Functor.mapDerivedCategoryHomologyFunctorIso
      (CondensedRing.upperStar (Profinite.padicAlgClRingObj ℓ) U.ι) i).app K.obj).symm ≪≫
    (CondensedRing.upperStar (Profinite.padicAlgClRingObj ℓ) U.ι).mapIso
      ((adicSheafEquivCondensedMod ℓ X.left).counitIso.app _).symm ≪≫
    ((adicUpperStarCompCondensedModIso ℓ U.ι).app _).symm

/-- **The Weil realization of a cohomology sheaf on an open.** For a bounded constructible complex
`K` on `X`, a nonempty open `U` on which `𝓗^i K` is lisse, and the lisse sheaf
`F = (𝓗^i K)|_U`, the Weil realization of `F` (placed in degree `0`) is the `i`-th cohomology sheaf
of the restriction to `U` of the Weil realization of `K`, placed in degree `0`. -/
def weilRealizationLisseComplexIso (U : X.left.Opens)
    (K : Dᵇc(X.left)⟦Profinite.padicAlgClRingObj ℓ⟧) (i : ℤ)
    (hU : ProEtale.IsAdicLisseSheaf ((U.ι)^*ᵃ[ℓ].obj (curveCohomologySheaf ℓ X.left K i))) :
    (weilRealization k ℓ (openOver X U)).obj (lisseComplex ℓ U ⟨_, hU⟩) ≅
      WeilSheaf.toComplex.obj ((WeilComplex.homologySheaf i).obj
        ((WeilComplex.upperStar (openOverHom X U).left).obj ((weilRealization k ℓ X).obj K))) := by
  have : IsSeparated ((openOver X U).left ↘ Spec (.of k)) :=
    inferInstanceAs (IsSeparated (openOver X U).hom)
  have : LocallyOfFiniteType ((openOver X U).left ↘ Spec (.of k)) :=
    inferInstanceAs (LocallyOfFiniteType (openOver X U).hom)
  have : QuasiCompact ((openOver X U).left ↘ Spec (.of k)) :=
    inferInstanceAs (QuasiCompact (openOver X U).hom)
  exact WeilComplex.finiteBaseNativeDescentSingleIso (k₀ := k) (l := ℓ) (X := (openOver X U).left)
      ((boundedConstructibleUpperStar (Profinite.padicAlgClRingObj ℓ) ℓ (openOverHom X U)).obj K)
      (lisseComplex ℓ U ⟨_, hU⟩) i _ (homologyUpperStarIsoCurveCohomologySheaf X U K i)
      (Iso.refl _) ≪≫
    WeilSheaf.toComplex.mapIso ((WeilComplex.homologySheaf i).mapIso
      ((weilRealizationUpperStarIso ℓ (openOverHom X U)).app K))

end Langlands.Henniart.Laumon
