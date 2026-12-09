import Langlands.MathlibBase
import Langlands.Geometry.LambdaAdicComparison
import Langlands.Geometry.EtaleSmoothProperPurity
import WeilConjectures.ZetaFunction.LissePurity
import WeilConjectures.WeilSheaf.GeometricFiberPullback
import WeilConjectures.WeilSheaf.CondensedModelWeil
import WeilConjectures.TraceFormula.ConstructibleGeneration

/-! # The Weil sheaf of a lisse reduction system

The bridge from the λ-adic comparison of `Langlands.Geometry.LambdaAdicComparison` to the Weil
sheaves of the pinned package weil-conjectures. For a lisse reduction system `L` on a separated
scheme `X₀` of finite type over a finite field `k`, `WeilSheafData` gives a lisse Weil sheaf `F`
on `X₀`, an isomorphism of the realization of `S = L ⋙ p^*` on the geometric fibre `X̄` with the
underlying sheaf of `F` in degree zero, and the coherence of the realized Frobenius
correspondence (the Library's `frobeniusCoefficient` carried by the comparison data) with the
iterated Weil structure of `F` through `Fj^* ≅ (Frʲ)^*`, where `Fj = F ≫ Frʲ` (`F` the absolute
`|k|ʲ`-power Frobenius, `Fr` the geometric Galois Frobenius). The statements are: the
compatibilities on cohomology (C) and on stalks, at a geometric point (S′) and at the package's
stalk of a closed point (S), the existence of such data (`LambdaAdicWeilSheafStatement`), the
transport of pointwise purity to punctual purity, the passage from purity at every embedding to
Weil numbers, and the independence of the geometric fibre. The module states and does not prove
them.
-/

noncomputable section

namespace Langlands.Geometry.LambdaAdicWeilSheaf

open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open _root_.AlgebraicGeometry.ProEtale _root_.AlgebraicGeometry.ProEtale.CondensedRing
open EtaleDerivedSections EtaleDerivedGlobalPullback EtaleInverseImage
open EtaleFrobeniusCorrespondenceLefschetz LambdaAdicRealization EtaleSmoothProperPurity
open Langlands.Shimura.Coefficients Langlands.Cohomology.Weights
open scoped CategoryTheory.Obj

universe u wX wY wR

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

-- The ring structure of `condensedRingObj Λ X` used by the bounded constructible categories is
-- `Functor.monObjObj` (scoped in `CategoryTheory.Obj`); two later global instances of higher
-- priority are erased here so that the terms of this file agree with those of the package.
attribute [-instance] ModuleObjectRingedComparison.coefficientMonoid
attribute [-instance] WeilConjectures.SixFunctors.integralModel_coefficientMonObj

-- Use the same small-hom localization as the package's bounded constructible category.
noncomputable local instance (priority := 30000) adicDerived {X : Scheme.{u}}
    (R : Sheaf (Scheme.ProEt.topology X) Ab.{u + 1}) [MonObj R] [IsCommMonObj R] :
    HasDerivedCategory.{u + 1}
      (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1}) R) :=
  HasDerivedCategory.ofIsGrothendieckAbelian.{u + 1, u + 1, u + 2} _

section Fibre

variable (k : Type u) [Field k] [Finite k] (X₀ : Scheme.{u}) [X₀.Over (Spec (.of k))]
  [LocallyOfFiniteType (X₀ ↘ Spec (.of k))] [QuasiCompact (X₀ ↘ Spec (.of k))]
  [IsSeparated (X₀ ↘ Spec (.of k))]

/-- The package's geometric fibre `X̄ = X₀ ×_k k̄`, over `k̄ = AlgebraicClosure k`, as a
separated scheme of finite type over `k̄`. -/
def geometricFibre : SeparatedFiniteType (AlgebraicClosure k) where
  base := Over.mk (X₀ ↘ Spec (.of k)).geometricFiberToAlgebraicClosure
  locallyOfFiniteType := inferInstanceAs (LocallyOfFiniteType (pullback.snd _ _))
  quasiCompact := inferInstanceAs (QuasiCompact (pullback.snd _ _))
  isSeparated := inferInstanceAs (IsSeparated (pullback.snd _ _))

end Fibre

section Bridge

variable {k : Type u} [Field k] [Finite k] (X₀ : Scheme.{u}) [X₀.Over (Spec (.of k))]
  [LocallyOfFiniteType (X₀ ↘ Spec (.of k))] [QuasiCompact (X₀ ↘ Spec (.of k))]
  [IsSeparated (X₀ ↘ Spec (.of k))]
  {ℓ : ℕ} [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
  [Fact (ringChar (AlgebraicClosure k)).Prime] [Fact (ringChar (AlgebraicClosure k) ≠ ℓ)]
  {𝒪 K : Type u} [CommRing 𝒪] [IsLocalRing 𝒪] [Field K] [Algebra 𝒪 K]
  {P : CoefficientPresentation ℓ 𝒪 K}

/-- The pullback `S = L ⋙ p^*` of a lisse reduction system on `X₀` to the geometric fibre,
along the projection `p : X̄ ⟶ X₀`. -/
abbrev fibreSystem (D : RealizationData P (Ω := AlgebraicClosure k)) (L : LisseSystems 𝒪 X₀) :
    LisseSystems 𝒪 (geometricFibre k X₀).base.left :=
  (D.pull (X₀ ↘ Spec (.of k)).geometricFiberProj).obj L

/-- The Frobenius structure `Fj^* S ⟶ S` of the pulled-back system, from the Library's
`frobeniusCoefficient`, as a morphism of lisse systems on the geometric fibre. -/
def fibreFrobeniusCoefficient (D : RealizationData P (Ω := AlgebraicClosure k))
    (L : LisseSystems 𝒪 X₀) (j : ℕ) (Fj : (geometricFibre k X₀).base ⟶ (geometricFibre k X₀).base)
    (hFj : Fj.left ≫ (X₀ ↘ Spec (.of k)).geometricFiberProj =
      (X₀ ↘ Spec (.of k)).geometricFiberProj ≫
        End.asHom (End.of (X₀ ↘ Spec (.of k)).modelFrobenius ^ j)) :
    (D.pull Fj.left).obj (fibreSystem X₀ D L) ⟶ fibreSystem X₀ D L :=
  ObjectProperty.homMk
    ((Functor.associator L.obj (inverseImage (X₀ ↘ Spec (.of k)).geometricFiberProj 𝒪)
        (inverseImage Fj.left 𝒪)).hom ≫
      Functor.whiskerLeft L.obj
        (frobeniusCoefficient (𝒪 := 𝒪) (X₀ ↘ Spec (.of k))
          (X₀ ↘ Spec (.of k)).geometricFiberProj Fj.left j hFj))

variable {X₀} in
/-- The underlying sheaf of a Weil sheaf, as a module over the package's condensed rational
coefficients `ℚ̲̄_ℓ` on the geometric fibre. -/
abbrev condensedCarrier (F : WeilSheaf k ℓ X₀) :
    Mod (Sheaf (Scheme.ProEt.topology (geometricFibre k X₀).base.left) Ab.{u + 1})
      (rationalRing ℓ (geometricFibre k X₀).base.left) :=
  (adicSheafEquivCondensedMod ℓ (geometricFibre k X₀).base.left).functor.obj F.obj.carrier

variable (k) in
/-- The `j`-th power of the geometric Galois Frobenius `Fr = 𝟙 × σ` of the geometric fibre. -/
abbrev fibreGaloisFrobenius (j : ℕ) :
    (geometricFibre k X₀).base.left ≅ (geometricFibre k X₀).base.left :=
  ((X₀ ↘ Spec (.of k)).geometricGaloisFrobenius ^ j).asIso

variable (k) in
/-- The absolute `|k|ʲ`-power Frobenius of the geometric fibre. -/
abbrev fibreAbsoluteFrobenius (j : ℕ) :
    (geometricFibre k X₀).base.left ⟶ (geometricFibre k X₀).base.left :=
  (X₀ ↘ Spec (.of k)).geometricFiber.iterateFrobenius (FiniteField.ringChar_prime k)
    (X₀ ↘ Spec (.of k)).isOfCharacteristic_geometricFiber (FiniteField.frobeniusExponent k * j)

variable {X₀} in
/-- The pullback along a lift `Fj = F ≫ Frʲ` of the `j`-th Frobenius power, `F` the absolute
`|k|ʲ`-power Frobenius of `X̄`, is the pullback along `Frʲ`: `F^* ≅ 𝟭` on modules over
`ℚ̲̄_ℓ`. For `j = 1` and `Fj` the scheme Frobenius this is the package's
`upperStarGeometricFiberFrobeniusIso`. -/
def fibreFrobeniusPullbackIso (j : ℕ)
    (Fj : (geometricFibre k X₀).base ⟶ (geometricFibre k X₀).base)
    (hFr : Fj.left = fibreAbsoluteFrobenius k X₀ j ≫ (fibreGaloisFrobenius k X₀ j).hom) :
    upperStar (Profinite.padicAlgClRingObj ℓ) Fj.left ≅
      upperStar (Profinite.padicAlgClRingObj ℓ) (fibreGaloisFrobenius k X₀ j).hom :=
  upperStarCongr (Profinite.padicAlgClRingObj ℓ) hFr ≪≫
    upperStarComp (Profinite.padicAlgClRingObj ℓ) (fibreAbsoluteFrobenius k X₀ j)
      (fibreGaloisFrobenius k X₀ j).hom ≪≫
    Functor.isoWhiskerLeft _ (upperStarIterateFrobeniusIso (Profinite.padicAlgClRingObj ℓ)
      (FiniteField.ringChar_prime k) (X₀ ↘ Spec (.of k)).isOfCharacteristic_geometricFiber
      (FiniteField.frobeniusExponent k * j)) ≪≫
    Functor.rightUnitor _

variable {X₀} in
/-- The iterated Weil structure `φ_j : (Frʲ)^* F ≅ F` of a Weil sheaf
(`WeilSheaf.frobeniusPowIso`), carried to the condensed carrier: `(Frʲ)^* ≅ (Fr⁻ʲ)_*` on
modules over `ℚ̲̄_ℓ` and the compatibility of the two models with pushforward. -/
def condensedFrobeniusPowIso (F : WeilSheaf k ℓ X₀) (j : ℕ) :
    (upperStar (Profinite.padicAlgClRingObj ℓ) (fibreGaloisFrobenius k X₀ j).hom).obj
        (condensedCarrier F) ≅ condensedCarrier F :=
  (upperStarIsoLowerStarInv (Profinite.padicAlgClRingObj ℓ) (fibreGaloisFrobenius k X₀ j)).app
      (condensedCarrier F) ≪≫
    (adicLowerStarCompCondensedModIso ℓ (fibreGaloisFrobenius k X₀ j).inv).symm.app
      F.obj.carrier ≪≫
    (adicSheafEquivCondensedMod ℓ (geometricFibre k X₀).base.left).functor.mapIso
      (F.frobeniusPowIso j)

variable {X₀} in
/-- The derived carrier of a Weil sheaf: its condensed carrier in degree zero, an object of the
bounded constructible category once the carrier is constructible. -/
abbrev derivedCarrier (F : WeilSheaf k ℓ X₀)
    (hF : IsConstructibleModuleObject (rationalRing ℓ (geometricFibre k X₀).base.left)
      (condensedCarrier F)) :
    Realized ℓ (geometricFibre k X₀).base.left :=
  ⟨(DerivedCategory.singleFunctor _ 0).obj (condensedCarrier F),
    boundedConstructible_singleFunctor_obj _ _ 0 _ hF⟩

variable {X₀} in
/-- The derived pullback of a module in degree zero is its pullback in degree zero, in the
bounded constructible category over the geometric fibre
(`boundedConstructibleUpperStarSingleFunctorIso`). -/
def singlePullbackIso
    (M : Mod (Sheaf (Scheme.ProEt.topology (geometricFibre k X₀).base.left) Ab.{u + 1})
      (rationalRing ℓ (geometricFibre k X₀).base.left))
    (hM : IsConstructibleModuleObject (rationalRing ℓ (geometricFibre k X₀).base.left) M)
    (Fj : (geometricFibre k X₀).base ⟶ (geometricFibre k X₀).base) :
    (ordinaryPullback ℓ Fj).obj ⟨(DerivedCategory.singleFunctor _ 0).obj M,
        boundedConstructible_singleFunctor_obj _ _ 0 _ hM⟩ ≅
      ⟨(DerivedCategory.singleFunctor _ 0).obj
          ((upperStar (Profinite.padicAlgClRingObj ℓ) Fj.left).obj M),
        boundedConstructible_singleFunctor_obj _ _ 0 _
          (IsConstructibleModuleObject.upperStar _ Fj.left hM)⟩ :=
  boundedConstructibleUpperStarSingleFunctorIso ℓ Fj M hM

variable {X₀} in
/-- An isomorphism of constructible modules over `ℚ̲̄_ℓ` on the geometric fibre, placed in degree
zero, as an isomorphism of the bounded constructible category. -/
def singleIso
    {M N : Mod (Sheaf (Scheme.ProEt.topology (geometricFibre k X₀).base.left) Ab.{u + 1})
      (rationalRing ℓ (geometricFibre k X₀).base.left)}
    (hM : IsConstructibleModuleObject (rationalRing ℓ (geometricFibre k X₀).base.left) M)
    (hN : IsConstructibleModuleObject (rationalRing ℓ (geometricFibre k X₀).base.left) N)
    (e : M ≅ N) :
    (⟨(DerivedCategory.singleFunctor _ 0).obj M,
        boundedConstructible_singleFunctor_obj _ _ 0 _ hM⟩ : Realized ℓ _) ≅
      ⟨(DerivedCategory.singleFunctor _ 0).obj N,
        boundedConstructible_singleFunctor_obj _ _ 0 _ hN⟩ :=
  (ProEtale.boundedConstructible _).fullyFaithfulι.preimageIso
    ((DerivedCategory.singleFunctor _ 0).mapIso e)

variable {X₀} in
/-- The Weil structure of the derived carrier for `Fj`, in the bounded constructible category:
the derived pullback of a module in degree zero is its pullback in degree zero
(`boundedConstructibleUpperStarSingleFunctorIso`), followed by `fibreFrobeniusPullbackIso` and
`condensedFrobeniusPowIso`. -/
def derivedFrobeniusIso (F : WeilSheaf k ℓ X₀)
    (hF : IsConstructibleModuleObject (rationalRing ℓ (geometricFibre k X₀).base.left)
      (condensedCarrier F)) (j : ℕ)
    (Fj : (geometricFibre k X₀).base ⟶ (geometricFibre k X₀).base)
    (hFr : Fj.left = fibreAbsoluteFrobenius k X₀ j ≫ (fibreGaloisFrobenius k X₀ j).hom) :
    (ordinaryPullback ℓ Fj).obj (derivedCarrier F hF) ≅ derivedCarrier F hF :=
  singlePullbackIso (condensedCarrier F) hF Fj ≪≫
    singleIso (M := (upperStar (Profinite.padicAlgClRingObj ℓ) Fj.left).obj (condensedCarrier F))
      (IsConstructibleModuleObject.upperStar _ Fj.left hF) hF
      ((fibreFrobeniusPullbackIso j Fj hFr).app (condensedCarrier F) ≪≫
        condensedFrobeniusPowIso F j)

variable {X₀} in
/-- The isomorphism of the stalk diagram of `localOperator` for the identity correspondence,
`((S ⋙ 𝟙^*) ⋙ y^*) ⋙ Γ`, with the stalk diagram `S ⋙ (y^* ⋙ Γ)` of `etaleStalk`. -/
def stalkDiagramIso (S : ℕᵒᵖ ⥤ ModuleSheaf (geometricFibre k X₀).base.left 𝒪)
    (y : Spec (.of (AlgebraicClosure k)) ⟶ (geometricFibre k X₀).base.left) :
    ((S ⋙ inverseImage (𝟙 _) 𝒪) ⋙ inverseImage y 𝒪) ⋙
        sections (Spec (.of (AlgebraicClosure k))) 𝒪 ≅
      S ⋙ (inverseImage y 𝒪 ⋙ sections (Spec (.of (AlgebraicClosure k))) 𝒪) :=
  Functor.isoWhiskerRight (Functor.isoWhiskerLeft S (inverseImageId 𝒪 _) ≪≫ Functor.rightUnitor S)
    (inverseImage y 𝒪 ⋙ sections (Spec (.of (AlgebraicClosure k))) 𝒪)

/-- **The Weil sheaf of a lisse reduction system.** For a lisse reduction system `L` on `X₀` and
comparison data `D` over `k̄ = AlgebraicClosure k`: a lisse Weil sheaf `weilSheaf = F` on `X₀`;
an isomorphism `iso` in the bounded constructible category of the geometric fibre between the
realization of `S = L ⋙ p^*` and the underlying sheaf of `F` in degree zero; and the Frobenius
coherence `frobenius`: for every `j > 0` and every lift `Fj` of the `j`-th power of the Frobenius
of `X₀` with `Fj = F ≫ Frʲ` (`F` the absolute `|k|ʲ`-power Frobenius of `X̄`, `Fr` the geometric
Galois Frobenius), the map on realizations that `RealizationData.pullbackCoefficient` attaches to
the Library's `frobeniusCoefficient` is, under `iso`, the Weil structure `derivedFrobeniusIso` of
the derived carrier, built from the `j`-th iterate of the Weil structure of `F`. In the sense of
Deligne (Weil II, 1.1.14), `F` is the Weil sheaf of the realized Frobenius correspondence; it is
not required to be the pullback of a sheaf on `X₀`. -/
structure WeilSheafData (D : ComparisonData.{u, wX, wY, wR} P (Ω := AlgebraicClosure k))
    (L : LisseSystems 𝒪 X₀) where
  /-- The Weil sheaf. -/
  weilSheaf : WeilSheaf k ℓ X₀
  /-- The Weil sheaf is lisse. -/
  isLisse : weilSheaf.IsLisse
  /-- The condensed carrier of the Weil sheaf is constructible. -/
  constructible : IsConstructibleModuleObject (rationalRing ℓ (geometricFibre k X₀).base.left)
    (condensedCarrier weilSheaf)
  /-- The realization of the pulled-back system is the derived carrier of the Weil sheaf. -/
  iso : (D.realization.realize (geometricFibre k X₀)).obj (fibreSystem X₀ D.realization L) ≅
    derivedCarrier weilSheaf constructible
  /-- The Library's Frobenius structure corresponds to the iterated Weil structure. -/
  frobenius : ∀ (j : ℕ), 0 < j →
    ∀ (Fj : (geometricFibre k X₀).base ⟶ (geometricFibre k X₀).base)
      (hFj : Fj.left ≫ (X₀ ↘ Spec (.of k)).geometricFiberProj =
        (X₀ ↘ Spec (.of k)).geometricFiberProj ≫
          End.asHom (End.of (X₀ ↘ Spec (.of k)).modelFrobenius ^ j))
      (hFr : Fj.left = fibreAbsoluteFrobenius k X₀ j ≫ (fibreGaloisFrobenius k X₀ j).hom),
      D.realization.pullbackCoefficient Fj
          (fibreFrobeniusCoefficient X₀ D.realization L j Fj hFj) =
        (ordinaryPullback ℓ Fj).map iso.hom ≫
          (derivedFrobeniusIso _ constructible j Fj hFr).hom ≫ iso.inv

namespace WeilSheafData

variable {X₀} {D : ComparisonData.{u, wX, wY, wR} P (Ω := AlgebraicClosure k)}
  {L : LisseSystems 𝒪 X₀}

/-- **(C) Cohomology.** For `X₀` proper, every degree `i`, every `j > 0` and every lift `Fj`
of the `j`-th Frobenius power: there is a linear isomorphism `e` from degree `i` of the
compactly supported cohomology of the derived carrier to the cohomology `F.cohomology i` of the
Weil sheaf such that the Library's operator `frobeniusOperator i φ` on `K ⊗ lim_n Hⁱ(X̄, S_n)`,
extended to `ℚ̄_ℓ` and carried by `D.cohomologyIso` and `iso`, becomes `Frʲ` on
`F.cohomology i`. -/
def CohomologyFrobenius (W : WeilSheafData X₀ D L) [IsProper (geometricFibre k X₀).base.hom]
    [HasDerivedCategory.{wX} (ModuleSheaf (geometricFibre k X₀).base.left 𝒪)]
    [HasDerivedCategory.{wR} (ModuleCat.{u} 𝒪)] : Prop :=
  ∀ (i j : ℕ), 0 < j →
    ∀ (Fj : (geometricFibre k X₀).base ⟶ (geometricFibre k X₀).base)
      (hFj : Fj.left ≫ (X₀ ↘ Spec (.of k)).geometricFiberProj =
        (X₀ ↘ Spec (.of k)).geometricFiberProj ≫
          End.asHom (End.of (X₀ ↘ Spec (.of k)).modelFrobenius ^ j)),
      ∃ e : (proEtaleCohomology ℓ (geometricFibre k X₀) i).obj
            (derivedCarrier W.weilSheaf W.constructible) ≃ₗ[PadicAlgCl ℓ]
          (W.weilSheaf.cohomology (i : ℤ)).carrier,
        e.toLinearMap ∘ₗ
            ((proEtaleCohomology ℓ (geometricFibre k X₀) i).map W.iso.inv ≫
              (D.cohomologyIso (geometricFibre k X₀) i).inv.app (fibreSystem X₀ D.realization L) ≫
              (extendedLambdaModules P).map (frobeniusOperator (S := (fibreSystem X₀ D.realization L).obj) i
                (fibreFrobeniusCoefficient X₀ D.realization L j Fj hFj).hom) ≫
              (D.cohomologyIso (geometricFibre k X₀) i).hom.app (fibreSystem X₀ D.realization L) ≫
              (proEtaleCohomology ℓ (geometricFibre k X₀) i).map W.iso.hom).hom =
          ((W.weilSheaf.cohomology (i : ℤ)).frobeniusEnd ^ j) ∘ₗ e.toLinearMap

/-- The Library's `localOperator` at a geometric point `y` fixed by the lift `Fj`, extended to
`ℚ̄_ℓ` and carried by `D.stalkIso` and `iso` to the derived stalk at `y` of the derived carrier of
the Weil sheaf. -/
def stalkOperator (W : WeilSheafData X₀ D L) (j : ℕ)
    (Fj : (geometricFibre k X₀).base ⟶ (geometricFibre k X₀).base)
    (hFj : Fj.left ≫ (X₀ ↘ Spec (.of k)).geometricFiberProj =
      (X₀ ↘ Spec (.of k)).geometricFiberProj ≫
        End.asHom (End.of (X₀ ↘ Spec (.of k)).modelFrobenius ^ j))
    (y : fixedPoints (geometricFibre k X₀).base.hom (𝟙 _) (𝟙 _) Fj.left) :
    (proEtaleStalk ℓ y.1 0).obj (derivedCarrier W.weilSheaf W.constructible) ⟶
      (proEtaleStalk ℓ y.1 0).obj (derivedCarrier W.weilSheaf W.constructible) :=
  (proEtaleStalk ℓ y.1 0).map W.iso.inv ≫
    (D.stalkIso (geometricFibre k X₀) y.1).inv.app (fibreSystem X₀ D.realization L) ≫
    (extendedLambdaModules P).map (stalkDiagramIso _ y.1).inv ≫
    (extendedLambdaModules P).map
      (localOperator (S := (fibreSystem X₀ D.realization L).obj)
        (fibreFrobeniusCoefficient X₀ D.realization L j Fj hFj).hom (𝟙 _) y.1 y.2.2) ≫
    (extendedLambdaModules P).map (stalkDiagramIso _ y.1).hom ≫
    (D.stalkIso (geometricFibre k X₀) y.1).hom.app (fibreSystem X₀ D.realization L) ≫
    (proEtaleStalk ℓ y.1 0).map W.iso.hom

/-- **(S′) Stalks at a geometric point.** For every `j > 0`, every lift `Fj` and every geometric
point `y` of `X̄` fixed by `Fj` (so that `y ≫ Frʲ = σʲ ≫ y`, `σ` the geometric Frobenius of `k̄`):
there is a linear isomorphism `e` from the derived stalk of the derived carrier at `y` to the stalk
`F.stalkAt y j` of the Weil sheaf such that `stalkOperator`, the Library's `localOperator` at `y`
extended to `ℚ̄_ℓ` and carried by `D.stalkIso` and `iso`, becomes the Frobenius of
`F.stalkAt y j`. -/
def StalkFrobenius (W : WeilSheafData X₀ D L) : Prop :=
  ∀ (j : ℕ), 0 < j →
    ∀ (Fj : (geometricFibre k X₀).base ⟶ (geometricFibre k X₀).base)
      (hFj : Fj.left ≫ (X₀ ↘ Spec (.of k)).geometricFiberProj =
        (X₀ ↘ Spec (.of k)).geometricFiberProj ≫
          End.asHom (End.of (X₀ ↘ Spec (.of k)).modelFrobenius ^ j))
      (y : fixedPoints (geometricFibre k X₀).base.hom (𝟙 _) (𝟙 _) Fj.left)
      (hy : y.1 ≫ ((X₀ ↘ Spec (.of k)).geometricGaloisFrobenius ^ j).asIso.hom =
        (specGeometricFrobenius k ^ j).asIso.hom ≫ y.1),
      ∃ e : (proEtaleStalk ℓ y.1 0).obj (derivedCarrier W.weilSheaf W.constructible) ≃ₗ[PadicAlgCl ℓ]
          (W.weilSheaf.stalkAt y.1 j hy).carrier,
        e.toLinearMap ∘ₗ (W.stalkOperator j Fj hFj y).hom =
          (W.weilSheaf.stalkAt y.1 j hy).frobeniusEnd ∘ₗ e.toLinearMap

/-- **(S) Stalks at closed points.** For every `j > 0`, every lift `Fj`, every geometric point
`y` of `X̄` fixed by `Fj` and the closed point `x` of `X₀` under `y`, of degree `d` over `k`: there
is a linear isomorphism `e` from the derived stalk of the derived carrier at `y` to the package's
stalk `F.stalk x` (taken at its chosen geometric point over `x`) such that `stalkOperator`
becomes `(F.stalk x).frobeniusEnd ^ (j / d)`. (The degree `d` divides `j`.) -/
def ClosedPointStalkFrobenius (W : WeilSheafData X₀ D L) : Prop :=
  ∀ (j : ℕ), 0 < j →
    ∀ (Fj : (geometricFibre k X₀).base ⟶ (geometricFibre k X₀).base)
      (hFj : Fj.left ≫ (X₀ ↘ Spec (.of k)).geometricFiberProj =
        (X₀ ↘ Spec (.of k)).geometricFiberProj ≫
          End.asHom (End.of (X₀ ↘ Spec (.of k)).modelFrobenius ^ j))
      (y : fixedPoints (geometricFibre k X₀).base.hom (𝟙 _) (𝟙 _) Fj.left)
      (x : X₀.finitePoints),
      (y.1 ≫ (X₀ ↘ Spec (.of k)).geometricFiberProj).base
          (IsLocalRing.closedPoint (AlgebraicClosure k)) = x.1 →
      ∃ e : (proEtaleStalk ℓ y.1 0).obj (derivedCarrier W.weilSheaf W.constructible) ≃ₗ[PadicAlgCl ℓ]
          (W.weilSheaf.stalk x).carrier,
        e.toLinearMap ∘ₗ (W.stalkOperator j Fj hFj y).hom =
          ((W.weilSheaf.stalk x).frobeniusEnd ^ (j / (X₀ ↘ Spec (.of k)).degreeOver x.1)) ∘ₗ
            e.toLinearMap

end WeilSheafData

/-- **The Weil sheaf of a lisse reduction system exists**, with the cohomological and the
stalkwise Frobenius compatibilities. Let `k` be a finite field, `X₀` separated of finite type over
`k`, `𝒪` a complete discrete valuation ring of characteristic zero with finite residue field of
characteristic `ℓ ≠ char k`, `K` its fraction field, `P` a presentation of `K` in `ℚ̄_ℓ` and `D`
comparison data over `k̄ = AlgebraicClosure k`. For every lisse reduction system `L` on `X₀` there
are data `WeilSheafData X₀ D L` satisfying (S′) and (S), and (C) when `X₀` is proper. -/
def LambdaAdicWeilSheafStatement : Prop :=
  ∀ (k : Type u) [Field k] [Finite k] (X₀ : Scheme.{u}) [X₀.Over (Spec (.of k))]
    [LocallyOfFiniteType (X₀ ↘ Spec (.of k))] [QuasiCompact (X₀ ↘ Spec (.of k))]
    [IsSeparated (X₀ ↘ Spec (.of k))]
    (𝒪 : Type u) [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪] [CharZero 𝒪]
    [IsAdicComplete (IsLocalRing.maximalIdeal 𝒪) 𝒪] [Finite (IsLocalRing.ResidueField 𝒪)]
    (K : Type u) [Field K] [Algebra 𝒪 K] [IsFractionRing 𝒪 K]
    (ℓ : ℕ) [Fact ℓ.Prime], ℓ = ringChar (IsLocalRing.ResidueField 𝒪) →
  ∀ [Fact (ringChar k ≠ ℓ)] [Fact (ringChar (AlgebraicClosure k)).Prime]
    [Fact (ringChar (AlgebraicClosure k) ≠ ℓ)] (P : CoefficientPresentation ℓ 𝒪 K)
    (D : ComparisonData.{u, wX, wY, wR} P (Ω := AlgebraicClosure k)) (L : LisseSystems 𝒪 X₀),
    ∃ W : WeilSheafData X₀ D L, W.StalkFrobenius ∧ W.ClosedPointStalkFrobenius ∧
      ∀ [IsProper (geometricFibre k X₀).base.hom]
        [HasDerivedCategory.{wX} (ModuleSheaf (geometricFibre k X₀).base.left 𝒪)]
        [HasDerivedCategory.{wR} (ModuleCat.{u} 𝒪)], W.CohomologyFrobenius

/-- **Transport of pointwise purity.** For data `W` satisfying (S), if the lisse reduction
system `L` is pointwise pure of weight `w` for the package's geometric fibre
(`IsPointwisePure` with `pr = p` and `s` the structure morphism of `X̄` over `k̄`), then the Weil
sheaf of `W` is punctually `ι`-pure of weight `w` for every `ι : ℚ̄_ℓ →+* ℂ`. -/
def PointwisePurityTransportStatement : Prop :=
  ∀ (k : Type u) [Field k] [Finite k] (X₀ : Scheme.{u}) [X₀.Over (Spec (.of k))]
    [LocallyOfFiniteType (X₀ ↘ Spec (.of k))] [QuasiCompact (X₀ ↘ Spec (.of k))]
    [IsSeparated (X₀ ↘ Spec (.of k))]
    (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)] [Fact (ringChar (AlgebraicClosure k)).Prime]
    [Fact (ringChar (AlgebraicClosure k) ≠ ℓ)]
    (𝒪 K : Type u) [CommRing 𝒪] [IsLocalRing 𝒪] [Field K] [Algebra 𝒪 K]
    (P : CoefficientPresentation ℓ 𝒪 K)
    (D : ComparisonData.{u, wX, wY, wR} P (Ω := AlgebraicClosure k)) (L : LisseSystems 𝒪 X₀)
    (W : WeilSheafData X₀ D L), W.ClosedPointStalkFrobenius →
  ∀ w : ℤ, IsPointwisePure (X₀ ↘ Spec (.of k)) (X₀ ↘ Spec (.of k)).geometricFiberProj
      (X₀ ↘ Spec (.of k)).geometricFiberToAlgebraicClosure L.obj K w →
    ∀ ι : PadicAlgCl ℓ →+* ℂ, W.weilSheaf.IsPunctuallyPureOfWeight ι (w : ℝ)

end Bridge

/-- **Pure eigenvalues are Weil numbers.** Let `q > 1` and `w ∈ ℤ`. An element `α` of `ℚ̄_ℓ`
whose image under every embedding `ι : ℚ̄_ℓ →+* ℂ` has absolute value `q ^ (w / 2)` is algebraic
over `ℚ`, and for every `j` and every `ι` the number `ι (α ^ j)` is a Weil number of weight `w`
for `q ^ j`: it is algebraic over `ℚ` and all its conjugates have absolute value
`(q ^ j) ^ (w / 2)`. -/
def PureEigenvalueWeilNumberStatement : Prop :=
  ∀ (ℓ : ℕ) [Fact ℓ.Prime] (q : ℕ), 1 < q → ∀ (w : ℤ) (α : PadicAlgCl ℓ),
    (∀ ι : PadicAlgCl ℓ →+* ℂ, ‖ι α‖ = (q : ℝ) ^ ((w : ℝ) / 2)) →
      IsAlgebraic ℚ α ∧ ∀ (j : ℕ) (ι : PadicAlgCl ℓ →+* ℂ), IsWeilNumber (q ^ j) w (ι (α ^ j))

/-- **Independence of the geometric fibre.** Let `(Ω, pr, s)` and `(Ω', pr', s')` be two
pullback squares of `X₀` along algebraic closures of `k`, `L` a system of sheaves of
`𝒪`-modules on `X₀`, `j > 0` and `Fj`, `Fj'` the lifts of the `j`-th Frobenius power. The
operators `frobeniusOperator` on `K ⊗ lim_n Hⁱ(X, S_n)` and `K ⊗ lim_n Hⁱ(X', S'_n)` are
conjugate by a `K`-linear isomorphism for every `i`. The local operators are conjugate at
corresponding fixed points: for every isomorphism `e : Spec Ω' ≅ Spec Ω` over `k` and every
isomorphism `g : X' ≅ X` of the two squares (`g ≫ pr = pr'`, `g ≫ s = s' ≫ e`), at every point
`y'` of `X'` fixed by `Fj'` and the point `y` of `X` fixed by `Fj` with `y' ≫ g = e ≫ y`. Where
these `K`-spaces are finite-dimensional, the characteristic polynomials of the conjugate
operators therefore agree. -/
def GeometricFibreIndependenceStatement : Prop :=
  ∀ (k : Type u) [Field k] [Finite k] (Ω Ω' : Type u) [Field Ω] [Algebra k Ω]
    [IsAlgClosure k Ω] [Field Ω'] [Algebra k Ω'] [IsAlgClosure k Ω']
    (X₀ X X' : Scheme.{u}) (f₀ : X₀ ⟶ Spec (.of k)) (pr : X ⟶ X₀) (s : X ⟶ Spec (.of Ω))
    (pr' : X' ⟶ X₀) (s' : X' ⟶ Spec (.of Ω')),
    IsPullback pr s f₀ (Spec.algebraMap k Ω) → IsPullback pr' s' f₀ (Spec.algebraMap k Ω') →
  ∀ (𝒪 : Type u) [CommRing 𝒪] (K : Type u) [Field K] [Algebra 𝒪 K]
    [HasDerivedCategory.{wX} (ModuleSheaf X 𝒪)] [HasDerivedCategory.{wY} (ModuleSheaf X' 𝒪)]
    [HasDerivedCategory.{wR} (ModuleCat.{u} 𝒪)]
    (L : ℕᵒᵖ ⥤ ModuleSheaf X₀ 𝒪) (j : ℕ), 0 < j →
  ∀ (Fj : X ⟶ X) (hFj : Fj ≫ pr = pr ≫ End.asHom (End.of f₀.modelFrobenius ^ j)),
    Fj ≫ s = s →
  ∀ (Fj' : X' ⟶ X') (hFj' : Fj' ≫ pr' = pr' ≫ End.asHom (End.of f₀.modelFrobenius ^ j)),
    Fj' ≫ s' = s' →
    let S := L ⋙ inverseImage pr 𝒪
    let φ : S ⋙ inverseImage Fj 𝒪 ⟶ S :=
      (Functor.associator L (inverseImage pr 𝒪) (inverseImage Fj 𝒪)).hom ≫
      Functor.whiskerLeft L (frobeniusCoefficient (𝒪 := 𝒪) f₀ pr Fj j hFj)
    let S' := L ⋙ inverseImage pr' 𝒪
    let φ' : S' ⋙ inverseImage Fj' 𝒪 ⟶ S' :=
      (Functor.associator L (inverseImage pr' 𝒪) (inverseImage Fj' 𝒪)).hom ≫
      Functor.whiskerLeft L (frobeniusCoefficient (𝒪 := 𝒪) f₀ pr' Fj' j hFj')
    (∀ i : ℕ, ∃ e : lambdaSpace K (S ⋙ cohomology X 𝒪 i) ≃ₗ[K]
        lambdaSpace K (S' ⋙ cohomology X' 𝒪 i),
      e.toLinearMap ∘ₗ (limMap (frobeniusOperator (S := S) i φ)).hom.baseChange K =
        (limMap (frobeniusOperator (S := S') i φ')).hom.baseChange K ∘ₗ e.toLinearMap) ∧
    ∀ (eΩ : Spec (.of Ω') ≅ Spec (.of Ω)),
      eΩ.hom ≫ Spec.algebraMap k Ω = Spec.algebraMap k Ω' →
    ∀ (g : X' ≅ X), g.hom ≫ pr = pr' → g.hom ≫ s = s' ≫ eΩ.hom →
    ∀ (y' : fixedPoints s' (𝟙 X') (𝟙 X') Fj') (y : fixedPoints s (𝟙 X) (𝟙 X) Fj),
      y'.1 ≫ g.hom = eΩ.hom ≫ y.1 →
    ∃ (e : lambdaSpace K (((S ⋙ inverseImage (𝟙 X) 𝒪) ⋙ inverseImage y.1 𝒪) ⋙
          sections (Spec (.of Ω)) 𝒪) ≃ₗ[K]
        lambdaSpace K (((S' ⋙ inverseImage (𝟙 X') 𝒪) ⋙ inverseImage y'.1 𝒪) ⋙
          sections (Spec (.of Ω')) 𝒪)),
      e.toLinearMap ∘ₗ
          (limMap (localOperator (S := S) φ (𝟙 (S ⋙ inverseImage (𝟙 X) 𝒪)) y.1 y.2.2)).hom.baseChange
            K =
        (limMap (localOperator (S := S') φ' (𝟙 (S' ⋙ inverseImage (𝟙 X') 𝒪)) y'.1
            y'.2.2)).hom.baseChange K ∘ₗ e.toLinearMap

end Langlands.Geometry.LambdaAdicWeilSheaf
