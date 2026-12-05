import Langlands.Correspondence.Laumon.FourierOriginCyclesInputs
import Langlands.Correspondence.Laumon.InversionTargetEndRestriction
import Langlands.Correspondence.Laumon.LocalFourierLeftCompositionReduction
import Langlands.Correspondence.Laumon.FourierZeroExtensionReductionProof
import Langlands.Correspondence.Laumon.ZeroExtensionPerverseProof
import Langlands.Correspondence.Laumon.LocalFourierGlobalMonodromyInputs
import Langlands.Correspondence.Laumon.OpenOverProperties

/-!
# Reduction of the vanishing cycles at the origin of `𝓕ψ(j_!F[1])`

This module proves `fourierZeroExtendedShiftOriginCyclesReduction`: the natural form of Laumon's
(2.3.2) and Proposition (2.3.2.1) (iii) at the origin (`FourierOriginVanishingCyclesStatement`)
and the natural stalk form of Lemme (2.4.2.1) (ii) (`LocalFourierInfinityZeroNaturalStalkStatement`)
imply `FourierZeroExtendedShiftOriginCyclesStatement`.

The only new ingredient is a natural representative at `∞` of the shifted extension by zero:
for the lisse sheaf `F` on `𝔾_m`, `(j_!F[1])|η_e ≅ (F|η_e)[1]`, naturally in `F`
(`gmZeroExtendedShiftEndIso`).
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry Pretriangulated
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Functor CategoryTheory.Obj

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived

namespace Langlands.Henniart.Laumon

section EndRestriction

variable (k : Type u) [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
  (e : FourierEnd)

local notation "Λ" => Profinite.padicAlgClRingObj ℓ

omit [Fintype k] [Fact (ringChar k ≠ ℓ)] in
private local instance : LocallyOfFiniteType (openOver (fourierLine k) (gmOpen k)).hom :=
  openOver_locallyOfFiniteType (fourierLine k) (gmOpen k)

omit [Fintype k] [Fact (ringChar k ≠ ℓ)] in
private local instance : QuasiCompact (openOver (fourierLine k) (gmOpen k)).hom :=
  openOver_quasiCompact (fourierLine k) (gmOpen k)

omit [Fintype k] [Fact (ringChar k ≠ ℓ)] in
private local instance : IsSeparated (openOver (fourierLine k) (gmOpen k)).hom :=
  openOver_isSeparated (fourierLine k) (gmOpen k)

omit [Fintype k] [Fact (ringChar k ≠ ℓ)] in
private local instance : CompactSpace (openOver (fourierLine k) (gmOpen k)).left :=
  openOver_compactSpace (fourierLine k) (gmOpen k)

omit [Fintype k] [Fact (ringChar k ≠ ℓ)] in
private local instance : QuasiSeparatedSpace (openOver (fourierLine k) (gmOpen k)).left :=
  openOver_quasiSeparatedSpace (fourierLine k) (gmOpen k)

/-- `L b^*` of a lisse sheaf on `𝔾_m` placed in degree `0` is the pulled-back lisse sheaf in
degree `0`, for `b = puncturedEndToGm k e`, naturally. -/
def gmLisseComplexEndPullbackIso :
    lisseComplexFunctor ℓ (openOver (fourierLine k) (gmOpen k)).left ⋙ (boundedConstructible _).ι ⋙
        L((puncturedEndToGm k e)^*⟦Λ⟧) ≅
      gmEndRestriction k ℓ e ⋙ lisseComplexFunctor ℓ (puncturedEnd k e) ⋙
        (boundedConstructible _).ι :=
  Functor.isoWhiskerLeft
      ((adicLisseSheaf ℓ (gmOpen k)).ι ⋙ (adicSheafEquivCondensedMod ℓ (gmOpen k)).functor)
      (Functor.isoWhiskerLeft (DerivedCategory.singleFunctor _ 0)
          (leftDerivedUpperStarIsoMapDerivedCategory Λ (puncturedEndToGm k e)) ≪≫
        ((puncturedEndToGm k e)^*⟦Λ⟧).mapDerivedCategorySingleFunctor 0) ≪≫
    Functor.isoWhiskerLeft (adicLisseSheaf ℓ (gmOpen k)).ι
      (Functor.isoWhiskerRight (adicUpperStarCompCondensedModIso ℓ (puncturedEndToGm k e)).symm
        (DerivedCategory.singleFunctor _ 0))

/-- `L j^*(j_!F) ≅ F` for the open immersion `j` of `𝔾_m` into the line, on the underlying
complexes, naturally in the lisse sheaf `F` on `𝔾_m`. -/
def gmZeroExtensionRestrictionIso :
    gmZeroExtensionFunctor k ℓ ⋙ (boundedConstructible _).ι ⋙
        L(((openOverHom (fourierLine k) (gmOpen k)).left)^*⟦Λ⟧) ≅
      lisseComplexFunctor ℓ (openOver (fourierLine k) (gmOpen k)).left ⋙
        (boundedConstructible _).ι :=
  Functor.isoWhiskerLeft (gmZeroExtensionFunctor k ℓ)
      (boundedConstructibleUpperStarCompatibility Λ ℓ (openOverHom (fourierLine k) (gmOpen k))).symm ≪≫
    Functor.isoWhiskerRight
      (Functor.isoWhiskerLeft (lisseComplexFunctor ℓ (openOver (fourierLine k) (gmOpen k)).left)
          (gmZeroExtensionUnitIso k ℓ).symm ≪≫ Functor.rightUnitor _)
      (boundedConstructible _).ι

/-- The restriction of `j_!F` to the punctured trait `η_e` is `F|η_e` placed in degree `0`,
naturally in the lisse sheaf `F` on `𝔾_m`. -/
def gmZeroExtendedEndIso :
    gmZeroExtensionFunctor k ℓ ⋙ (boundedConstructible _).ι ⋙ L((puncturedEndToLine k e)^*⟦Λ⟧) ≅
      gmEndRestriction k ℓ e ⋙ lisseComplexFunctor ℓ (puncturedEnd k e) ⋙
        (boundedConstructible _).ι :=
  Functor.isoWhiskerLeft (gmZeroExtensionFunctor k ℓ ⋙ (boundedConstructible _).ι)
      (leftDerivedUpperStarCompOfEq Λ (puncturedEndToGm_comp_ι k e)) ≪≫
    Functor.isoWhiskerRight (gmZeroExtensionRestrictionIso k ℓ) L((puncturedEndToGm k e)^*⟦Λ⟧) ≪≫
    gmLisseComplexEndPullbackIso k ℓ e

/-- **The restriction of `j_!F[1]` to a punctured end**: `(j_!F[1])|η_e ≅ (F|η_e)[1]`, naturally
in the lisse sheaf `F` on `𝔾_m`. -/
def gmZeroExtendedShiftEndIso :
    (gmZeroExtensionFunctor k ℓ ⋙ shiftFunctor _ (1 : ℤ)) ⋙ (boundedConstructible _).ι ⋙
        L((puncturedEndToLine k e)^*⟦Λ⟧) ≅
      gmEndRestriction k ℓ e ⋙ lisseComplexFunctor ℓ (puncturedEnd k e) ⋙
        (boundedConstructible _).ι ⋙ shiftFunctor _ (1 : ℤ) :=
  Functor.isoWhiskerLeft (gmZeroExtensionFunctor k ℓ)
      (((boundedConstructible _).ι ⋙ L((puncturedEndToLine k e)^*⟦Λ⟧)).commShiftIso (1 : ℤ)) ≪≫
    Functor.isoWhiskerRight (gmZeroExtendedEndIso k ℓ e) (shiftFunctor _ (1 : ℤ))

/-- The representative `(j_!F[1])|η_∞ ≅ (F|η_∞)[1]` of the restriction of `F` to the punctured
trait at `∞` in the perverse normalization. -/
def gmZeroExtendedShiftInfinityRepresentative (F : LisseSheaf ℓ (gmOpen k)) :
    LocalFourierRepresentative ℓ
      ((gmZeroExtensionFunctor k ℓ ⋙ shiftFunctor _ (1 : ℤ)).obj F)
      ((gmEndRestriction k ℓ .dualInfinity).obj F) .infinityZero :=
  (gmZeroExtendedShiftEndIso k ℓ .dualInfinity).app F

/-- The representatives `gmZeroExtendedShiftInfinityRepresentative` are natural: for `g : F ⟶ F'`
the restriction of `j_!g[1]` to `η_∞` corresponds to `(g|η_∞)[1]`. This is the compatibility
condition in the naturality clause of `LocalFourierInfinityZeroNaturalStalkStatement`. -/
theorem gmZeroExtendedShiftInfinityRepresentative_naturality {F F' : LisseSheaf ℓ (gmOpen k)}
    (g : F ⟶ F') :
    L((puncturedEndToLine k .infinity)^*⟦Λ⟧).map
        ((boundedConstructible _).ι.map ((gmZeroExtensionFunctor k ℓ ⋙ shiftFunctor _ (1 : ℤ)).map g)) ≫
        (show _ ≅ _ from gmZeroExtendedShiftInfinityRepresentative k ℓ F').hom =
      (show _ ≅ _ from gmZeroExtendedShiftInfinityRepresentative k ℓ F).hom ≫
        (shiftFunctor _ (1 : ℤ)).map
          (localFourierLisseInputMap ℓ (e := .infinity) ((gmEndRestriction k ℓ .dualInfinity).map g)) :=
  (gmZeroExtendedShiftEndIso k ℓ .dualInfinity).hom.naturality g

end EndRestriction

section Lift

universe v w

/-- **A lift of `F^(∞,0')` from the stalk at `(∞, 0')`.** Let `K` be a functor to bounded
constructible complexes on the line with a natural representative `K|η_∞ ≅ I[1]` of a functor `I`
to lisse sheaves on `η_∞`, and `V` a functor to lisse sheaves on `η₀` whose monodromy is
identified, equivariantly for a system `S` on the finite chart and naturally, with the stalk
`R⁻¹Φ(B_K[1])_{(∞, s̄)}`. By `LocalFourierInfinityZeroNaturalStalkStatement`, `V` lifts
`F^(∞,0')` on the inputs `I`, for every local system `T`. -/
theorem isLocalFourierLisseLift_of_finiteFourierOriginStalk
    (hB : LocalFourierInfinityZeroNaturalStalkStatement.{u})
    {k : Type u} [Field k] [Fintype k] {ℓ : ℕ} [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
    {ψ : AddChar k (PadicAlgCl ℓ)}
    {S : VanishingCyclesMaps (endStrictRingHom k) (finiteFourierOriginChart k)} (hS : S.IsSystem)
    (T : LocalFourierSystem k) {C : Type v} [Category.{w} C]
    (K : C ⥤ Dᵇc((fourierLine k).left)⟦Profinite.padicAlgClRingObj ℓ⟧)
    (I : C ⥤ LocalFourierEndLisse k ℓ .dualInfinity) (V : C ⥤ LocalFourierEndLisse k ℓ .zero)
    (R : ∀ X, LocalFourierRepresentative ℓ (K.obj X) (I.obj X) .infinityZero)
    (hR : ∀ {X Y : C} (g : X ⟶ Y),
      L((puncturedEndToLine k .infinity)^*⟦Profinite.padicAlgClRingObj ℓ⟧).map
          ((boundedConstructible _).ι.map (K.map g)) ≫ (show _ ≅ _ from R Y).hom =
        (show _ ≅ _ from R X).hom ≫ (shiftFunctor _ (1 : ℤ)).map
          (localFourierLisseInputMap ℓ (e := .infinity) (I.map g)))
    (θ : ∀ X : C,
      (fieldMonodromyRepresentation ℓ (endField k) (endGenericClosure k) (V.obj X)) ≃ₗ[PadicAlgCl ℓ]
        (localFourierStalkScalars ℓ).obj (finiteFourierOriginStalk ℓ ψ (K.obj X)))
    (hθ : ∀ X : C, IsLocalFourierStalkIdentification ℓ
      (finiteFourierOriginStalkAction ℓ ψ S (K.obj X))
      (fieldMonodromyRepresentation ℓ (endField k) (endGenericClosure k) (V.obj X)) (θ X))
    (hθnat : ∀ (X Y : C) (g : X ⟶ Y) x,
      θ Y (lisseStalkMap ℓ (endField k) (endGenericClosure k) (V.map g) x) =
        ((localFourierStalkScalars ℓ).map
          (finiteFourierOriginStalkMap ℓ ψ S (K.map g))).hom (θ X x)) :
    IsLocalFourierLisseLift ℓ ψ .infinityZero T I V := by
  obtain ⟨d, hdact, hdnat⟩ := hB k ℓ ψ S T hS
  refine ⟨fun X => θ X ≪≫ₗ
      ((localFourierStalkScalars ℓ).mapIso (d _ _ (R X))).toLinearEquiv, fun X => ?_,
      fun X Y g x => ?_⟩
  · exact (hθ X).trans_iso ℓ (d _ _ (R X)) (fun σ => hdact _ _ (R X) σ)
  · have h1 := congrArg ((localFourierStalkScalars ℓ).map (d _ _ (R Y)).hom).hom
      (hθnat X Y g x)
    have h2 := congrArg (fun f => ((localFourierStalkScalars ℓ).map f).hom (θ X x))
      (hdnat _ _ _ _ (R X) (R Y) _ _ (hR g))
    simp only [Functor.map_comp, ModuleCat.hom_comp, LinearMap.comp_apply] at h2
    exact h1.trans h2

end Lift

/-- **Reduction of the vanishing cycles at the origin of `𝓕ψ(j_!F[1])`**: the natural form of
(2.3.2) and Proposition (2.3.2.1) (iii) at the origin and the natural stalk form of Lemme
(2.4.2.1) (ii) imply `FourierZeroExtendedShiftOriginCyclesStatement`. -/
theorem fourierZeroExtendedShiftOriginCyclesReduction :
    FourierZeroExtendedShiftOriginCyclesReduction.{u} := by
  intro hA hB k _ _ ℓ _ _ ψ hψ T
  obtain ⟨S, hS, hA'⟩ := hA k ℓ ψ hψ
  have hK := hA' (LisseSheaf ℓ (gmOpen k)) (gmZeroExtensionFunctor k ℓ ⋙ shiftFunctor _ (1 : ℤ))
    (fun F => isCurvePerverse_zeroExtendedShift k ℓ zeroExtensionPerverse F)
  obtain ⟨V, q, θ, htri, hθ, hθnat⟩ := hK
  have hlift := isLocalFourierLisseLift_of_finiteFourierOriginStalk hB hS T
    (gmZeroExtensionFunctor k ℓ ⋙ shiftFunctor _ (1 : ℤ)) (gmEndRestriction k ℓ .dualInfinity) V
    (gmZeroExtendedShiftInfinityRepresentative k ℓ)
    (fun g => gmZeroExtendedShiftInfinityRepresentative_naturality k ℓ g) θ hθ hθnat
  exact ⟨V, q, hlift, htri⟩

end Langlands.Henniart.Laumon
