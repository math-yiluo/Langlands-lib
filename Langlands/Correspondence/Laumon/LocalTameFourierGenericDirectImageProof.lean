import Langlands.Correspondence.Laumon.ArithmeticKummerMultiplication
import Langlands.Correspondence.Laumon.CondensedDerivedPullbackComparisons
import Langlands.Correspondence.Laumon.GmKummerModel
import Langlands.Correspondence.Laumon.LocalTameFourierGenericChart
import WeilConjectures.AlgebraicGeometry.CondensedArtinSchreierPullback
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.OpenImmersionProjection

/-! # The generic direct image of the tame Fourier kernel -/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Functor CategoryTheory.Obj

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived
attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian

namespace Langlands.Henniart.Laumon

variable (k : Type u) [Field k]

local notation "Specₖ" => Spec (CommRingCat.of k)
local notation "η" => puncturedEnd k FourierEnd.dualInfinity
local notation "A" => tameInfinityGenericChart k
local notation "U" => tameInfinityGenericOpen k
local notation "V" => tameInfinityKernelOpen k
local notation "j" => Scheme.Opens.ι (U)
local notation "gU" => tameInfinityGenericOpenToKernel k
local notation "qU" => tameInfinityGenericOpenToLine k
local notation "m" => tameInfinityKernelToGm k
local notation "tEta" => (A ↘ η) ≫ puncturedEndToGm k FourierEnd.dualInfinity

private abbrev kernelReciprocal : Γ(V, ⊤) :=
  ↑(isUnit_tameInfinityKernelCoordinate k).unit⁻¹

private abbrev lineReciprocal : Γ(gmOpen k, ⊤) :=
  ↑(gmCoordinate_isUnit k).unit⁻¹

private theorem map_unit_inv_eq {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (a : Rˣ) (b : Sˣ) (h : f (a : R) = (b : S)) :
    f (↑a⁻¹ : R) = (↑b⁻¹ : S) := by
  have e : Units.map f.toMonoidHom a = b := Units.ext h
  exact congrArg (fun c : Sˣ ↦ (↑c⁻¹ : S)) e

private theorem kernelReciprocal_pullback :
    (gU).appTop (kernelReciprocal k) = (qU).appTop (lineReciprocal k) := by
  let a := (isUnit_tameInfinityKernelCoordinate k).unit
  let b := (gmCoordinate_isUnit k).unit
  let c := (gmCoordinate_isUnit (endField k)).unit
  have ha : (gU).appTop a.val = c.val := by
    dsimp only [a, c]
    rw [IsUnit.unit_spec, IsUnit.unit_spec]
    exact tameInfinityGenericOpenToKernel_appTop_product k
  have hb : (qU).appTop b.val = c.val := by
    dsimp only [b, c]
    rw [IsUnit.unit_spec, IsUnit.unit_spec]
    exact tameInfinityGenericOpenToLine_appTop_coordinate k
  exact (map_unit_inv_eq (gU).appTop.hom a c ha).trans
    (map_unit_inv_eq (qU).appTop.hom b c hb).symm

variable [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime]

local notation "Λ" => Profinite.padicAlgClRingObj ℓ

private abbrev kernelArtinSchreier (ψ : AddChar k (PadicAlgCl ℓ)) :=
  letI : (V).toScheme.Over Specₖ := ⟨tameInfinityKernelBase k⟩
  (DerivedCategory.singleFunctor _ 0).obj
    (condensedArtinSchreierSheafOf Λ k (V).toScheme
      (condensedFourierCharacter k ℓ ψ) (kernelReciprocal k))

private abbrev lineArtinSchreier (ψ : AddChar k (PadicAlgCl ℓ)) :=
  (DerivedCategory.singleFunctor _ 0).obj
    (condensedArtinSchreierSheafOf Λ k (fourierPuncturedLine k).left
      (condensedFourierCharacter k ℓ ψ) (lineReciprocal k))

private theorem nonempty_iso_genericArtinSchreier (ψ : AddChar k (PadicAlgCl ℓ)) :
    Nonempty (L((gU)^*⟦Λ⟧).obj (kernelArtinSchreier k ℓ ψ) ≅
      L((qU)^*⟦Λ⟧).obj (lineArtinSchreier k ℓ ψ)) := by
  let : (U).toScheme.Over Specₖ := ⟨tameInfinityGenericOpenBase k⟩
  let : (V).toScheme.Over Specₖ := ⟨tameInfinityKernelBase k⟩
  let : (fourierPuncturedLine k).left.Over Specₖ := ⟨(fourierPuncturedLine k).hom⟩
  let q : (U).toScheme ⟶ (fourierPuncturedLine k).left := qU
  have : (gU).IsOver Specₖ := ⟨tameInfinityGenericOpenToKernel_over k⟩
  have : q.IsOver Specₖ := ⟨tameInfinityGenericOpenToLine_over k⟩
  obtain ⟨eKernel⟩ := nonempty_iso_condensedArtinSchreierSheafOf_derivedPullback Λ k
    gU (condensedFourierCharacter k ℓ ψ) (kernelReciprocal k)
  obtain ⟨eLine⟩ := nonempty_iso_condensedArtinSchreierSheafOf_derivedPullback Λ k
    q (condensedFourierCharacter k ℓ ψ) (lineReciprocal k)
  have h : (gU).appTop (kernelReciprocal k) = q.appTop (lineReciprocal k) :=
    kernelReciprocal_pullback k
  rw [h] at eKernel
  exact ⟨eKernel ≪≫ eLine.symm⟩

variable (n : ℕ) [NeZero n] {ζ₀ : k} (hζ₀ : IsPrimitiveRoot ζ₀ n)

local notation "K₀[" c "]" =>
  Functor.obj (DerivedCategory.singleFunctor _ 0) (kummerLine k ℓ n hζ₀ c)

private theorem nonempty_iso_genericKummer (χ : AddChar (ZMod n) (PadicAlgCl ℓ)) :
    Nonempty (L((gU ≫ m)^*⟦Λ⟧).obj K₀[χ] ≅
      L((qU)^*⟦Λ⟧).obj K₀[χ] ⊗ L((j ≫ tEta)^*⟦Λ⟧).obj K₀[χ]) := by
  let B := Over.mk (tameInfinityGenericOpenBase k)
  let : ConnectedSpace B.left := gmOpen_connectedSpace (endField k)
  let f : B ⟶ fourierPuncturedLine k :=
    Over.homMk (gU ≫ m) (tameInfinityGenericKernelToGm_over k)
  let g : B ⟶ fourierPuncturedLine k :=
    Over.homMk qU (tameInfinityGenericOpenToLine_over k)
  let h : B ⟶ fourierPuncturedLine k :=
    Over.homMk (j ≫ tEta) (tameInfinityGenericOpenToEndGm_over k)
  let s : Spec (.of (AlgebraicClosure (endField k))) ⟶ B.left :=
    puncturedLineOne (endField k)
      (Spec.map (CommRingCat.ofHom (algebraMap (endField k) (AlgebraicClosure (endField k)))))
  exact nonempty_iso_pullback_kummerLine_mul k ℓ n hζ₀ f g h s
    (tameInfinityGenericOpenToKernel_appTop_coordinate k) χ

set_option maxHeartbeats 800000 in
private theorem nonempty_iso_tameInfinityGenericDirectImage
    (χ : AddChar (ZMod n) (PadicAlgCl ℓ)) (ψ : AddChar k (PadicAlgCl ℓ)) :
    Nonempty (tameInfinityGenericDirectImage k ℓ n hζ₀ χ ψ ≅
      tameInfinityGenericProduct k ℓ n hζ₀ χ ψ) := by
  let K := K₀[χ]
  let KSource := L((m)^*⟦Λ⟧).obj K
  let KEta := L((tEta)^*⟦Λ⟧).obj K
  let ASource := kernelArtinSchreier k ℓ ψ
  let ALine := lineArtinSchreier k ℓ ψ
  let J := D((j)_!open⟦Λ⟧)
  let pullSource := L((gU)^*⟦Λ⟧)
  let pullLine := L((qU)^*⟦Λ⟧)
  let pullOpen := L((j)^*⟦Λ⟧)
  let e := tameInfinityBlowUpGenericIso k
  let i := AffineSpace.map PUnit (puncturedEndToTrait k .dualInfinity)
  have eSource : tameInfinityGenericDirectImage k ℓ n hζ₀ χ ψ ≅
      J.obj (pullSource.obj (KSource ⊗ ASource)) := by
    change R((e.hom)_*⟦Λ⟧).obj
      (L((i)^*⟦Λ⟧).obj (D(((V).ι)_!open⟦Λ⟧).obj (KSource ⊗ ASource))) ≅ _
    exact (derivedLowerStarIsoInversePullback Λ e).app _ ≪≫
      (leftDerivedUpperStarComp Λ e.inv i).symm.app _ ≪≫
      (derivedOpenExtensionPullbackIso Λ (tameInfinityGenericOpenToKernel_isPullback k)).symm.app _
  have eTarget : J.obj (pullLine.obj (K ⊗ ALine)) ⊗ KEta ≅
      tameInfinityGenericProduct k ℓ n hζ₀ χ ψ := by
    change _ ≅ L((tameInfinityGenericToLine k)^*⟦Λ⟧).obj
      (D(((gmOpen k).ι)_!open⟦Λ⟧).obj (K ⊗ ALine)) ⊗ KEta
    exact tensorIso
      ((derivedOpenExtensionPullbackIso Λ (tameInfinityGenericOpenToLine_isPullback k)).app _)
      (Iso.refl KEta)
  obtain ⟨eAS⟩ := nonempty_iso_genericArtinSchreier k ℓ ψ
  obtain ⟨eKummer⟩ := nonempty_iso_genericKummer k ℓ n hζ₀ χ
  have eK : pullSource.obj KSource ≅ pullLine.obj K ⊗ pullOpen.obj KEta :=
    (leftDerivedUpperStarComp Λ gU m).symm.app K ≪≫ eKummer ≪≫
      tensorIso (Iso.refl _) ((leftDerivedUpperStarComp Λ j tEta).app K)
  have eOpen : pullSource.obj (KSource ⊗ ASource) ≅
      pullLine.obj (K ⊗ ALine) ⊗ pullOpen.obj KEta :=
    (Functor.Monoidal.μIso pullSource KSource ASource).symm ≪≫ tensorIso eK eAS ≪≫
      α_ _ _ _ ≪≫ tensorIso (Iso.refl _) (β_ _ _) ≪≫ (α_ _ _ _).symm ≪≫
      tensorIso (Functor.Monoidal.μIso pullLine K ALine) (Iso.refl _)
  exact ⟨eSource ≪≫ J.mapIso eOpen ≪≫
    asIso (((openImmersionProjectionComparison' Λ j).app (pullLine.obj (K ⊗ ALine))).app KEta) ≪≫
    eTarget⟩

/-- Laumon's arithmetic generic direct-image formula on the infinity chart. -/
theorem tameFourierGenericDirectImage : TameFourierGenericDirectImageStatement.{u} := by
  intro k _ _ ℓ _ _ n _ ζ₀ hζ₀ χ ψ _ _
  exact nonempty_iso_tameInfinityGenericDirectImage k ℓ n hζ₀ χ ψ

end Langlands.Henniart.Laumon
