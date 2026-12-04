import Langlands.Correspondence.Laumon.FiniteFourierChartAcyclicityReduction
import Langlands.Correspondence.Laumon.TameInfinityGeometricCoordinates
import Langlands.Correspondence.Laumon.TameInfinitySourceInput
import WeilConjectures.AlgebraicGeometry.CondensedArtinSchreierPullback

/-!
# Comparison of the kernels on the geometric generic overlap

On the geometric generic fibre of the punctured tame chart, the two zero extensions restrict
to the same tensor product. The inverses of the restriction units identify each extension with
its input there. The coordinate identities match the Kummer and Artin–Schreier factors.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.ArtinSchreierTrace AlgebraicGeometry.ProEtale
open AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Functor CategoryTheory.Obj

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived
attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian

namespace Langlands.Henniart.Laumon

variable (k : Type u) [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
  (n : ℕ) [NeZero n] {ζ₀ : k} (hζ₀ : IsPrimitiveRoot ζ₀ n)
  (χ : AddChar (ZMod n) (PadicAlgCl ℓ)) (ψ : AddChar k (PadicAlgCl ℓ))

local notation "Λ" => Profinite.padicAlgClRingObj ℓ
local notation "p" => tameInfinityProjection k
local notation "p∞" => infiniteFourierProjection k
local notation "b∞" => infiniteFourierTargetTrait k
local notation "rι" => endStrictRingHom k
local notation "j₁" => Compactification.i (fourierProjectionCompactification k)
local notation "j₂" => Over.Hom.left (fourierCompletionChart k)
local notation "jT" => Scheme.Opens.ι (tameInfinityKernelOpen k)
local notation "v" => Scheme.Opens.ι (tameInfinityPuncturedOpen k)
local notation "v∞" => v ≫ tameInfinityToInfiniteChart k
local notation "Z" => traitNearbyGeneric rι (v ≫ p)
local notation "b" => tameInfinityPuncturedGeometricToOpen k
local notation "a" => tameInfinityPuncturedGeometricToPlane k
local notation "c" => tameInfinityPuncturedGeometricToKernelOpen k
local notation "d" => b ≫ tameInfinityPuncturedToGm k
local notation "K" => tameInfinitySourceInput k ℓ n hζ₀ χ
local notation "KT" => tameInfinityKernel k ℓ n hζ₀ χ ψ
local notation "bP" => tameInfinityKernelArtinSchreierFunction k
local notation "Kχ" => CategoryTheory.Functor.obj (DerivedCategory.singleFunctor _ 0)
  (kummerLine k ℓ n hζ₀ χ)
local notation "D[" Y "]" => DerivedCategory
  (Mod (Sheaf (Scheme.ProEt.topology Y) Ab) (condensedRingObj Λ Y))

private def pullbackAlongExtensionLiftIso
    {P U V : Scheme.{u}} (j : U ⟶ V) [IsOpenImmersion j]
    (f : P ⟶ U) (C : D[U]) {g : P ⟶ V} (hg : f ≫ j = g) :
    L((g)^*⟦Λ⟧).obj (D((j)_!open⟦Λ⟧).obj C) ≅ L((f)^*⟦Λ⟧).obj C :=
  (leftDerivedUpperStarCompOfEq Λ hg).app _ ≪≫
    L((f)^*⟦Λ⟧).mapIso
      (asIso ((derivedOpenImmersionLowerShriekLeftDerivedUpperStarAdjunction' Λ j).unit.app C)).symm

private def extendedFourierKernelOnPlaneIso
    (B : Dᵇc((fourierLine k).left)⟦Λ⟧) :
    L((j₁ ≫ j₂)^*⟦Λ⟧).obj ((extendedFourierKernel k ℓ ψ).obj B).obj ≅
      L(((fourierFirstProjection k).left)^*⟦Λ⟧).obj B.obj ⊗
        (arithmeticFourierKernel k ℓ ψ).obj := by
  let E := (fourierKernelZeroExtension k ℓ ψ).obj B
  let O := fourierCompletionChart k
  let B' := (extendedFourierKernel k ℓ ψ).obj B
  exact (leftDerivedUpperStarComp Λ j₁ j₂).app B'.obj ≪≫
    L((j₁)^*⟦Λ⟧).mapIso
      (((boundedConstructibleUpperStarCompatibility Λ ℓ O).app B').symm ≪≫
        (boundedConstructible _).ι.mapIso (asIso
          ((boundedConstructibleOpenImmersionLowerShriekUpperStarAdjunction Λ ℓ O).unit.app
            E)).symm) ≪≫
    finiteFourierKernelRestrictionIso ℓ ψ B

private def geometricKummerFactorIso :
    L((a)^*⟦Λ⟧).obj (L(((fourierFirstProjection k).left)^*⟦Λ⟧).obj (K).obj) ≅
      L((c)^*⟦Λ⟧).obj (L((tameInfinityKernelOpenToGm k)^*⟦Λ⟧).obj Kχ) :=
  ((leftDerivedUpperStarComp Λ a (fourierFirstProjection k).left).app (K).obj).symm ≪≫
    (leftDerivedUpperStarCompOfEq Λ (tameInfinityPuncturedGeometricToPlane_fst k).symm).app
      (K).obj ≪≫
    L((d)^*⟦Λ⟧).mapIso (tameInfinitySourceInputRestrictionIso k ℓ n hζ₀ χ) ≪≫
    ((leftDerivedUpperStarComp Λ d (gmCoordinateInversion k)).app Kχ).symm ≪≫
    (leftDerivedUpperStarCompOfEq Λ (tameInfinityPuncturedGeometricToKernelOpen_comp_gm k)).app Kχ

private abbrev geometricConstantMap : Z ⟶ Spec (.of k) := (b ≫ v) ≫ p ≫ endTraitBase k

private abbrev kernelOpenConstantMap : (tameInfinityKernelOpen k).toScheme ⟶ Spec (.of k) :=
  jT ≫ p ≫ endTraitBase k

local notation "lψ" => condensedFourierCharacter k ℓ ψ

/-- Two functions with equal pullbacks along `f₁` and `g₁` have isomorphic pulled-back
Artin–Schreier sheaves. -/
private theorem nonempty_derivedPullback_artinSchreier_iso_of_eq
    (R₁ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj R₁] [IsCommMonObj R₁]
    {X₁ Y₁ W₁ : Scheme.{u}} [X₁.Over (Spec (.of k))] [Y₁.Over (Spec (.of k))]
    [W₁.Over (Spec (.of k))] (f₁ : X₁ ⟶ Y₁) [f₁.IsOver (Spec (.of k))] (g₁ : X₁ ⟶ W₁)
    [g₁.IsOver (Spec (.of k))] (ψ₁ : AddChar k (MonObj.Γ R₁)) (s₁ : Γ(Y₁, ⊤)) (s₂ : Γ(W₁, ⊤))
    (h₁ : f₁.appTop s₁ = g₁.appTop s₂) :
    Nonempty (L((f₁)^*⟦R₁⟧).obj ((DerivedCategory.singleFunctor _ 0).obj
        (condensedArtinSchreierSheafOf R₁ k Y₁ ψ₁ s₁)) ≅
      L((g₁)^*⟦R₁⟧).obj ((DerivedCategory.singleFunctor _ 0).obj
        (condensedArtinSchreierSheafOf R₁ k W₁ ψ₁ s₂))) := by
  obtain ⟨e₁⟩ := nonempty_iso_condensedArtinSchreierSheafOf_derivedPullback R₁ k f₁ ψ₁ s₁
  obtain ⟨e₂⟩ := nonempty_iso_condensedArtinSchreierSheafOf_derivedPullback R₁ k g₁ ψ₁ s₂
  rw [h₁] at e₁
  exact ⟨e₁ ≪≫ e₂.symm⟩

set_option maxHeartbeats 1600000 in
private theorem nonempty_geometricArtinSchreierFactorIso (hψ : ψ ≠ 1) :
    letI : (tameInfinityKernelOpen k).toScheme.Over (Spec (.of k)) := ⟨kernelOpenConstantMap k⟩
    Nonempty (L((a)^*⟦Λ⟧).obj (arithmeticFourierKernel k ℓ ψ).obj ≅
      L((c)^*⟦Λ⟧).obj ((DerivedCategory.singleFunctor _ 0).obj
        (condensedArtinSchreierSheafOf Λ k (tameInfinityKernelOpen k).toScheme lψ bP))) := by
  let iT : (tameInfinityKernelOpen k).toScheme.Over (Spec (.of k)) := ⟨kernelOpenConstantMap k⟩
  let iZ : (Z).Over (Spec (.of k)) := ⟨geometricConstantMap k⟩
  let iP : (fourierPlane k).left.Over (Spec (.of k)) := ⟨(fourierPlane k).hom⟩
  have : (c).IsOver (Spec (.of k)) := ⟨tameInfinityPuncturedGeometricToKernelOpen_over k⟩
  have : (a).IsOver (Spec (.of k)) := ⟨tameInfinityPuncturedGeometricToPlane_over k⟩
  obtain ⟨e⟩ := nonempty_arithmeticFourierKernel_iso (k := k) (ℓ := ℓ) hψ
  obtain ⟨e'⟩ := nonempty_derivedPullback_artinSchreier_iso_of_eq k Λ a c lψ (planePairing k) bP
    (tameInfinityPuncturedGeometric_pairing k)
  let e₀ : (arithmeticFourierKernel k ℓ ψ).obj ≅
      (bcArtinSchreier ℓ (fourierPlane k) hψ (planePairing k)).obj :=
    (boundedConstructible _).ι.mapIso e
  let e₁ : (arithmeticFourierKernel k ℓ ψ).obj ≅ (DerivedCategory.singleFunctor _ 0).obj
      (condensedArtinSchreierSheafOf Λ k (fourierPlane k).left lψ (planePairing k)) := e₀
  exact ⟨L((a)^*⟦Λ⟧).mapIso e₁ ≪≫ e'⟩

private theorem nonempty_geometricKernelIso (hψ : ψ ≠ 1) :
    Nonempty (L(((b ≫ v∞) ≫ pullback.fst p∞ b∞)^*⟦Λ⟧).obj
      ((extendedFourierKernel k ℓ ψ).obj K).obj ≅ L((b ≫ v)^*⟦Λ⟧).obj KT) := by
  let : (tameInfinityKernelOpen k).toScheme.Over (Spec (.of k)) := ⟨kernelOpenConstantMap k⟩
  let P := L(((fourierFirstProjection k).left)^*⟦Λ⟧).obj (K).obj
  let Q := (arithmeticFourierKernel k ℓ ψ).obj
  let KT' := L((tameInfinityKernelOpenToGm k)^*⟦Λ⟧).obj Kχ
  let LT' := (DerivedCategory.singleFunctor _ 0).obj
    (condensedArtinSchreierSheafOf Λ k (tameInfinityKernelOpen k).toScheme lψ bP)
  obtain ⟨e⟩ := nonempty_geometricArtinSchreierFactorIso k ℓ ψ hψ
  exact ⟨(leftDerivedUpperStarCompOfEq Λ (tameInfinityPuncturedGeometricToPlane_comp k)).app _ ≪≫
    L((a)^*⟦Λ⟧).mapIso (extendedFourierKernelOnPlaneIso k ℓ ψ K) ≪≫
    ((leftDerivedUpperStarTensorIso Λ a).app P).app Q ≪≫
    tensorIso (geometricKummerFactorIso k ℓ n hζ₀ χ) e ≪≫
    (((leftDerivedUpperStarTensorIso Λ c).app KT').app LT').symm ≪≫
    (pullbackAlongExtensionLiftIso ℓ jT c (KT' ⊗ LT')
      (tameInfinityPuncturedGeometricToKernelOpen_comp k)).symm⟩

/-- A composite of two functors, the composite commuting with shifts, carries the shift of an
object to the shift of any isomorphic copy of its image. -/
private theorem nonempty_comp_shift_iso {C₁ C₂ C₃ : Type*} [Category C₁] [Category C₂]
    [Category C₃] [HasShift C₁ ℤ] [HasShift C₃ ℤ] (G₁ : C₂ ⥤ C₃) (H₁ : C₁ ⥤ C₂) (F₁ : C₁ ⥤ C₃)
    [F₁.CommShift ℤ] (α₁ : F₁ ≅ H₁ ⋙ G₁) (X₁ : C₁) (Y₁ : C₃) (e₁ : F₁.obj X₁ ≅ Y₁) :
    Nonempty (G₁.obj (H₁.obj ((shiftFunctor C₁ (1 : ℤ)).obj X₁)) ≅
      (shiftFunctor C₃ (1 : ℤ)).obj Y₁) :=
  ⟨(α₁.app _).symm ≪≫ (F₁.commShiftIso (1 : ℤ)).app X₁ ≪≫ (shiftFunctor C₃ (1 : ℤ)).mapIso e₁⟩

set_option maxHeartbeats 1600000 in
/-- The shifted infinity kernel and the tame kernel shifted by one agree on the geometric
generic fibre of the punctured tame chart. -/
theorem nonempty_tameInfinityPuncturedGeometricKernelIso (hψ : ψ ≠ 1) :
    Nonempty (L((b ≫ v∞)^*⟦Λ⟧).obj (infiniteFourierChartKernel ℓ ψ K) ≅
      (shiftFunctor _ (1 : ℤ)).obj (L((b ≫ v)^*⟦Λ⟧).obj KT)) := by
  obtain ⟨e⟩ := nonempty_geometricKernelIso k ℓ n hζ₀ χ ψ hψ
  exact nonempty_comp_shift_iso (L((b ≫ v∞)^*⟦Λ⟧)) (L((pullback.fst p∞ b∞)^*⟦Λ⟧))
    (L(((b ≫ v∞) ≫ pullback.fst p∞ b∞)^*⟦Λ⟧))
    (leftDerivedUpperStarComp Λ (b ≫ v∞) (pullback.fst p∞ b∞))
    ((extendedFourierKernel k ℓ ψ).obj K).obj _ e

end Langlands.Henniart.Laumon
