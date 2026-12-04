import Langlands.Correspondence.Laumon.LocalFourierInfinityZeroGeometry
import Langlands.Correspondence.Laumon.DerivedOpenExtensionPullback

/-!
# Restriction of the infinity-to-zero Fourier kernel

On the `(∞,0')` chart, the shifted global Fourier kernel of a perverse
representative of `V` pulls back to the local kernel of `V`, shifted by `[2]`.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry MonoidalCategory
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Functor CategoryTheory.Obj

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived
attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian

namespace Langlands.Henniart.Laumon

variable {k : Type u} [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]

set_option quotPrecheck false

local notation "Λ" => Profinite.padicAlgClRingObj ℓ
local notation "p" => finiteFourierProjection k
local notation "b" => finiteFourierTargetTrait k k (0 : k)
local notation "j" => (fourierProjectionCompactification k).i
local notation "φ" => LocalFourierPhase.infinityZero
local notation "g" => localFourierGlobalChartMap k φ
local notation "j₀" => LocalFourierPhase.inclusion k φ
local notation "q" => LocalFourierPhase.planeMap k φ
local notation "r" => pullback.snd (localFourierSource k) (puncturedEndToTrait k .infinity)
local notation "ηι" => puncturedEndToTrait k .infinity

set_option maxHeartbeats 300000 in
/-- The extension by zero and the shifted global kernel restrict to the corresponding
local operations, with the representative normalized by `[1]`. -/
def localFourierInfinityZeroKernelIso (ψ : AddChar k (PadicAlgCl ℓ))
    (K : Dᵇc((fourierLine k).left)⟦Λ⟧)
    {V : ProEtale.LisseSheaf ℓ (puncturedEnd k .infinity)}
    (e : LocalFourierRepresentative ℓ K V φ) :
    L((g)^*⟦Λ⟧).obj (finiteFourierChartKernel ℓ ψ (0 : k) K) ≅
      (shiftFunctor _ (2 : ℤ)).obj ((localFourierKernel ℓ ψ φ).obj (localFourierInput ℓ V)) := by
  let C := localFourierInput ℓ V
  let B := ((fourierKernelZeroExtension k ℓ ψ).obj K).obj
  let W := (arithmeticFourierKernel k ℓ ψ).obj
  let W' := L((q)^*⟦Λ⟧).obj W
  let M := L((r)^*⟦Λ⟧).obj C ⊗ W'
  let M' := D((j₀)_!open⟦Λ⟧).obj M
  let S := L((affinePlane.fst k)^*⟦Λ⟧).obj K.obj
  let m := g ≫ pullback.fst p b
  haveI : QuasiCompact j₀ := by
    change QuasiCompact (pullback.fst (localFourierSource k) ηι)
    have : QuasiCompact ηι := by
      change QuasiCompact (Spec.map (CommRingCat.ofHom (endRing k).subtype))
      infer_instance
    infer_instance
  let : (tensorRight W').CommShift ℤ := DerivedCategory.commShiftTensorRight _ W'
  let eOpen : L((q)^*⟦Λ⟧).obj (S ⊗ W) ≅ M⟦(1 : ℤ)⟧ :=
    (Functor.Monoidal.μIso L((q)^*⟦Λ⟧) S W).symm ≪≫
      whiskerRightIso
        ((leftDerivedUpperStarComp Λ q (affinePlane.fst k)).symm.app K.obj ≪≫
          (leftDerivedUpperStarCompOfEq Λ
            (localFourierInfinityZeroPlaneMap_fst k).symm).app K.obj ≪≫
          L((r)^*⟦Λ⟧).mapIso e ≪≫ (L((r)^*⟦Λ⟧).commShiftIso (1 : ℤ)).app C) W' ≪≫
      ((tensorRight W').commShiftIso (1 : ℤ)).app _
  let eExtend : L((m)^*⟦Λ⟧).obj B ≅ M'⟦(1 : ℤ)⟧ :=
    derivedOpenExtensionPullbackIso Λ (isPullback_localFourierInfinityZeroPlaneMap k) (S ⊗ W) ≪≫
      D((j₀)_!open⟦Λ⟧).mapIso eOpen ≪≫ (D((j₀)_!open⟦Λ⟧).commShiftIso (1 : ℤ)).app M
  have hu : j₀ ≫ localFourierSource k = r ≫ ηι := pullback.condition
  let adj := derivedOpenImmersionLowerShriekLeftDerivedUpperStarAdjunction' Λ ηι
  haveI : IsIso (adj.unit.app C) := by dsimp only [adj]; infer_instance
  let eLocal : (localFourierKernel ℓ ψ φ).obj C ≅ M' :=
    D((j₀)_!open⟦Λ⟧).mapIso (whiskerRightIso
      ((leftDerivedUpperStarCompOfEq Λ hu.symm).app (D((ηι)_!open⟦Λ⟧).obj C) ≪≫
        L((r)^*⟦Λ⟧).mapIso (asIso (adj.unit.app C)).symm) W')
  exact (leftDerivedUpperStarComp Λ g (pullback.fst p b)).symm.app (B⟦(1 : ℤ)⟧) ≪≫
    (L((m)^*⟦Λ⟧).commShiftIso (1 : ℤ)).app B ≪≫
    (shiftFunctor _ (1 : ℤ)).mapIso
      (eExtend ≪≫ (shiftFunctor _ (1 : ℤ)).mapIso eLocal.symm) ≪≫
    (shiftFunctorAdd' _ (1 : ℤ) 1 2 (by norm_num)).symm.app _

end Langlands.Henniart.Laumon
