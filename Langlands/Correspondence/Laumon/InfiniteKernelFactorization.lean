import Langlands.Correspondence.Laumon.KernelAcyclicity
import Langlands.AlgebraicGeometry.ProEtaleZeroExtensionProjection
import WeilConjectures.CategoryTheory.Monoidal.Instances.DerivedCategoryBraided

/-!
# The extended Fourier kernel as a twist of the kernel of the constant coefficient

On `D × A'` the complex `B_K` is the extension by zero of `pr^*K ⊗ Lψ(xx')` from `A × A'`, and
`B̄_K` on `D × D'` is its extension by zero across `D × ∞'`. Both extensions are along open
immersions over the open immersion `A ↪ D` of the source, so the projection formula splits off
the factor coming from `K`:
`B̄_K ≅ B̄_ℚ̄ℓ ⊗ q^*(j_! K)`, where `q : D × D' → D` is the first projection and `j_! K` the
extension by zero of `K` along `A ↪ D`. The same holds for the shifted kernel on the chart at
`∞'`. The right side is the integrand of Laumon's expression of the compactified Fourier
transform through the extended kernel `L̄(xx') = (a × a')_! L(xx')` (Laumon 1987, (1.4.1) and
(1.4.1.1), printed p. 148): `pr^* a_! K ⊗ L̄(xx')`. The factorization is used in
`Langlands.Correspondence.Laumon.InfiniteChartLisseReductionProof` to derive the vanishing of the
vanishing cycles over an open on which `K` is lisse from the case of the constant coefficient:
there `j_! K` is dualizable.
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

section Geometry

/-- For `f = c ≫ d : X ⟶ S`, the open immersion `𝔸¹_S ×_S X ≅ 𝔸¹_X ↪ ℙ¹_X`, followed by
`ℙ¹(c) : ℙ¹_X ⟶ ℙ¹_D` and `ℙ¹(d) : ℙ¹_D ⟶ ℙ¹_S`, equals the first projection
`𝔸¹_S ×_S X ⟶ 𝔸¹_S` followed by the standard chart `𝔸¹_S ↪ ℙ¹_S`. -/
theorem isoPullback_inv_affineChart_map_map {S X D : Scheme.{u}} (f : X ⟶ S) (c : X ⟶ D)
    (d : D ⟶ S) (h : c ≫ d = f) :
    (AffineSpace.isPullback_map (n := PUnit.{u + 1}) f).isoPullback.inv ≫
        ProjectiveLine.affineChart X ≫ ProjectiveSpace.map (ULift.{u} (Fin 2)) c ≫
          ProjectiveSpace.map (ULift.{u} (Fin 2)) d =
      pullback.fst (𝔸(PUnit.{u + 1}; S) ↘ S) f ≫ ProjectiveLine.affineChart S := by
  rw [← ProjectiveSpace.map_comp, h, ← (affineTraceChart_isPullback f).w, ← Category.assoc,
    IsPullback.isoPullback_inv_fst]

variable (k : Type u) [Field k]

/-- The open immersions `A × A' ↪ D × A' ↪ D × D'` followed by the first projection
`q : D × D' → D` agree with the first projection `A × A' → A` followed by `A ↪ D`. -/
theorem fourierKernelCharts_comp_sourceProjection :
    ((fourierProjectionCompactification k).overI (f := fourierSecondProjection k)).left ≫
        (fourierCompletionChart k).left ≫
          ProjectiveSpace.map (ULift.{u} (Fin 2)) (fourierDualCompletion k).hom =
      (fourierFirstProjection k).left ≫ (fourierDualChart k).left :=
  isoPullback_inv_affineChart_map_map (affineLine k ↘ Spec (.of k))
    (fourierDualChart k).left (fourierDualCompletion k).hom (Over.w (fourierDualChart k))

/-- The chart `A ↪ D` is an open immersion, also when its target is written as the projective
line `ℙ¹_k` rather than as the scheme of `fourierDualCompletion k`. -/
instance isOpenImmersion_fourierDualChart_projectiveLine :
    IsOpenImmersion (X := (fourierLine k).left) (Y := ProjectiveLine (Spec (.of k)))
      (fourierDualChart k).left :=
  inferInstanceAs (IsOpenImmersion (ProjectiveLine.affineChart (Spec (.of k))))

end Geometry

section Kernel

/-- In a braided monoidal category, `X ⊗ L ≅ (U ⊗ L) ⊗ X` for every object `U` isomorphic to the
unit. -/
def tensorUnitSwapIso {C : Type*} [Category C] [MonoidalCategory C] [BraidedCategory C]
    (X L U : C) (e : 𝟙_ C ≅ U) : X ⊗ L ≅ (U ⊗ L) ⊗ X :=
  β_ X L ≪≫ whiskerRightIso ((λ_ L).symm ≪≫ whiskerRightIso e L) X

variable {k : Type u} [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]

local notation "Λ" => Profinite.padicAlgClRingObj ℓ

/-- The first projection `q : D × D' → D`. -/
abbrev fourierCompletedSourceProjection :
    (Scheme.overProjectiveLine (fourierDualCompletion k)).left ⟶ ProjectiveLine (Spec (.of k)) :=
  ProjectiveSpace.map (ULift.{u} (Fin 2)) (fourierDualCompletion k).hom

/-- The complex `q^*(j_! K)` on `D × D'`, for `j : A ↪ D` and `q : D × D' → D`. -/
abbrev extendedFourierSourceFactor (K : Dᵇc((fourierLine k).left)⟦Λ⟧) :=
  L((fourierCompletedSourceProjection (k := k))^*⟦Λ⟧).obj
    ((D(((fourierDualChart k).left)_!open⟦Λ⟧)).obj K.obj)

attribute [local instance] DerivedCategory.braidedCategory' in
/-- **The extended kernel is a twist of the kernel of the constant coefficient**:
`B̄_K ≅ B̄_ℚ̄ℓ ⊗ q^*(j_! K)` on `D × D'`. -/
def extendedFourierKernelUnitTensorIso (ψ : AddChar k (PadicAlgCl ℓ))
    (K : Dᵇc((fourierLine k).left)⟦Λ⟧) :
    ((extendedFourierKernel k ℓ ψ).obj K).obj ≅
      ((extendedFourierKernel k ℓ ψ).obj (𝟙_ _)).obj ⊗ extendedFourierSourceFactor ℓ K :=
  (D(((fourierCompletionChart k).left)_!open⟦Λ⟧)).mapIso
    ((D((((fourierProjectionCompactification k).overI
      (f := fourierSecondProjection k)).left)_!open⟦Λ⟧)).mapIso
      (tensorUnitSwapIso _ _ _
        (Functor.Monoidal.εIso L(((fourierFirstProjection k).left)^*⟦Λ⟧)))) ≪≫
    Langlands.ProEtale.openImmersionLowerShriekTwoTensorIso Λ
      (fourierKernelCharts_comp_sourceProjection k) _ K.obj

/-- **The shifted kernel on the chart at `∞'` is a shifted twist of the kernel of the constant
coefficient**: `B_K ≅ (fst^* B̄_ℚ̄ℓ ⊗ fst^* q^*(j_! K))[1]` on the chart `(D × D') ×_{D'} T_∞'`
of the trait at `∞'`, where `fst` is the projection of the chart to `D × D'`. -/
def infiniteFourierChartKernelUnitTensorIso (ψ : AddChar k (PadicAlgCl ℓ))
    (K : Dᵇc((fourierLine k).left)⟦Λ⟧) :
    infiniteFourierChartKernel ℓ ψ K ≅
      (shiftFunctor _ (1 : ℤ)).obj
        (L((pullback.fst (infiniteFourierProjection k) (infiniteFourierTargetTrait k))^*⟦Λ⟧).obj
            ((extendedFourierKernel k ℓ ψ).obj (𝟙_ _)).obj ⊗
          L((pullback.fst (infiniteFourierProjection k) (infiniteFourierTargetTrait k))^*⟦Λ⟧).obj
            (extendedFourierSourceFactor ℓ K)) :=
  L((pullback.fst (infiniteFourierProjection k) (infiniteFourierTargetTrait k))^*⟦Λ⟧).mapIso
      ((shiftFunctor _ (1 : ℤ)).mapIso (extendedFourierKernelUnitTensorIso ℓ ψ K)) ≪≫
    (L((pullback.fst (infiniteFourierProjection k)
      (infiniteFourierTargetTrait k))^*⟦Λ⟧).commShiftIso (1 : ℤ)).app _ ≪≫
    (shiftFunctor _ (1 : ℤ)).mapIso (Functor.Monoidal.μIso _ _ _).symm

/-- The shifted kernel of the constant coefficient on the chart at `∞'` is the shift of the
pullback of `B̄_ℚ̄ℓ`: `B_ℚ̄ℓ ≅ (fst^* B̄_ℚ̄ℓ)[1]`. -/
def infiniteFourierChartKernelUnitShiftIso (ψ : AddChar k (PadicAlgCl ℓ)) :
    infiniteFourierChartKernel ℓ ψ (𝟙_ _) ≅
      (shiftFunctor _ (1 : ℤ)).obj
        (L((pullback.fst (infiniteFourierProjection k) (infiniteFourierTargetTrait k))^*⟦Λ⟧).obj
          ((extendedFourierKernel k ℓ ψ).obj (𝟙_ _)).obj) :=
  (L((pullback.fst (infiniteFourierProjection k)
    (infiniteFourierTargetTrait k))^*⟦Λ⟧).commShiftIso (1 : ℤ)).app _

end Kernel

end Langlands.Henniart.Laumon
