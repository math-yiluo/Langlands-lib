import Langlands.Correspondence.Laumon.FourierFiniteCyclesReductionStatement
import Langlands.Correspondence.Laumon.ProperCurveConstantFamilyVanishingCycles
import Langlands.Correspondence.Laumon.TrivialCharacterFourierKernel

/-!
# Acyclicity of the Fourier kernel of the trivial character on the finite chart

This module proves `TrivialCharacterFiniteChartAcyclicityStatement`: for the trivial character
`ψ = 1`, the vanishing cycles of the shifted extended Fourier kernel `B_K[1]` on the chart
`X_a = (D × A') ×_{A'} S_a` at the finite target point with branch `a` are zero on the whole
special fibre.

For `ψ = 1` the kernel `B_K` on `D × A'` is the pullback `q^*(j₀_! K)` of the extension by zero of
`K` along `j₀ : A ↪ D` by the projection `q : D × A' ⟶ D` (`fourierKernelZeroExtensionOneIso`).
The chart `X_a` is the base change `D ×_k S_a` of the projective line `D = ℙ¹_k` to the end trait
`S_a` (`isPullback_finiteFourierChart_sourceLine`), so the kernel on `X_a` is the shift of a
complex pulled back from `D`. Such complexes have zero vanishing cycles by
`isZero_vanishingCycles_projectiveLine_constantFamily`, an `ℓ`-adic analogue on `ℙ¹_k` of the
universal local acyclicity of SGA 4½, *Th. finitude*, Corollaire 2.16 (printed p. 243). The
exposé assumes throughout a noetherian base scheme and a left noetherian coefficient ring
annihilated by an integer invertible on the base (opening paragraph, printed p. 233), and
Corollaire 2.16 takes the base to be the spectrum of a field. The `ℚ̄_ℓ` version is not deduced
from it: it is proved through `isIso_chartSpecialization_of_properCurve_constantFamily`, which
follows the argument of Lemme 2.15 (printed p. 243).
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Functor CategoryTheory.Obj

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived
attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian

namespace Langlands.Henniart.Laumon

section Geometry

variable (k : Type u) [Field k] {κ : Type u} [Field κ] [Algebra k κ] (a : κ)

/-- The target trait of the branch `a`, followed by the structure map `A' ⟶ Spec k`, is the map
`S_a ⟶ Spec k` given by `k → κ → endRing κ`. -/
theorem finiteFourierTargetTrait_comp_structure :
    finiteFourierTargetTrait k κ a ≫ affineLine k ↘ Spec (.of k) =
      Spec.map (CommRingCat.ofHom ((endConstantHom κ).comp (algebraMap k κ))) := by
  change Spec.map (CommRingCat.ofHom (Polynomial.eval₂RingHom
      ((endConstantHom κ).comp (algebraMap k κ))
      (endConstantHom κ a + endUniformizer κ .dualZero))) ≫
    ((affineLine.isoSpecPolynomial k).inv ≫ affineLine k ↘ Spec (.of k)) = _
  rw [affineLine.isoSpecPolynomial_inv_over, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  congr 2
  ext r
  simp

/-- The finite chart `(D × A') ×_{A'} S_a`, with its map to the source projective line
`D = ℙ¹_k` through `q : D × A' ⟶ D` and its map to the target trait `S_a`, is the base change of
`ℙ¹_k ⟶ Spec k` along the map `S_a ⟶ Spec k` given by `k → κ → endRing κ`. -/
theorem isPullback_finiteFourierChart_sourceLine :
    IsPullback
      (pullback.fst (finiteFourierProjection k) (finiteFourierTargetTrait k κ a) ≫
        (fourierSourceLineProjection k).left)
      (pullback.snd (finiteFourierProjection k) (finiteFourierTargetTrait k κ a))
      (ProjectiveLine (Spec (.of k)) ↘ Spec (.of k))
      (Spec.map (CommRingCat.ofHom ((endConstantHom κ).comp (algebraMap k κ)))) := by
  have h₂ : IsPullback (fourierSourceLineProjection k).left (finiteFourierProjection k)
      (ProjectiveLine (Spec (.of k)) ↘ Spec (.of k)) (affineLine k ↘ Spec (.of k)) :=
    Scheme.isPullback_overProjectiveLineMap (fourierLineStructure k)
  have h := (IsPullback.of_hasPullback (finiteFourierProjection k)
    (finiteFourierTargetTrait k κ a)).paste_horiz h₂
  rw [finiteFourierTargetTrait_comp_structure] at h
  exact h

end Geometry

/-- **Acyclicity of the Fourier kernel of the trivial character on the finite chart**
(an `ℓ`-adic analogue of SGA 4½, *Th. finitude*, Corollaire 2.16, for a complex pulled back from the
source projective line): for the trivial character, the vanishing cycles of
the shifted extended Fourier kernel on the chart at a finite target point are zero on the whole
special fibre. -/
theorem trivialCharacterFiniteChartAcyclicity :
    TrivialCharacterFiniteChartAcyclicityStatement.{u} := by
  intro k _ _ ℓ _ _ κ _ _ _ a K
  let Λ := Profinite.padicAlgClRingObj ℓ
  let π := fourierSourceLineProjection k
  let N := (boundedConstructibleOpenImmersionLowerShriek Λ ℓ (fourierDualChart k)).obj K
  let q := pullback.fst (finiteFourierProjection k) (finiteFourierTargetTrait k κ a)
  let e₀ : ((fourierKernelZeroExtension k ℓ 1).obj K).obj ≅ L((π.left)^*⟦Λ⟧).obj N.obj :=
    (boundedConstructible _).ι.mapIso ((fourierKernelZeroExtensionOneIso ℓ).app K) ≪≫
      (boundedConstructibleUpperStarCompatibility Λ ℓ π).app N
  let e : finiteFourierChartKernel ℓ 1 a K ≅
      (shiftFunctor _ (1 : ℤ)).obj (L((q ≫ π.left)^*⟦Λ⟧).obj N.obj) :=
    L((q)^*⟦Λ⟧).mapIso ((shiftFunctor _ (1 : ℤ)).mapIso e₀) ≪≫
      (L((q)^*⟦Λ⟧).commShiftIso (1 : ℤ)).app _ ≪≫
      (shiftFunctor _ (1 : ℤ)).mapIso ((leftDerivedUpperStarComp Λ q π.left).symm.app N.obj)
  exact (isZero_vanishingCycles_iff_of_iso Λ _ e).2
    (isZero_vanishingCycles_projectiveLine_constantFamily ℓ
      (isPullback_finiteFourierChart_sourceLine k a) N 1)

end Langlands.Henniart.Laumon
