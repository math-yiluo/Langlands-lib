import Langlands.Correspondence.Laumon.FourierTraitRestriction
import Langlands.Correspondence.Laumon.EulerPoincare
import WeilConjectures.AlgebraicGeometry.Local.LocalAcyclicityAbelianSheaf
import WeilConjectures.FourierTransform.ArtinSchreier
import WeilConjectures.SixFunctors.Etale.LowerShriek.OpenImmersion.Defs

/-!
# Local acyclicity of the Fourier kernels on the two charts

The finite chart keeps the source affine line, where the Fourier integrand is the tensor
product of the constant family of the source complex and the lisse Artin–Schreier kernel.
The infinity chart uses the open of the source on which the cohomology of the input is lisse.
Its kernel is extended by zero across the dual point at infinity.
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

variable {κ : Type u} [Field κ] {X Y : Scheme.{u}} (p : X ⟶ Y)
  (b : Spec (.of (endRing κ)) ⟶ Y)

/-- The special fibre of the strict chart of the projection. -/
abbrev fourierChartSpecial := strictChartSpecial (endStrictRingHom κ) (fourierTraitProjection p b)

/-- The map from the geometric special fibre of a strict chart into the arithmetic total space. -/
abbrev fourierChartSpecialToArithmetic : fourierChartSpecial p b ⟶ X :=
  (traitNearbyModel (endStrictRingHom κ) (fourierTraitProjection p b)).i ≫
    fourierStrictSourceMap p b

variable (k : Type u) [Field k]

/-- The open `A × s̄_a` inside the special fibre of the compactified finite chart. -/
def finiteFourierAffineSpecialOpen [Algebra k κ] (a : κ) :
    (fourierChartSpecial (finiteFourierProjection k) (finiteFourierTargetTrait k κ a)).Opens :=
  fourierChartSpecialToArithmetic (finiteFourierProjection k) (finiteFourierTargetTrait k κ a) ⁻¹ᵁ
    (fourierProjectionCompactification k).i.opensRange

/-- Projection from the special fibre at `∞'` to the source projective line `D`. -/
abbrev infiniteFourierSpecialToSource :
    fourierChartSpecial (infiniteFourierProjection k) (infiniteFourierTargetTrait k) ⟶
      ProjectiveLine (Spec (.of k)) :=
  fourierChartSpecialToArithmetic (infiniteFourierProjection k) (infiniteFourierTargetTrait k) ≫
    ProjectiveSpace.map (ULift.{u} (Fin 2)) (fourierDualCompletion k).hom

/-- The open `U × s̄_∞` of the infinity special fibre, for an open `U ⊆ A`. -/
def infiniteFourierLisseSpecialOpen (U : (fourierLine k).left.Opens) :
    (fourierChartSpecial (infiniteFourierProjection k) (infiniteFourierTargetTrait k)).Opens :=
  infiniteFourierSpecialToSource k ⁻¹ᵁ
    (U.ι ≫ (fourierDualChart k).left).opensRange

end Geometry

section Kernels

variable {k : Type u} [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]

local notation "Λ" => Profinite.padicAlgClRingObj ℓ

/-- The shifted extended kernel on the arithmetic chart at a finite target point. -/
abbrev finiteFourierChartKernel (ψ : AddChar k (PadicAlgCl ℓ))
    {κ : Type u} [Field κ] [Algebra k κ] (a : κ) (K : Dᵇc((fourierLine k).left)⟦Λ⟧) :=
  L((pullback.fst (finiteFourierProjection k) (finiteFourierTargetTrait k κ a))^*⟦Λ⟧).obj
    (finiteFourierShiftedKernel ℓ ψ K)

/-- The shifted extended kernel on the arithmetic chart at infinity. -/
abbrev infiniteFourierChartKernel (ψ : AddChar k (PadicAlgCl ℓ))
    (K : Dᵇc((fourierLine k).left)⟦Λ⟧) :=
  L((pullback.fst (infiniteFourierProjection k) (infiniteFourierTargetTrait k))^*⟦Λ⟧).obj
    (infiniteFourierShiftedKernel ℓ ψ K)

/-- Vanishing cycles of the actual arithmetic kernel on the finite chart. -/
abbrev finiteFourierChartVanishingCycles (ψ : AddChar k (PadicAlgCl ℓ))
    {κ : Type u} [Field κ] [Algebra k κ] (a : κ) (K : Dᵇc((fourierLine k).left)⟦Λ⟧) :=
  vanishingCycles Λ (ι := endStrictRingHom κ)
    (fourierTraitProjection (finiteFourierProjection k) (finiteFourierTargetTrait k κ a))
    (finiteFourierChartKernel ℓ ψ a K)

/-- Vanishing cycles of the actual arithmetic kernel on the infinity chart. -/
abbrev infiniteFourierChartVanishingCycles (ψ : AddChar k (PadicAlgCl ℓ))
    (K : Dᵇc((fourierLine k).left)⟦Λ⟧) :=
  vanishingCycles Λ (ι := endStrictRingHom k)
    (fourierTraitProjection (infiniteFourierProjection k) (infiniteFourierTargetTrait k))
    (infiniteFourierChartKernel ℓ ψ K)

end Kernels

/-- The constant source family tensored with the lisse Fourier kernel is locally acyclic
on the source affine open of the finite chart, including at a singularity of the source input. -/
def FiniteFourierChartAcyclicityStatement : Prop :=
  ∀ (k : Type u) [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
    (ψ : AddChar k (PadicAlgCl ℓ)) (κ : Type u) [Field κ] [Algebra k κ] [Finite κ] (a : κ)
    (K : Dᵇc((fourierLine k).left)⟦Profinite.padicAlgClRingObj ℓ⟧),
    IsZero (L(((finiteFourierAffineSpecialOpen k a).ι)^*⟦Profinite.padicAlgClRingObj ℓ⟧).obj
      (finiteFourierChartVanishingCycles ℓ ψ a K))

section PlaneOpen

variable (k : Type u) [Field k]

/-- The open immersion `J : A × A' ↪ A × D'`, `(x, x') ↦ (x, [x' : 1])`: the plane as the
relative affine line over `A'`, followed by the base change of `A' ↪ D'`. -/
abbrev infiniteKernelPlaneOpen :
    (fourierPlane k).left ⟶ 𝔸(PUnit.{u + 1}; (fourierDualCompletion k).left) :=
  (fourierPlaneIsoRelativeLine k).hom ≫ AffineSpace.map PUnit.{u + 1} (fourierDualChart k).left

/-- `J : A × A' ↪ A × D'` is an open immersion. -/
instance isOpenImmersion_infiniteKernelPlaneOpen : IsOpenImmersion (infiniteKernelPlaneOpen k) := by
  have hi : IsOpenImmersion (fourierPlaneIsoRelativeLine k).hom :=
    @IsOpenImmersion.of_isIso _ _ _ (fourierPlaneIsoRelativeLine k).isIso_hom
  have hmap : IsOpenImmersion (AffineSpace.map PUnit.{u + 1} (fourierDualChart k).left) :=
    MorphismProperty.of_isPullback
      (AffineSpace.isPullback_map (n := PUnit.{u + 1}) (fourierDualChart k).left).flip
      inferInstance
  exact @IsOpenImmersion.comp _ _ _ (fourierPlaneIsoRelativeLine k).hom
    (AffineSpace.map PUnit.{u + 1} (fourierDualChart k).left) hi hmap

end PlaneOpen

section Torsion

variable (k : Type u) [Field k] [Fintype k]

/-- The torsion Artin–Schreier kernel extended by zero across the dual point at infinity,
with the source affine coordinate unrestricted. -/
def infiniteFourierTorsionKernel (T : Type (u + 1)) [CommRing T] [Invertible (Fintype.card k : T)]
    (ψ : AddChar k T) :=
  letI : (fourierPlane k).left.Over (Spec (.of k)) := ⟨(fourierPlane k).hom⟩
  (Etale.openImmersionLowerShriek (ModuleCat T) (infiniteKernelPlaneOpen k)).obj
    (Etale.artinSchreierSheafOf (fourierPlane k).left ψ
      (AffineSpace.stdPairing PUnit.{u + 1} (Spec (.of k))))

/-- Universal relative local acyclicity for the finite-coefficient Artin–Schreier sheaf on
`A × D'` over `D'`. The unit difference condition makes the character nontrivial in every
residue field of the coefficient ring. It holds for the reductions of a nontrivial character
with values in the integers of a finite extension of `ℚ_ℓ`. -/
def InfiniteFourierTorsionAcyclicity : Prop :=
  ∀ (T : Type (u + 1)) [CommRing T] [Finite T] [Invertible (Fintype.card k : T)]
    (ψ : AddChar k T), (∃ c : k, IsUnit (ψ c - 1)) →
    ∀ (Y : Scheme.{u}) (g : Y ⟶ (fourierDualCompletion k).left),
      let X := AffineSpace PUnit.{u + 1} (fourierDualCompletion k).left
      let p := X ↘ (fourierDualCompletion k).left
      let S := (sheafCompose X.smallEtaleTopology
        (forget₂ (ModuleCat.{u + 1} T) AddCommGrpCat.{u + 1})).obj
          (infiniteFourierTorsionKernel k T ψ)
      Etale.IsLocallyAcyclicRelative (pullback.snd p g)
        ((Etale.upperStar AddCommGrpCat.{u + 1} (pullback.fst p g)).obj S)

end Torsion

/-- On the infinity chart the special restriction of the extended kernel is zero. Its
vanishing cycles are zero on every open of the source on which the cohomology of the input
is lisse. This includes a local system placed in degree `−1`. The finite-coefficient
kernel itself satisfies universal relative local acyclicity. -/
def InfiniteFourierChartAcyclicityStatement : Prop :=
  ∀ (k : Type u) [Field k] [Fintype k],
    InfiniteFourierTorsionAcyclicity k ∧
    ∀ (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)] (ψ : AddChar k (PadicAlgCl ℓ)),
      ψ ≠ 1 →
      ∀ (K : Dᵇc((fourierLine k).left)⟦Profinite.padicAlgClRingObj ℓ⟧),
        let Λ := Profinite.padicAlgClRingObj ℓ
        let ι := endStrictRingHom k
        let f := fourierTraitProjection (infiniteFourierProjection k) (infiniteFourierTargetTrait k)
        IsZero (L(((traitNearbyModel ι f).i)^*⟦Λ⟧).obj
          (strictChartPullback Λ ι f (infiniteFourierChartKernel ℓ ψ K))) ∧
        ∀ (U : (fourierLine k).left.Opens),
          (∀ n : ℤ, IsAdicLisseSheaf ((U.ι)^*ᵃ[ℓ].obj
            (curveCohomologySheaf ℓ (fourierLine k).left K n))) →
          IsZero (L(((infiniteFourierLisseSpecialOpen k U).ι)^*⟦Λ⟧).obj
            (infiniteFourierChartVanishingCycles ℓ ψ K))

end Langlands.Henniart.Laumon
