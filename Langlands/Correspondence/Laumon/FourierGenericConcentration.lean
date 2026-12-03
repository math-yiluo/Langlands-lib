import Langlands.Correspondence.Laumon.ClosedStalkVanishingProof
import Langlands.Correspondence.Laumon.FourierLissityReduction
import Langlands.Correspondence.Laumon.FourierTraitRestriction
import Langlands.Correspondence.Laumon.PuncturedEndGenericPoint
import WeilConjectures.SixFunctors.ProEtale.Adic.CondensedModelUpperStarComp

/-!
# Concentration of the Fourier transform on the geometric generic fibre

A perverse Weil realization has its cohomology in degree `−1` on some nonempty open of the
curve. The geometric generic fibre of the strict trait at Fourier infinity maps into that open.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Functor CategoryTheory.Obj AlgebraicGeometry.ProEtale

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived
attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian

namespace Langlands.Henniart.Laumon

variable (ℓ : ℕ) [Fact ℓ.Prime]

local notation "Λ" => Profinite.padicAlgClRingObj ℓ

/-- If the `n`-th adic cohomology sheaf vanishes on an open, the `n`-th cohomology of any
pullback through the open vanishes. -/
theorem isZero_homology_upperStar_of_isZero_restriction
    {X Z : Scheme.{u}} (U : X.Opens) (g : Z ⟶ X) (hg : Set.range g ⊆ Set.range U.ι)
    (K : Dᵇc(X)⟦Λ⟧) (n : ℤ)
    (hU : IsZero ((U.ι)^*ᵃ[ℓ].obj (curveCohomologySheaf ℓ X K n))) :
    IsZero ((DerivedCategory.homologyFunctor _ n).obj (L((g)^*⟦Λ⟧).obj K.obj)) := by
  let E := adicSheafEquivCondensedMod ℓ U.toScheme
  let H := (DerivedCategory.homologyFunctor _ n).obj K.obj
  have h : IsZero (E.inverse.obj ((U.ι)^*⟦Λ⟧.obj H)) :=
    hU.of_iso ((upperStarCondensedModInverseIso ℓ U.ι).app H)
  have hι : IsZero ((U.ι)^*⟦Λ⟧.obj H) :=
    (E.functor.map_isZero h).of_iso (E.counitIso.app _).symm
  let v := IsOpenImmersion.lift U.ι g hg
  have hv : v ≫ U.ι = g := IsOpenImmersion.lift_fac U.ι g hg
  have hv0 := ((v)^*⟦Λ⟧).map_isZero hι
  have hg0 : IsZero ((g)^*⟦Λ⟧.obj H) := by
    rw [← hv]
    exact hv0.of_iso ((CondensedRing.upperStarComp Λ v U.ι).app H)
  exact hg0.of_iso ((leftDerivedUpperStarHomologyIso Λ g n).app K.obj).symm

/-- For a perverse Weil realization on a smooth integral curve, restriction to any morphism
whose range lies over the generic point has cohomology only in degree `−1`. -/
theorem isZero_homology_genericPullback_of_isCurvePerverse
    {k : Type u} [Field k] [Fintype k] [Fact (ringChar k ≠ ℓ)]
    {X : Over (Spec (.of k))} [LocallyOfFiniteType X.hom] [QuasiCompact X.hom]
    [IsSeparated X.hom] [SmoothOfRelativeDimension 1 X.hom] [IsIntegral X.left]
    {Z : Scheme.{u}} (g : Z ⟶ X.left) (hg : ∀ z, g z = genericPoint X.left)
    (K : Dᵇc(X.left)⟦Λ⟧)
    (hK : letI : X.left.Over (Spec (.of k)) := ⟨X.hom⟩
      WeilComplex.IsCurvePerverse ((weilRealization k ℓ X).obj K))
    (n : ℤ) (hn : n ≠ -1) :
    IsZero ((DerivedCategory.homologyFunctor _ n).obj (L((g)^*⟦Λ⟧).obj K.obj)) := by
  obtain ⟨U, hU, -, hV⟩ := exists_open_isZero_of_isCurvePerverse closedStalkVanishing hK
  have : Nonempty U := hU.to_subtype
  have hRange : Set.range g ⊆ Set.range U.ι := by
    rintro _ ⟨z, rfl⟩
    rw [Scheme.Opens.range_ι, hg z]
    exact genericPoint_mem_open X.left U
  exact isZero_homology_upperStar_of_isZero_restriction ℓ U g hRange K n (hV n hn)

variable {k : Type u} [Field k] [Fintype k] [Fact (ringChar k ≠ ℓ)]

/-- The arithmetic Fourier transform of a perverse input has geometric generic cohomology
at `∞'` only in degree `−1`. -/
theorem isZero_homology_infiniteFourierGenericPullback
    (ψ : AddChar k (PadicAlgCl ℓ)) (hψ : ψ ≠ 1) (K : Dᵇc((fourierLine k).left)⟦Λ⟧)
    (hK : letI : (fourierLine k).left.Over (Spec (.of k)) := ⟨(fourierLine k).hom⟩
      WeilComplex.IsCurvePerverse ((weilRealization k ℓ (fourierLine k)).obj K))
    (n : ℤ) (hn : n ≠ -1) :
    IsZero ((DerivedCategory.homologyFunctor _ n).obj (L((infiniteFourierGenericToLine k)^*⟦Λ⟧).obj
      ((boundedConstructibleArithmeticFourier k ℓ ψ).obj K).obj)) := by
  have hSmooth : SmoothOfRelativeDimension 1 (fourierLine k).hom :=
    fourierLine_smoothOfRelativeDimension k
  have hg (z : Spec (.of (endGenericClosure k))) :
      infiniteFourierGenericToLine k z = genericPoint (fourierLine k).left := by
    exact puncturedEndToLine_base k .dualInfinity
      ((Spec.map (CommRingCat.ofHom (algebraMap (endField k) (endGenericClosure k)))).base z)
  exact isZero_homology_genericPullback_of_isCurvePerverse ℓ (X := fourierLine k)
    (infiniteFourierGenericToLine k) hg ((boundedConstructibleArithmeticFourier k ℓ ψ).obj K)
    (isCurvePerverse_boundedConstructibleArithmeticFourier k ℓ ψ hψ K hK) n hn

/-- The geometric generic fibre at Fourier infinity of the transform of a perverse input
has cohomology only in degree `−1`. -/
def InfiniteFourierGenericConcentrationStatement : Prop :=
  ∀ (k : Type u) [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
    (ψ : AddChar k (PadicAlgCl ℓ)), ψ ≠ 1 →
    ∀ (K : Dᵇc((fourierLine k).left)⟦Profinite.padicAlgClRingObj ℓ⟧),
      (letI : (fourierLine k).left.Over (Spec (.of k)) := ⟨(fourierLine k).hom⟩;
        WeilComplex.IsCurvePerverse ((weilRealization k ℓ (fourierLine k)).obj K)) →
      ∀ n : ℤ, n ≠ -1 →
        IsZero ((DerivedCategory.homologyFunctor _ n).obj
          (L((infiniteFourierGenericToLine k)^*⟦Profinite.padicAlgClRingObj ℓ⟧).obj
            ((boundedConstructibleArithmeticFourier k ℓ ψ).obj K).obj))

theorem infiniteFourierGenericConcentration : InfiniteFourierGenericConcentrationStatement.{u} := by
  intro k _ _ ℓ _ _ ψ hψ K hK n hn
  exact isZero_homology_infiniteFourierGenericPullback ℓ ψ hψ K hK n hn

end Langlands.Henniart.Laumon
