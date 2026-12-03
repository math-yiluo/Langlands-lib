import Langlands.AlgebraicGeometry.ProEtaleZeroExtensionDisjointPullback
import Langlands.Correspondence.Laumon.FiniteFourierChartReductionStatement
import Langlands.Correspondence.Laumon.FourierKernelConvolution
import Langlands.Correspondence.Laumon.LocalFourier
import Langlands.Correspondence.Laumon.TameFourierReductionProof
import Langlands.Correspondence.Laumon.TameInfinityGenericComparison

/-!
# Vanishing of the generic nearby stalk on the tame infinity chart

The generic direct-image formula and specialization of constant families reduce the nearby
stalk at the target origin to the pullback of a zero extension to that origin.
-/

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

local notation "p" => tameInfinityProjection k
local notation "g" => tameInfinityChartToLine k
local notation "rι" => endStrictRingHom k
local notation "M" => traitNearbyModel rι p
local notation "x" => tameInfinityStrictPoint k
local notation "π" => strictChartProjection rι p

private abbrev strictPointToLine : Spec (.of (strictResidueRing k)) ⟶ affineLine k :=
  ((x ≫ (M).i) ≫ π) ≫ g

private abbrev strictResidueToBase : Spec (.of (strictResidueRing k)) ⟶ Spec (.of k) :=
  Spec.map (CommRingCat.ofHom (strictResidueBaseHom k))

private theorem strictPointToLine_eq :
    strictPointToLine k = strictResidueToBase k ≫ affineLine.zero k := by
  let r := Spec.map (CommRingCat.ofHom (endResidue k))
  let c := Spec.map (CommRingCat.ofHom (endConstantHom k))
  change (((rationalStrictChartPoint (AffineSpace.homOfVector r (fun _ ↦ 0)) _ ≫
    pullback.fst (strictChartStructure rι p) (strictTraitSpecialPoint k)) ≫
    pullback.fst p (Spec.map (CommRingCat.ofHom rι))) ≫ AffineSpace.map PUnit c) = _
  rw [rationalStrictChartPoint, pullback.lift_fst, pullback.lift_fst, Category.assoc,
    AffineSpace.homOfVector_map]
  have hrc : r ≫ c = 𝟙 _ := endClosedPoint_base k
  rw [hrc]
  rfl

private theorem disjoint_strictPointToLine_puncturedLine :
    Disjoint (Set.range (puncturedLineInclusion k).base) (Set.range (strictPointToLine k).base) := by
  rw [strictPointToLine_eq]
  refine (isCompl_range_affineLineZero_puncturedLineInclusion k).disjoint.symm.mono_right ?_
  rintro _ ⟨a, rfl⟩
  exact ⟨(strictResidueToBase k).base a, rfl⟩

private theorem isPullback_tameInfinityChartToLine :
    IsPullback g p (affineLine k ↘ Spec (.of k))
      (Spec.map (CommRingCat.ofHom ((endConstantHom k).comp (algebraMap k k)))) := by
  have h : (endConstantHom k).comp (algebraMap k k) = endConstantHom k := by
    ext a
    simp
  rw [h]
  exact AffineSpace.isPullback_map (Spec.map (CommRingCat.ofHom (endConstantHom k)))

variable [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)] (n : ℕ) [NeZero n]
  {ζ₀ : k} (hζ₀ : IsPrimitiveRoot ζ₀ n) (χ : AddChar (ZMod n) (PadicAlgCl ℓ))
  (ψ : AddChar k (PadicAlgCl ℓ))

local notation "Λ" => Profinite.padicAlgClRingObj ℓ
local notation "B" => tameInfinityLineFactor k ℓ n hζ₀ χ ψ
local notation "C" => CategoryTheory.Functor.obj (L((g)^*⟦Λ⟧)) B

/-- The extension by zero of the tensor product of the Kummer and Artin–Schreier lines on the
punctured line is bounded constructible. -/
theorem boundedConstructible_tameInfinityLineFactor (hψ : ψ ≠ 1) :
    boundedConstructible (condensedRingObj Λ (affineLine k)) B := by
  let hy : IsUnit (puncturedCoordinate k) := gmCoordinate_isUnit k
  let A := bcArtinSchreier ℓ (fourierPuncturedLine k) hψ ↑(hy.unit⁻¹)
  have : IsNoetherian (affineLine k) :=
    isNoetherian_of_locallyOfFiniteType (affineLine k ↘ Spec (.of k))
  exact boundedConstructible_mapDerivedCategory_openImmersionLowerShriek_obj Λ
    (puncturedLineInclusion k) _ (boundedConstructible_tensorObj
      (tensorHypotheses_padicAlgClRingObj ℓ).lisseTensorHypotheses
      (T := (fourierPuncturedLine k).left)
      (boundedConstructible_kummerLine k ℓ n hζ₀ χ) A.property)

omit [Fact (ringChar k ≠ ℓ)] in
private theorem isZero_tameInfinityLineFactor_at_strictPoint :
    IsZero (L((strictPointToLine k)^*⟦Λ⟧).obj B) := by
  apply Langlands.ProEtale.isZero_leftDerivedUpperStar_obj_of_isZero_homology
  intro a
  unfold tameInfinityLineFactor
  let j := puncturedLineInclusion k
  exact (isZero_upperStar_obj_openImmersionLowerShriek_of_disjoint Λ j _
      (disjoint_strictPointToLine_puncturedLine k) _).of_iso
    ((CondensedRing.upperStar Λ (strictPointToLine k)).mapIso
      (((j)_!open⟦Λ⟧.mapDerivedCategoryHomologyFunctorIso a).symm.app _))

private theorem isZero_tameInfinityConstantFamilyNearbyStalk
    (hconst : AffineLineConstantFamilySpecializationStatement.{u}) (hψ : ψ ≠ 1) :
    IsZero (arithmeticNearbyStalk Λ (ι := rι) (f := p) C x) := by
  have hbc := boundedConstructible_tameInfinityLineFactor k ℓ n hζ₀ χ ψ hψ
  let K : Dᵇc(affineLine k)⟦Λ⟧ := ⟨B, hbc⟩
  have := hconst k ℓ k _ g p (isPullback_tameInfinityChartToLine k) K
  exact (isZero_tameInfinityLineFactor_at_strictPoint k ℓ n hζ₀ χ ψ).of_iso
    ((leftDerivedUpperStarComp Λ ((x ≫ (M).i) ≫ π) g).app B ≪≫
      (leftDerivedUpperStarComp Λ (x ≫ (M).i) π).app C ≪≫
      (leftDerivedUpperStarComp Λ x (M).i).app (strictChartPullback Λ rι p C) ≪≫
      L((x)^*⟦Λ⟧).mapIso (asIso (nearbySpecialization Λ (ι := rι) p C))).symm

/-- Vanishing of the nearby stalk of the generic direct image at the strict target origin. -/
def TameInfinityGenericNearbyStalkVanishing : Prop :=
  IsZero (L((x)^*⟦Λ⟧).obj
    (((tameInfinityGenericNearbyModel k).nearbyCycles Λ).obj
      (tameInfinityGenericDirectImage k ℓ n hζ₀ χ ψ)))

/-- The generic direct-image formula and constant-family specialization give the vanishing at
the target origin. -/
theorem isZero_tameInfinityGenericNearbyStalk
    (hconst : AffineLineConstantFamilySpecializationStatement.{u}) (hψ : ψ ≠ 1)
    (e : tameInfinityGenericDirectImage k ℓ n hζ₀ χ ψ ≅
      tameInfinityGenericProduct k ℓ n hζ₀ χ ψ) :
    TameInfinityGenericNearbyStalkVanishing k ℓ n hζ₀ χ ψ :=
  (isZero_tameInfinityConstantFamilyNearbyStalk k ℓ n hζ₀ χ ψ hconst hψ).of_iso
    (L((x)^*⟦Λ⟧).mapIso
      (((tameInfinityGenericNearbyModel k).nearbyCycles Λ).mapIso e ≪≫
        tameInfinityGenericProductNearbyCyclesIso k ℓ n hζ₀ χ ψ))

/-- The first vanishing of `TameFourierInfinityNearbyVanishingStatement` follows from the
arithmetic generic direct-image formula and constant-family specialization. -/
def TameFourierGenericNearbyVanishingReductionStatement : Prop :=
  TameFourierGenericDirectImageStatement.{u} → AffineLineConstantFamilySpecializationStatement.{u} →
  ∀ (k : Type u) [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
    (n : ℕ) [NeZero n] (ζ₀ : k) (hζ₀ : IsPrimitiveRoot ζ₀ n)
    (χ : AddChar (ZMod n) (PadicAlgCl ℓ)) (ψ : AddChar k (PadicAlgCl ℓ)),
    χ ≠ 1 → ψ ≠ 1 → TameInfinityGenericNearbyStalkVanishing k ℓ n hζ₀ χ ψ

/-- Reduction of the target-origin nearby-stalk vanishing to the generic formula and
specialization of constant families. -/
theorem tameFourierGenericNearbyVanishingReduction :
    TameFourierGenericNearbyVanishingReductionStatement.{u} := by
  intro hgen hconst k _ _ ℓ _ _ n _ ζ₀ hζ₀ χ ψ hχ hψ
  exact (hgen k ℓ n ζ₀ hζ₀ χ ψ hχ hψ).elim
    (isZero_tameInfinityGenericNearbyStalk k ℓ n hζ₀ χ ψ hconst hψ)

end Langlands.Henniart.Laumon
