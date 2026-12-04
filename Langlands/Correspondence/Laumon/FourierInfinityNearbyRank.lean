import Langlands.Correspondence.Laumon.DerivedModuleEuler
import Langlands.Correspondence.Laumon.GeometricStalkResidueField
import Langlands.Correspondence.Laumon.IdentityTraitNearbySections
import Langlands.Correspondence.Laumon.LisseStalkDimension
import Langlands.Correspondence.Laumon.PuncturedEndGenericPoint
import Langlands.Correspondence.Laumon.StationaryPhase

/-! # The rank of the nearby stalk at the Fourier target infinity -/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Functor CategoryTheory.Obj

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived
attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian

namespace Langlands.Henniart.Laumon

private def algebraicClosureSpecMap (F : Type u) [Field F] :
    Spec (.of (AlgebraicClosure F)) ⟶ Spec (.of F) :=
  Spec.map (CommRingCat.ofHom (algebraMap F (AlgebraicClosure F)))

variable {k : Type u} [Field k] (ℓ : ℕ) [Fact ℓ.Prime]

local notation "Λ" => Profinite.padicAlgClRingObj ℓ
local notation "Ω" => endGenericClosure k
local notation "Ωa" => AlgebraicClosure (endGenericClosure k)
local notation "f₀" => 𝟙 (Spec (CommRingCat.of (endRing k)))

/-- The scalar ring of the derived coefficient sections is a field, since the constants
give a ring isomorphism from `ℚ̄_ℓ`. -/
theorem isField_padicAlgClCoefficientSections :
    IsField (MonObj.Γ (Profinite.padicAlgClRingObj.{u} ℓ)) := by
  have := nontrivial_Γ_padicAlgClRingObj.{u} ℓ
  let c := Profinite.PadicAlgCl.constRingHom.{u} ℓ
  exact (RingEquiv.ofBijective c
    ⟨c.injective, Profinite.PadicAlgCl.constRingHom_surjective ℓ⟩).symm.isField
    (Field.toIsField (PadicAlgCl ℓ))

variable (k) in
/-- The geometric generic point of the strict target trait, with values in an
algebraically closed field, mapped to the affine Fourier target. -/
private abbrev infiniteFourierAlgebraicGenericPoint :
    Spec (.of Ωa) ⟶ (fourierLine k).left :=
  algebraicClosureSpecMap Ω ≫ infiniteFourierGenericToLine k

private theorem infiniteFourierAlgebraicGenericPoint_base :
    (infiniteFourierAlgebraicGenericPoint k).base (IsLocalRing.closedPoint Ωa) =
      genericPoint (fourierLine k).left := by
  exact (Scheme.Hom.comp_apply (algebraicClosureSpecMap Ω) (infiniteFourierGenericToLine k) _).trans
    ((Scheme.Hom.comp_apply _ (puncturedEndToLine k .dualInfinity) _).trans
      (puncturedEndToLine_base k .dualInfinity _))

variable [Fintype k] [Fact (ringChar k ≠ ℓ)]

set_option maxHeartbeats 600000 in
/-- The nearby stalk complex of the compactified transform at `∞'` is the derived
coefficient complex at the algebraically closed geometric generic point of the affine
transform. -/
private def infiniteFourierNearbySectionsIso
    (ψ : AddChar k (PadicAlgCl ℓ)) (K : Dᵇc((fourierLine k).left)⟦Λ⟧) :
    pointStalkComplex Λ f₀ (infiniteFourierTargetNearbyCycles ℓ ψ K)
      (finiteFourierTargetPoint k) ≅
    (condensedRingCoefficientSections Λ (Spec (.of Ωa))).rightDerivedFunctor.obj
      (L((infiniteFourierAlgebraicGenericPoint k)^*⟦Λ⟧).obj
        ((boundedConstructibleArithmeticFourier k ℓ ψ).obj K).obj) := by
  let b := fourierStrictGenericPoint k
  let a := Spec.map (CommRingCat.ofHom (endStrictRingHom k))
  let t := infiniteFourierTargetTrait k
  let s := infiniteFourierGenericToLine k
  let q := algebraicClosureSpecMap Ω
  let G (X : Scheme.{u}) := (condensedRingCoefficientSections Λ X).rightDerivedFunctor
  let B := ((compactifiedArithmeticFourier ℓ ψ).obj K).obj
  let M := ((boundedConstructibleArithmeticFourier k ℓ ψ).obj K).obj
  have : IsSepClosed Ω := IsSepClosure.sep_closed (endField k)
  have := IsStrictlyHenselianLocalRing.of_isSepClosed Ω
  exact identityTraitNearbySectionsIso k Λ (infiniteFourierTargetComplex ℓ ψ K) ≪≫
    (G _).mapIso (L((b)^*⟦Λ⟧).mapIso ((leftDerivedUpperStarComp Λ a t).symm.app B) ≪≫
      infiniteFourierGenericRestrictionIso ℓ ψ K) ≪≫
    ((strictlyHenselianDerivedCoefficientSectionsIso Λ q (Subsingleton.elim _ _)).symm.app
      (L((s)^*⟦Λ⟧).obj M)) ≪≫
    (G _).mapIso ((leftDerivedUpperStarComp Λ q s).symm.app M)

set_option maxHeartbeats 600000 in
/-- The cohomology in each degree of the nearby stalk at `∞'` is finite, and its dimension is the
dimension of the generic stalk in that degree of the affine Fourier transform. -/
theorem finite_finrank_infiniteFourierNearbyStalk
    (ψ : AddChar k (PadicAlgCl ℓ)) (K : Dᵇc((fourierLine k).left)⟦Λ⟧) (n : ℤ) :
    let N := pointStalkCohomology Λ f₀ (infiniteFourierTargetNearbyCycles ℓ ψ K)
      (finiteFourierTargetPoint k) n
    Module.Finite (MonObj.Γ (Profinite.padicAlgClRingObj.{u} ℓ)) N ∧
      Module.finrank (MonObj.Γ (Profinite.padicAlgClRingObj.{u} ℓ)) N = Module.finrank (PadicAlgCl ℓ)
        (genericStalk ℓ (fourierLine k).left (curveCohomologySheaf ℓ (fourierLine k).left
          ((boundedConstructibleArithmeticFourier k ℓ ψ).obj K) n)) := by
  have : IsNoetherian (fourierLine k).left := isNoetherian_left (fourierLine k)
  let s := infiniteFourierAlgebraicGenericPoint k
  let M := (boundedConstructibleArithmeticFourier k ℓ ψ).obj K
  let e := (DerivedCategory.homologyFunctor _ n).mapIso
    (infiniteFourierNearbySectionsIso ℓ ψ K ≪≫
      ((rightDerivedLowerStarCompCoefficientSectionsIso Λ (toSpecZ (Spec (.of Ωa)))).app
        (L((s)^*⟦Λ⟧).obj M.obj)).symm)
  obtain ⟨hFinite, hDim⟩ := finite_finrank_pointSectionsCohomology_leftDerivedUpperStar ℓ
    (F := Ωa) (Field.toIsField _) IsField.isSepClosed_toField s M n
  refine ⟨(Module.Finite.equiv_iff e.toLinearEquiv).2 hFinite,
    e.toLinearEquiv.finrank_eq.trans (hDim.trans ?_)⟩
  rw [genericStalk_finrank_eq]
  exact finrank_geometricStalkFunctor_curveCohomologySheaf_eq_of_base_eq ℓ M n s
    infiniteFourierAlgebraicGenericPoint_base _ (genericGeometricPoint_base _)

set_option maxHeartbeats 600000 in
/-- If the nearby stalk has cohomology only in degree `−1`, the signed generic rank of
the affine transform is minus the dimension of that cohomology. -/
theorem genericRank_eq_neg_infiniteFourierNearbyStalk_finrank
    (ψ : AddChar k (PadicAlgCl ℓ)) (K : Dᵇc((fourierLine k).left)⟦Λ⟧)
    (h : ∀ n : ℤ, n ≠ -1 → IsZero (pointStalkCohomology Λ f₀
      (infiniteFourierTargetNearbyCycles ℓ ψ K) (finiteFourierTargetPoint k) n)) :
    genericRank ℓ (fourierLine k).left ((boundedConstructibleArithmeticFourier k ℓ ψ).obj K) =
      -(Module.finrank (MonObj.Γ (Profinite.padicAlgClRingObj.{u} ℓ)) (pointStalkCohomology Λ f₀
        (infiniteFourierTargetNearbyCycles ℓ ψ K) (finiteFourierTargetPoint k) (-1)) : ℤ) := by
  let := (isField_padicAlgClCoefficientSections.{u} ℓ).toField
  let C := pointStalkComplex Λ f₀ (infiniteFourierTargetNearbyCycles ℓ ψ K)
    (finiteFourierTargetPoint k)
  have hEuler : DerivedCategory.moduleEulerCharacteristic C =
      genericRank ℓ (fourierLine k).left ((boundedConstructibleArithmeticFourier k ℓ ψ).obj K) := by
    unfold DerivedCategory.moduleEulerCharacteristic genericRank
    exact finsum_congr fun n =>
      congrArg (fun r : ℕ => (n.negOnePow : ℤ) * (r : ℤ))
        (finite_finrank_infiniteFourierNearbyStalk ℓ ψ K n).2
  rw [← hEuler, DerivedCategory.moduleEulerCharacteristic_of_concentrated C (-1) h,
    Int.negOnePow_neg, Int.negOnePow_one, Units.val_neg, Units.val_one, neg_one_mul]

end Langlands.Henniart.Laumon
