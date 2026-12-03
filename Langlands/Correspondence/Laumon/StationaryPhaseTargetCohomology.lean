import Langlands.Correspondence.Laumon.FourierGenericConcentration
import Langlands.Correspondence.Laumon.StationaryPhase
import Langlands.Correspondence.Laumon.FourierFiniteNearbyStalk
import Langlands.Correspondence.Laumon.GeometricPointCoefficientSections

/-!
# Concentration of the target nearby stalk at Fourier infinity

The identity-chart formula for the coefficient sections of the nearby stalk identifies it
with the geometric generic restriction of the compactified transform. The latter is the
restriction of the arithmetic Fourier transform and has cohomology only in degree `−1`.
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

section Fourier

variable {k : Type u} [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]

local notation "Λ" => Profinite.padicAlgClRingObj ℓ
local notation "A" => Over.left (fourierLine k)
local notation "ι" => endStrictRingHom k
local notation "f₀" => 𝟙 (Spec (CommRingCat.of (endRing k)))
local notation "j" => fourierStrictGenericPoint k
local notation "t" => finiteFourierTargetPoint k
local notation "π" => Spec.map (CommRingCat.ofHom ι)
local notation "η" => Spec (CommRingCat.of (endGenericClosure k))

/-- The coefficient complex of the target nearby stalk at Fourier infinity agrees with that
of the geometric generic restriction of the arithmetic Fourier transform. -/
def infiniteFourierTargetStalkGenericSectionsIso
    (ψ : AddChar k (PadicAlgCl ℓ)) (K : Dᵇc(A)⟦Λ⟧) :
    pointStalkComplex Λ f₀ (infiniteFourierTargetNearbyCycles ℓ ψ K) t ≅
      (condensedRingCoefficientSections Λ η).rightDerivedFunctor.obj
        (L((infiniteFourierGenericToLine k)^*⟦Λ⟧).obj
          ((boundedConstructibleArithmeticFourier k ℓ ψ).obj K).obj) :=
  let b := infiniteFourierTargetTrait k
  let Z := ((compactifiedArithmeticFourier ℓ ψ).obj K).obj
  finiteFourierTargetNearbyCoefficientComplexIso Λ k (infiniteFourierTargetComplex ℓ ψ K) ≪≫
    (condensedRingCoefficientSections Λ η).rightDerivedFunctor.mapIso
      (((leftDerivedUpperStarCompOfEq Λ (Category.assoc j π b)).symm.app Z) ≪≫
        ((leftDerivedUpperStarComp Λ j (fourierStrictTargetMap b)).app Z) ≪≫
        infiniteFourierGenericRestrictionIso ℓ ψ K)

/-- For nontrivial `ψ` and a complex with perverse Weil realization, the target nearby stalk
at `∞'` has cohomology only in degree `−1`. -/
theorem isZero_infiniteFourierTargetStalkCohomology
    (ψ : AddChar k (PadicAlgCl ℓ)) (hψ : ψ ≠ 1) (K : Dᵇc(A)⟦Λ⟧)
    (hK : letI : (fourierLine k).left.Over (Spec (.of k)) := ⟨(fourierLine k).hom⟩
      WeilComplex.IsCurvePerverse ((weilRealization k ℓ (fourierLine k)).obj K))
    (n : ℤ) (hn : n ≠ -1) :
    IsZero (pointStalkCohomology Λ f₀ (infiniteFourierTargetNearbyCycles ℓ ψ K) t n) := by
  let D := L((infiniteFourierGenericToLine k)^*⟦Λ⟧).obj
    ((boundedConstructibleArithmeticFourier k ℓ ψ).obj K).obj
  have hD := isZero_homology_infiniteFourierGenericPullback ℓ ψ hψ K hK n hn
  let F := endGenericClosure k
  have hF : IsField F := Field.toIsField F
  have : IsSepClosed F := IsSepClosure.sep_closed (endField k)
  have hsep : letI := hF.toField; IsSepClosed F := IsField.isSepClosed_toField
  let Γη := condensedRingCoefficientSections Λ η
  let H := DerivedCategory.homologyFunctor (ModuleCat (MonObj.Γ Λ)) n
  have hSections : IsZero (H.obj (Γη.rightDerivedFunctor.obj D)) :=
    (Γη.map_isZero hD).of_iso ((pointCoefficientSectionsHomologyIso Λ hF hsep n).app D).symm
  exact hSections.of_iso (H.mapIso (infiniteFourierTargetStalkGenericSectionsIso ℓ ψ K))

end Fourier

/-- For a perverse input, the target monodromy at Fourier infinity has cohomology only
in degree `−1`. -/
def InfiniteFourierTargetStalkConcentrationStatement : Prop :=
  ∀ (k : Type u) [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)],
    let Λ := Profinite.padicAlgClRingObj ℓ
    ∀ (ψ : AddChar k (PadicAlgCl ℓ)), ψ ≠ 1 →
      ∀ (K : Dᵇc((fourierLine k).left)⟦Λ⟧),
        (letI : (fourierLine k).left.Over (Spec (.of k)) := ⟨(fourierLine k).hom⟩;
          WeilComplex.IsCurvePerverse ((weilRealization k ℓ (fourierLine k)).obj K)) →
        ∀ n : ℤ, n ≠ -1 →
          IsZero (pointStalkCohomology Λ (𝟙 (Spec (CommRingCat.of (endRing k))))
            (infiniteFourierTargetNearbyCycles ℓ ψ K) (finiteFourierTargetPoint k) n)

theorem infiniteFourierTargetStalkConcentration :
    InfiniteFourierTargetStalkConcentrationStatement.{u} := by
  intro k _ _ ℓ _ _ Λ ψ hψ K hK n hn
  exact isZero_infiniteFourierTargetStalkCohomology ℓ ψ hψ K hK n hn

end Langlands.Henniart.Laumon
