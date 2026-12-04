import Langlands.Correspondence.Laumon.AffineLineConstantFamilySpecializationProof
import Langlands.Correspondence.Laumon.IsolatedNearbyCyclesProof
import Langlands.Correspondence.Laumon.InfiniteChartAcyclicityInputs
import Langlands.Correspondence.Laumon.InfiniteKernelSpecialRestriction
import Langlands.Correspondence.Laumon.IsolatedSupportCounitSplitProof
import Langlands.Correspondence.Laumon.LocalTameFourierGenericDirectImageProof
import Langlands.Correspondence.Laumon.StationaryPhaseNearbyExchange
import Langlands.Correspondence.Laumon.StrictNearbyCyclesBoundedConstructibleProof
import Langlands.Correspondence.Laumon.TameInfinityGeometricKernel
import Langlands.Correspondence.Laumon.TameInfinitySourceReduction
import Langlands.Correspondence.Laumon.TameInfinitySpecialChart
import Langlands.Correspondence.Laumon.VanishingCyclesAdicProperExchangeProof

/-!
# Isolation and nearby-stalk vanishing at the pair of infinities

The punctured tame chart `t ≠ 0` is an open subchart of the tame chart and of the compactified
Fourier chart at infinity. The comparison of the geometric generic kernels identifies the nearby
stalks of the two kernels there up to the Fourier shift. Vanishing at infinity over the lisse
locus kills these stalks, and the isolated-summand lemma then deduces the vanishing at the
source origin from the vanishing at the target origin.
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

section OpenRestriction

variable {k : Type u} [Field k] {A : Type u} [CommRing A] (rι : A →+* endStrictRing k)
  (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]
  {X Y : Scheme.{u}} {f : X ⟶ Spec (.of A)} {g : Y ⟶ Spec (.of A)}
  (j : X ⟶ Y) (hj : j ≫ g = f) [IsOpenImmersion j]

/-- The arithmetic nearby stalk of a complex can be computed on an open subchart containing
the given point. -/
def arithmeticNearbyStalkOpenRestrictionIso
    (B : DerivedCategory (Mod (Sheaf (Scheme.ProEt.topology Y) Ab.{u + 1}) (condensedRingObj Λ Y)))
    {F : Type u} [CommRing F] (w : Spec (.of F) ⟶ strictChartSpecial rι f) :
    arithmeticNearbyStalk Λ (ι := rι) (f := g) B (w ≫ strictChartSpecialMap rι j hj) ≅
      arithmeticNearbyStalk Λ (ι := rι) (f := f) (L((j)^*⟦Λ⟧).obj B) w := by
  let φ := traitNearbyModelMap rι j hj
  let C := strictChartPullback Λ rι g B
  let T := strictChartMap rι j hj
  let i := strictChartSpecialMap rι j hj
  let : IsOpenImmersion φ.total := isOpenImmersion_strictChartMap rι j hj
  let : IsIso (φ.pullbackExchange Λ) :=
    φ.isIso_pullbackExchange_of_isOpenImmersion Λ (isPullback_traitNearbyGenericMap rι j hj).flip
  let e := ((leftDerivedUpperStarComp Λ T (strictChartProjection rι g)).app B).symm ≪≫
    (leftDerivedUpperStarCompOfEq Λ (strictChartMap_projection rι j hj).symm).app B
  exact (leftDerivedUpperStarComp Λ w i).app (chartNearbyCycles Λ rι g B) ≪≫
    L((w)^*⟦Λ⟧).mapIso (((asIso (φ.pullbackExchange Λ)).app C) ≪≫
      ((traitNearbyModel rι f).nearbyCycles Λ).mapIso e)

end OpenRestriction

section Isolation

variable (k : Type u) [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
  (n : ℕ) [NeZero n] {ζ₀ : k} (hζ₀ : IsPrimitiveRoot ζ₀ n) (χ : AddChar (ZMod n) (PadicAlgCl ℓ))
  (ψ : AddChar k (PadicAlgCl ℓ))

local notation "Λ" => Profinite.padicAlgClRingObj ℓ
local notation "rι" => endStrictRingHom k
local notation "p" => tameInfinityProjection k
local notation "v" => Scheme.Opens.ι (tameInfinityPuncturedOpen k)
local notation "pU" => v ≫ p
local notation "q" =>
  fourierTraitProjection (infiniteFourierProjection k) (infiniteFourierTargetTrait k)
local notation "v∞" => v ≫ tameInfinityToInfiniteChart k
local notation "h∞" => tameInfinityPuncturedToInfiniteChart_over k
local notation "M" => traitNearbyModel rι pU
local notation "b" => tameInfinityPuncturedGeometricToOpen k
local notation "K" => tameInfinitySourceInput k ℓ n hζ₀ χ
local notation "KT" => tameInfinityKernel k ℓ n hζ₀ χ ψ
local notation "KI" => infiniteFourierChartKernel ℓ ψ K
local notation "x" => tameInfinityStrictPoint k

private theorem isZero_infiniteNearbyStalk_punctured
    (hA : InfiniteFourierLisseVanishingStatement.{u}) (hψ : ψ ≠ 1)
    {F : Type u} [Field F] (w : Spec (.of F) ⟶ strictChartSpecial rι pU) :
    IsZero (arithmeticNearbyStalk Λ (ι := rι) (f := q) KI
      (w ≫ strictChartSpecialMap rι v∞ h∞)) := by
  let wI := w ≫ strictChartSpecialMap rι v∞ h∞
  let U := infiniteFourierLisseSpecialOpen k (gmOpen k)
  let w' := IsOpenImmersion.lift U.ι wI (by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨z, rfl⟩
    exact tameInfinityPuncturedSpecialMap_mem_lisseOpen k (w z))
  have he : w' ≫ U.ι = wI := IsOpenImmersion.lift_fac _ _ _
  have hz := hA k ℓ ψ hψ K (gmOpen k)
    (isAdicLisseSheaf_tameInfinitySourceInput k ℓ n hζ₀ χ)
  have hI := isIso_chartVanishingTriangle_mor₂_of_isZero Λ q _
    (isZero_infiniteFourierChartKernel_special ℓ ψ K)
  exact (L((w')^*⟦Λ⟧).map_isZero hz).of_iso
    (L((wI)^*⟦Λ⟧).mapIso (@asIso _ _ _ _ _ hI) ≪≫
      (leftDerivedUpperStarCompOfEq Λ he).app _)

private def geometricPullbackStackIso {Y : Scheme.{u}}
    (f : (tameInfinityPuncturedOpen k).toScheme ⟶ Y)
    (B : DerivedCategory
      (Mod (Sheaf (Scheme.ProEt.topology Y) Ab.{u + 1}) (condensedRingObj Λ Y))) :
    L((b ≫ f)^*⟦Λ⟧).obj B ≅
      L(((M).ε)^*⟦Λ⟧).obj (strictChartPullback Λ rι pU (L((f)^*⟦Λ⟧).obj B)) :=
  (leftDerivedUpperStarComp Λ b f).app B ≪≫
    (leftDerivedUpperStarComp Λ (M).ε (strictChartProjection rι pU)).app _

private theorem isZero_tameInfinityPuncturedStalk
    (hA : InfiniteFourierLisseVanishingStatement.{u}) (hψ : ψ ≠ 1)
    {F : Type u} [Field F] (w : Spec (.of F) ⟶ strictChartSpecial rι pU) :
    IsZero (arithmeticNearbyStalk Λ (ι := rι) (f := pU) (L((v)^*⟦Λ⟧).obj KT) w) := by
  obtain ⟨e⟩ := nonempty_tameInfinityPuncturedGeometricKernelIso k ℓ n hζ₀ χ ψ hψ
  let P := R(((M).j)_*⟦Λ⟧) ⋙ L(((M).i)^*⟦Λ⟧) ⋙ L((w)^*⟦Λ⟧)
  let A := L((v)^*⟦Λ⟧).obj KT
  let S := arithmeticNearbyStalk Λ (ι := rι) (f := pU) A w
  let eGeom := (geometricPullbackStackIso k ℓ v∞ KI).symm ≪≫ e ≪≫
    (shiftFunctor _ (1 : ℤ)).mapIso (geometricPullbackStackIso k ℓ v KT)
  let eOpen := arithmeticNearbyStalkOpenRestrictionIso rι Λ v∞ h∞ KI w
  have hz : IsZero ((shiftFunctor _ (1 : ℤ)).obj S) :=
    (isZero_infiniteNearbyStalk_punctured k ℓ n hζ₀ χ ψ hA hψ w).of_iso
      (eOpen ≪≫ P.mapIso eGeom ≪≫ (P.commShiftIso (1 : ℤ)).app _).symm
  exact ((shiftFunctor _ (-1 : ℤ)).map_isZero hz).of_iso (shiftShiftNeg S (1 : ℤ)).symm

/-- Vanishing at infinity over the lisse locus gives the nearby-stalk vanishing off the tame
source origin. -/
theorem tameInfinityKernelOffOriginVanishing_of_lisseVanishing
    (hA : InfiniteFourierLisseVanishingStatement.{u}) (hψ : ψ ≠ 1) :
    TameInfinityKernelOffOriginVanishing k ℓ n hζ₀ χ ψ := by
  intro F _ _ w hw
  let w' := tameInfinityPuncturedSpecialPoint k w hw
  have hz := isZero_tameInfinityPuncturedStalk k ℓ n hζ₀ χ ψ hA hψ w'
  have h := hz.of_iso (arithmeticNearbyStalkOpenRestrictionIso rι Λ v (rfl : v ≫ p = pU) KT w')
  simpa only [w', tameInfinityPuncturedSpecialPoint_comp] using h

/-- The nearby stalk at the target origin of the generic direct image vanishes: the first
conjunct of `TameFourierInfinityNearbyVanishingStatement`. -/
theorem tameInfinityGenericNearbyStalkVanishing (hχ : χ ≠ 1) (hψ : ψ ≠ 1) :
    TameInfinityGenericNearbyStalkVanishing k ℓ n hζ₀ χ ψ :=
  tameFourierGenericNearbyVanishingReduction tameFourierGenericDirectImage
    affineLineConstantFamilySpecialization k ℓ n ζ₀ hζ₀ χ ψ hχ hψ

end Isolation

/-- Vanishing at infinity over the lisse locus, `InfiniteFourierLisseVanishingStatement`, implies
the nearby-stalk vanishing at both tame infinity origins. -/
def TameFourierInfinityNearbyVanishingReductionStatement : Prop :=
  InfiniteFourierLisseVanishingStatement.{u} → TameFourierInfinityNearbyVanishingStatement.{u}

/-- The generic direct-image formula, constant-family specialization and the isolated-summand
lemma, all proved, reduce the tame infinity nearby-stalk vanishing to vanishing at infinity over
the lisse locus. -/
theorem tameFourierInfinityNearbyVanishingReduction :
    TameFourierInfinityNearbyVanishingReductionStatement.{u} := by
  intro hinf k _ _ ℓ _ _ n _ ζ₀ hζ₀ χ ψ hχ hψ
  have hsplit : IsolatedNearbyCyclesSummandStatement.{u} :=
    isolatedNearbyCyclesSummand
  have hz := tameInfinityGenericNearbyStalkVanishing k ℓ n hζ₀ χ ψ hχ hψ
  have hloc := tameInfinityKernelOffOriginVanishing_of_lisseVanishing k ℓ n hζ₀ χ ψ hinf hψ
  exact ⟨hz, isZero_tameInfinitySourceStalk_of_vanishing k ℓ n hζ₀ χ ψ hsplit hψ hz hloc⟩

end Langlands.Henniart.Laumon
