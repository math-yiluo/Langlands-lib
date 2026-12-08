import Langlands.Correspondence.Laumon.FourierGenericConcentration
import Langlands.Correspondence.Laumon.FourierEndFunctors
import Langlands.Correspondence.Laumon.LocalFourierComparison
import Langlands.Correspondence.Laumon.LocalTameFourier
import Langlands.Cohomology.HyperextSecondPage

/-!
# The stalk at `(∞, ∞')` for a perverse input tame at infinity

For a perverse complex `K` on the affine line, the restriction to the punctured trait `η_∞` at
infinity is concentrated in degree `-1`, so it is `V[1]` for the lisse sheaf
`V = 𝓗⁻¹(K)|η_∞` (`perverseInfinityRepresentative`). Laumon's chart comparison (2.4.2.1)
(`LocalFourierChartComparisonStatement`) on the chart of the phase `(∞, ∞')` identifies degree
`-1` of the stalk of the global vanishing cycles at `(∞, ∞')` with `F^(∞,∞')(V)`, and (2.5.3)
(`LocalFourierTameVanishingStatement`) shows that this vanishes when `V` is tame.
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

section Representative

variable {k : Type u} [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]

local notation "Λ" => Profinite.padicAlgClRingObj ℓ

/-- The degree `-1` cohomology of the restriction of `K` to the punctured trait at infinity is
the condensed model of the lisse sheaf `𝓗⁻¹(K)|η_∞`. -/
def puncturedInfinityHomologyIso (K : Dᵇc((fourierLine k).left)⟦Λ⟧) :
    (DerivedCategory.homologyFunctor _ (-1)).obj
        (L((puncturedEndToLine k .infinity)^*⟦Λ⟧).obj K.obj) ≅
      (adicSheafEquivCondensedMod ℓ (puncturedEnd k .infinity)).functor.obj
        ((lineEndCohomologyFunctor k ℓ .infinity (-1)).obj K).obj :=
  ((leftDerivedUpperStarHomologyIso Λ (puncturedEndToLine k .infinity) (-1)).app K.obj).symm ≪≫
    ((adicSheafEquivCondensedMod ℓ (puncturedEnd k .infinity)).counitIso.app _).symm ≪≫
    (adicSheafEquivCondensedMod ℓ (puncturedEnd k .infinity)).functor.mapIso
      ((upperStarCondensedModInverseIso ℓ (puncturedEndToLine k .infinity)).app _)

/-- **A perverse input represents its degree `-1` cohomology at infinity.** For a perverse `K`,
the restriction of `K` to the punctured trait `η_∞` is `V[1]` for `V = 𝓗⁻¹(K)|η_∞`, since it is
concentrated in degree `-1` (`isZero_homology_genericPullback_of_isCurvePerverse`). -/
def perverseInfinityRepresentative (K : Dᵇc((fourierLine k).left)⟦Λ⟧)
    (hK : letI : (fourierLine k).left.Over (Spec (.of k)) := ⟨(fourierLine k).hom⟩
      WeilComplex.IsCurvePerverse ((weilRealization k ℓ (fourierLine k)).obj K)) :
    LocalFourierRepresentative ℓ K ((lineEndCohomologyFunctor k ℓ .infinity (-1)).obj K)
      .infinityInfinity := by
  have hSmooth : SmoothOfRelativeDimension 1 (fourierLine k).hom :=
    fourierLine_smoothOfRelativeDimension k
  have hg (z : puncturedEnd k .infinity) :
      puncturedEndToLine k .infinity z = genericPoint (fourierLine k).left :=
    puncturedEndToLine_base k .infinity z
  have hz (n : ℤ) (hn : n ≠ -1) := isZero_homology_genericPullback_of_isCurvePerverse ℓ
    (X := fourierLine k) (puncturedEndToLine k .infinity) hg K hK n hn
  let X := L((puncturedEndToLine k .infinity)^*⟦Λ⟧).obj K.obj
  have : X.IsGE (-1) := by
    rw [DerivedCategory.isGE_iff]
    intro i hi
    exact hz i (by omega)
  have : X.IsLE (-1) := by
    rw [DerivedCategory.isLE_iff]
    intro i hi
    exact hz i (by omega)
  exact Langlands.Cohomology.HyperextSpectralSequence.isoSingleHomology X (-1) ≪≫
    (DerivedCategory.singleFunctor _ (-1)).mapIso (puncturedInfinityHomologyIso ℓ K) ≪≫
    ((DerivedCategory.singleFunctors _).shiftIso (1 : ℤ) (-1) 0 (by norm_num)).symm.app _

end Representative

section Vanishing

variable {k : Type u} [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]

local notation "Λ" => Profinite.padicAlgClRingObj ℓ
local notation "s̄" => Spec (CommRingCat.of (strictResidueRing k))

set_option maxHeartbeats 600000 in
/-- Laumon's chart comparison on a chart `φ` identifies degree `-1` of the stalk of the global
vanishing cycles of a representative of `V` with the degree-one local Fourier stalk of `V`. -/
theorem nonempty_globalStalk_iso_localFourierStalk (ψ : AddChar k (PadicAlgCl ℓ))
    (φ : LocalFourierPhase) (hChart : LocalFourierChartComparisonStatement.{u})
    (K : Dᵇc((fourierLine k).left)⟦Λ⟧) (V : ProEtale.LisseSheaf ℓ (puncturedEnd k .zero))
    (e : LocalFourierRepresentative ℓ K V φ) :
    Nonempty (pointStalkCohomology Λ (φ.globalChart k)
      (localFourierGlobalVanishingCycles ℓ ψ φ K) (localFourierGlobalStrictPoint k φ) (-1) ≅
        localFourierStalk ℓ ψ φ (localFourierInput ℓ V)) := by
  obtain ⟨_, S, T, bc, _, hExchange⟩ := hChart k ℓ ψ φ
  obtain ⟨t, _, hCompare⟩ := hExchange K
  obtain ⟨θ, _, hΘ, _⟩ := hCompare V e
  let Θ := localFourierChartComparison ℓ ψ φ T bc K (e.shiftedSourceIso ℓ).hom t θ
  have : IsIso Θ := hΘ
  let G := R((toSpecZ s̄)_*⟦Λ⟧) ⋙ (condensedRingCoefficientSections Λ specZ).rightDerivedFunctor
  let e₁ := (leftDerivedUpperStarCompOfEq Λ (localFourierStrictPoint_comp k φ)).app
      (localFourierGlobalVanishingCycles ℓ ψ φ K) ≪≫
    L((localFourierStrictPoint k)^*⟦Λ⟧).mapIso (asIso Θ)
  let e₂ := pointStalkShiftIso Λ (localFourierChart k)
    (localFourierVanishingCycles ℓ ψ φ (localFourierInput ℓ V)) (localFourierStrictPoint k) 2
  exact ⟨(DerivedCategory.homologyFunctor _ (-1)).mapIso (G.mapIso e₁ ≪≫ e₂) ≪≫
    ((DerivedCategory.homologyFunctor _ 0).shiftIso (2 : ℤ) (-1) 1 (by norm_num)).app _⟩

/-- **The stalk at `(∞, ∞')` vanishes for a perverse input tame at infinity.** For `ψ ≠ 1` and
a perverse `K` whose degree `-1` cohomology at `η_∞` is tame, degree `-1` of the stalk of the
global vanishing cycles at `(∞, ∞')` is zero, by the chart comparison of Laumon's Lemme (2.4.2.1)
(iii) and the vanishing of `F^(∞,∞')` on tame inputs ((2.5.3)). -/
theorem isZero_infinityInfinity_globalStalk_of_isTame
    (hChart : LocalFourierChartComparisonStatement.{u})
    (hTame : LocalFourierTameVanishingStatement.{u})
    {ψ : AddChar k (PadicAlgCl ℓ)} (hψ : ψ ≠ 1) (K : Dᵇc((fourierLine k).left)⟦Λ⟧)
    (hK : letI : (fourierLine k).left.Over (Spec (.of k)) := ⟨(fourierLine k).hom⟩
      WeilComplex.IsCurvePerverse ((weilRealization k ℓ (fourierLine k)).obj K))
    (ht : IsTameEndLisse k ℓ ((lineEndCohomologyFunctor k ℓ .infinity (-1)).obj K)) :
    IsZero (pointStalkCohomology Λ (LocalFourierPhase.globalChart k .infinityInfinity)
      (localFourierGlobalVanishingCycles ℓ ψ .infinityInfinity K)
      (localFourierGlobalStrictPoint k .infinityInfinity) (-1)) := by
  obtain ⟨-, S, T, -, -, -⟩ := hChart k ℓ ψ .infinityInfinity
  obtain ⟨e⟩ := nonempty_globalStalk_iso_localFourierStalk ℓ ψ .infinityInfinity hChart K _
    (perverseInfinityRepresentative ℓ K hK)
  exact ((hTame k ℓ ψ hψ T).2 _ ht).2.2.2.of_iso e

end Vanishing

end Langlands.Henniart.Laumon
