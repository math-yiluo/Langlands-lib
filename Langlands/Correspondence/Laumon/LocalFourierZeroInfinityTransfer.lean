import Langlands.Correspondence.Laumon.LocalFourierInfinityZeroTransfer
import Langlands.Correspondence.Laumon.LocalFourierGlobalMonodromyReduction
import Langlands.Correspondence.Laumon.InfiniteFourierZeroInfinityRestriction
import Langlands.Correspondence.Laumon.InfiniteFourierGmSingularPointsProof
import Langlands.Correspondence.Laumon.StationaryPhaseProof
import Langlands.Correspondence.Laumon.InfiniteFourierZeroInfinityEquivariance

/-!
# The local Fourier transform at `(0,∞')` as generic monodromy of the global transform

Under Laumon's Lemme (2.4.2.1), for a complex `K` on the affine line whose cohomology sheaves are
lisse on `𝔾_m`, that represents a lisse `V` at the origin, and whose global vanishing stalk at
`(∞, ∞')` vanishes in degree `-1`, the degree-one nearby stalk defining `F^(0,∞')(V)` is
equivariantly isomorphic to the degree `-1` stalk at the closed point of the identity-chart
nearby cycles at `∞'` of the compactified transform of `K`.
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

section Transfer

variable {k : Type u} [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
  (ψ : AddChar k (PadicAlgCl ℓ))

local notation "Λ" => Profinite.padicAlgClRingObj ℓ

/-- The arithmetic action on the degree `-1` stalk at the closed point of the identity-chart
nearby cycles at `∞'` of the compactified transform of `K`, through the canonical action
`nearbyCyclesAction`: the generic monodromy of the transform at `∞'`. -/
abbrev infiniteFourierTargetNearbyStalkAction (K : Dᵇc((fourierLine k).left)⟦Λ⟧)
    (σ : Gal(endGenericClosure k/endField k)) :=
  (DerivedCategory.homologyFunctor (ModuleCat.{u + 1} (MonObj.Γ Λ)) (-1)).map
    (rationalPointStalkAction Λ (infiniteFourierTargetNearbyCycles ℓ ψ K)
      (nearbyCyclesAction Λ (𝟙 (Spec (.of (endRing k)))) (infiniteFourierTargetComplex ℓ ψ K))
      (Spec.map (CommRingCat.ofHom (endResidue k))) (Category.comp_id _) σ)

set_option maxHeartbeats 800000 in
/-- **The `(0,∞')` transfer.** Assume Laumon's Lemme (2.4.2.1). Let `K` be a complex on the
affine line whose cohomology sheaves are lisse on `𝔾_m`, with a representative `e` of `V` at
`(0,∞')`, and whose global vanishing stalk at `(∞, ∞')` vanishes in degree `-1`. Then the
degree-one nearby stalk defining `F^(0,∞')(V)` is equivariantly isomorphic to the degree `-1`
stalk at the closed point of the identity-chart nearby cycles at `∞'` of the compactified
transform of `K`, with the canonical action. -/
theorem localFourierZeroInfinityNearby_isEquivariantlyIsomorphic_of_representative
    (hChart : LocalFourierChartComparisonStatement.{u}) (hψ : ψ ≠ 1)
    (K : Dᵇc((fourierLine k).left)⟦Λ⟧) (V : ProEtale.LisseSheaf ℓ (puncturedEnd k .zero))
    (e : LocalFourierRepresentative ℓ K V .zeroInfinity)
    (hU : ∀ n : ℤ, IsAdicLisseSheaf (((gmOpen k).ι)^*ᵃ[ℓ].obj
      (curveCohomologySheaf ℓ (fourierLine k).left K n)))
    (hz : IsZero (pointStalkCohomology Λ (LocalFourierPhase.globalChart k .infinityInfinity)
      (localFourierGlobalVanishingCycles ℓ ψ .infinityInfinity K)
      (localFourierGlobalStrictPoint k .infinityInfinity) (-1))) :
    IsEquivariantlyIsomorphic
      (localFourierNearbyStalkAction ℓ ψ .zeroInfinity (localFourierInput ℓ V))
      (infiniteFourierTargetNearbyStalkAction ℓ ψ K) := by
  obtain ⟨-, S, T, bc, hS, hK⟩ := hChart k ℓ ψ .zeroInfinity
  obtain ⟨t, -, hV⟩ := hK K
  obtain ⟨θ, -, hIso, hEq⟩ := hV V e
  obtain ⟨S₀, hS₀, hSP⟩ := (fourierInfinityStationaryPhase k ℓ ψ hψ).2
  have hK₀ := hSP K
  obtain ⟨hlim⟩ := (hK₀.2.1 (gmOpen k) hU).2
  have h := isIso_homology_infiniteFourierStalkRestriction_zeroInfinity
    infiniteFourierGmSingularPoints hlim (isZero_infiniteFourierChartStalk_infinityInfinity hz)
  have hcan := localFourierGlobalStalkAction_zeroInfinity_eq (ψ := ψ) S₀ S hS₀.2.1 hS.2.1 K hK₀.1
  have h₁ := localFourierNearbyStalkAction_isEquivariantlyIsomorphic_global ℓ ψ .zeroInfinity S T
    K V _ hIso hEq
  have h₂ : IsEquivariantlyIsomorphic
      (fun σ => (DerivedCategory.homologyFunctor (ModuleCat.{u + 1} (MonObj.Γ Λ)) (-1)).map
        (rationalPointStalkAction Λ (infiniteFourierTargetNearbyCycles ℓ ψ K)
          (nearbyCyclesAction Λ (𝟙 (Spec (.of (endRing k)))) (infiniteFourierTargetComplex ℓ ψ K))
          (Spec.map (CommRingCat.ofHom (endResidue k))) (Category.comp_id _) σ))
      (fun σ => (DerivedCategory.homologyFunctor (ModuleCat.{u + 1} (MonObj.Γ Λ)) (-1)).map
        (localFourierGlobalStalkAction ℓ ψ .zeroInfinity S K σ)) :=
    ⟨zeroInfinityStalkRestrictionIso h, zeroInfinityStalkRestrictionIso_comm hK₀ hcan h⟩
  exact h₁.trans h₂.symm

end Transfer

end Langlands.Henniart.Laumon
