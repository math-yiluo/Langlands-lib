import Langlands.Correspondence.Laumon.FourierFiniteCyclesExchangeThird

/-!
# The finite Fourier stalk restriction is invertible

The proper exchange gives an isomorphism on the cones of specialization. When the
vanishing cycles are supported at infinity, the counit of the projection of the special
fibre is an isomorphism after restriction to that point.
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

variable {k : Type u} [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
  {κ : Type u} [Field κ] [Algebra k κ]

local notation "Λ" => Profinite.padicAlgClRingObj ℓ
local notation "ι" => endStrictRingHom κ
local notation "f₀" => 𝟙 (Spec (CommRingCat.of (endRing κ)))
local notation "π[" a "]" =>
  fourierTraitProjection (finiteFourierProjection k) (finiteFourierTargetTrait k κ a)

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 80000 in
/-- The finite Fourier stalk restriction is invertible when trait restriction is invertible,
the exchange is a morphism of specialization triangles, and the restriction of the kernel
vanishing cycles to the affine source open is zero. -/
theorem isIso_finiteFourierStalkRestriction
    {T : VanishingCyclesMaps ι f₀}
    (hT : T.IsFunctorial) (ψ : AddChar k (PadicAlgCl ℓ)) (a : κ)
    (K : Dᵇc((fourierLine k).left)⟦Λ⟧) (t : FiniteFourierExchangeThird ℓ ψ a K)
    (hR : IsIso (finiteFourierTraitRestrictionMap ℓ ψ κ a K))
    (ht : IsFiniteFourierExchangeThird ℓ ψ a K t)
    (hC : IsZero (L(((finiteFourierAffineSpecialOpen k a).ι)^*⟦Λ⟧).obj
      (finiteFourierChartVanishingCycles ℓ ψ a K))) :
    IsIso (finiteFourierStalkRestriction ℓ T ψ a K t) := by
  have hComparison := isIso_map_of_isFunctorial hT Λ _
    (isIso_finiteFourierTargetComparison ℓ ψ a K hR)
  have hExchange := isIso_of_isFiniteFourierExchangeThird ℓ ψ a K t ht
  have hComposite := IsIso.comp_isIso' hComparison hExchange
  have hCounit := isIso_finiteFourierInfinityCounit k a Λ hC
  dsimp only [finiteFourierStalkRestriction]
  refine IsIso.comp_isIso' ?_ (IsIso.comp_isIso' ?_ ?_)
  · refine @Functor.map_isIso _ _ _ _ _ _ _ _ ?_
    exact hComposite
  · exact NatIso.hom_app_isIso _ _
  · exact hCounit

end Langlands.Henniart.Laumon
