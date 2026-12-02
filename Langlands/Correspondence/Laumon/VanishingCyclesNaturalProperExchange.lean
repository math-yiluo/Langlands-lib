import Langlands.Correspondence.Laumon.IsolatedNearbyCycles
import Langlands.Correspondence.Laumon.VanishingCycles

/-!
# Natural proper exchange of vanishing cycles on strict charts

The third component of the proper exchange of vanishing-cycles triangles must be
chosen coherently to compare the resulting functors and their arithmetic actions.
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

variable {k A : Type u} [Field k] [CommRing A] (ι : A →+* endStrictRing k)
  {X₁ X₂ : Scheme.{u}} {f₁ : X₁ ⟶ Spec (.of A)} {f₂ : X₂ ⟶ Spec (.of A)}
  (π : X₁ ⟶ X₂) (hπ : π ≫ f₂ = f₁)

/-- The square comparing the two projections from the strict charts to the arithmetic charts. -/
theorem strictChartProjectionSquare :
    CommSq (strictChartProjection ι f₁) (strictChartMap ι π hπ) π
      (strictChartProjection ι f₂) :=
  ⟨(strictChartMap_projection ι π hπ).symm⟩

/-- The map of special fibres commutes with the Galois automorphisms of the two strict charts. -/
theorem strictChartSpecialGaloisSquare (σ : Gal(endGenericClosure k/endField k))
    (hσ : (strictRingGalois σ).comp ι = ι) :
    CommSq (strictChartSpecialGalois f₁ σ hσ) (strictChartSpecialMap ι π hπ)
      (strictChartSpecialMap ι π hπ) (strictChartSpecialGalois f₂ σ hσ) := by
  constructor
  apply pullback.hom_ext
  · simp only [strictChartSpecialGalois, strictChartSpecialMap, pullback.map,
      Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc]
    have h : strictChartGalois f₁ σ hσ ≫ strictChartMap ι π hπ =
        strictChartMap ι π hπ ≫ strictChartGalois f₂ σ hσ := by
      apply pullback.hom_ext
      · simp [strictChartGalois, strictChartMap]
      · simp [strictChartGalois, strictChartMap]
    rw [h]
  · simp [strictChartSpecialGalois, strictChartSpecialMap]

variable (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]

local notation "c" => strictChartMap ι π hπ
local notation "cₛ" => strictChartSpecialMap ι π hπ
set_option hygiene false in
local notation "𝔻(" X ")" =>
  DerivedCategory (Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1}) (condensedRingObj Λ X))

/-- The type of a third component of an exchange of vanishing-cycles triangles. -/
abbrev VanishingCyclesExchangeThird (K : 𝔻(strictChart ι f₁)) :=
  chartVanishingCycles Λ f₂ (R((c)_*⟦Λ⟧).obj K) ⟶
    R((cₛ)_*⟦Λ⟧).obj (chartVanishingCycles Λ f₁ K)

/-- The map on vanishing cycles of an arithmetic complex after strict base change and exchange.
It goes from the vanishing cycles of the arithmetic direct image to the special-fibre direct
image of the vanishing cycles. -/
def vanishingCyclesArithmeticExchange (S₂ : VanishingCyclesMaps ι f₂)
    (t : ∀ K, VanishingCyclesExchangeThird ι π hπ Λ K) (B : 𝔻(X₁)) :
    vanishingCycles Λ f₂ (R((π)_*⟦Λ⟧).obj B) ⟶
      R((cₛ)_*⟦Λ⟧).obj (vanishingCycles Λ f₁ B) :=
  S₂.map Λ ((baseChangeMap Λ (strictChartProjectionSquare ι π hπ)).app B) ≫
    t (strictChartPullback Λ ι f₁ B)

/-- The exchange comes from the two leading components in the specialization square, is natural
for strict-chart complexes and is Galois-equivariant after the strict base change of arithmetic
complexes. The Galois action on the special-fibre direct image uses the base change map for
`strictChartSpecialGaloisSquare`. -/
def IsNaturalVanishingCyclesProperExchange (S₁ : VanishingCyclesMaps ι f₁)
    (S₂ : VanishingCyclesMaps ι f₂) (t : ∀ K, VanishingCyclesExchangeThird ι π hπ Λ K) : Prop :=
  (∀ K, ∃ θ, IsVanishingCyclesProperExchange Λ (traitNearbyModelMap ι π hπ)
    (traitNearbyModelMap ι π hπ).commSq_i K θ ∧ θ.hom₃ = t K) ∧
  (∀ {K K' : 𝔻(strictChart ι f₁)} (g : K ⟶ K'),
    S₂.map Λ (R((c)_*⟦Λ⟧).map g) ≫ t K' =
      t K ≫ R((cₛ)_*⟦Λ⟧).map (S₁.map Λ g)) ∧
  ∀ (B : 𝔻(X₁)) (σ : Gal(endGenericClosure k/endField k))
    (hσ : (strictRingGalois σ).comp ι = ι),
    L((strictChartSpecialGalois f₂ σ hσ)^*⟦Λ⟧).map
        (vanishingCyclesArithmeticExchange ι π hπ Λ S₂ t B) ≫
      (baseChangeMap Λ (strictChartSpecialGaloisSquare ι π hπ σ hσ)).app
        (vanishingCycles Λ f₁ B) ≫
      R((cₛ)_*⟦Λ⟧).map (S₁.act Λ B σ hσ) =
    S₂.act Λ (R((π)_*⟦Λ⟧).obj B) σ hσ ≫
      vanishingCyclesArithmeticExchange ι π hπ Λ S₂ t B

/-- A coherent form of the exchange in SGA 7 XIII (2.1.7.1) for the chosen cones of specialization.
If the induced map of strict charts is proper, there are systems on both charts and, at each
coefficient ring, a natural and Galois-equivariant family of third components. -/
def VanishingCyclesNaturalProperExchangeStatement : Prop :=
  ∀ (k : Type u) [Field k] (A : Type u) [CommRing A] (ι : A →+* endStrictRing k)
    (X₁ X₂ : Scheme.{u}) (f₁ : X₁ ⟶ Spec (.of A)) (f₂ : X₂ ⟶ Spec (.of A))
    (π : X₁ ⟶ X₂) (hπ : π ≫ f₂ = f₁) [IsProper (strictChartMap ι π hπ)],
    ∃ (S₁ : VanishingCyclesMaps ι f₁) (S₂ : VanishingCyclesMaps ι f₂),
      S₁.IsSystem ∧ S₂.IsSystem ∧
      ∀ (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ],
        ∃ t : ∀ K, VanishingCyclesExchangeThird ι π hπ Λ K,
          IsNaturalVanishingCyclesProperExchange ι π hπ Λ S₁ S₂ t

end Langlands.Henniart.Laumon
