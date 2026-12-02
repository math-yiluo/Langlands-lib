import Langlands.Correspondence.Laumon.StationaryPhase
import Langlands.Correspondence.Laumon.StrictChartFibreSquares
import Langlands.Correspondence.Laumon.VanishingCyclesAdicProperExchangeComponents

/-!
# Nearby-cycles exchange on the Fourier chart at infinity

The strict projection is proper and the squares on its special and geometric generic fibres
are cartesian. The prescribed pushforward exchange is an isomorphism at the shifted extended
kernel by proper base change. The map from nearby to vanishing cycles is an isomorphism when the
special restriction of the kernel is zero.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry Pretriangulated
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Functor CategoryTheory.Obj

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived
attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian

namespace Langlands.Henniart.Laumon

section Triangle

variable {k : Type u} [Field k]
  (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]
  {A : Type u} [CommRing A] {ι : A →+* endStrictRing k} {X : Scheme.{u}}
  (f : X ⟶ Spec (.of A))

/-- The second arrow of the vanishing-cycles triangle is an isomorphism if the special
restriction is zero. -/
theorem isIso_chartVanishingTriangle_mor₂_of_isZero
    (K : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology (strictChart ι f))
      Ab.{u + 1}) (condensedRingObj Λ (strictChart ι f))))
    (hK : IsZero (L(((traitNearbyModel ι f).i)^*⟦Λ⟧).obj K)) :
    IsIso (chartVanishingTriangle Λ f K).mor₂ :=
  (Triangle.isZero₁_iff_isIso₂ _ (chosenCoconeTriangle_distinguished _)).1 hK

end Triangle

section ChartSquares

/-- The base change `X₁ ×_S T ⟶ X₂ ×_S T` of a morphism `m : X₁ ⟶ X₂` over `S` along
`q : T ⟶ S` is the base change of `m` along the projection `X₂ ×_S T ⟶ X₂`. -/
theorem isPullback_pullback_map_fst {C : Type*} [Category C] [HasPullbacks C]
    {X₁ X₂ S T : C} {a₁ : X₁ ⟶ S} {a₂ : X₂ ⟶ S}
    (q : T ⟶ S) (m : X₁ ⟶ X₂) (hm : m ≫ a₂ = a₁) :
    IsPullback (pullback.fst a₁ q)
      (pullback.map a₁ q a₂ q m (𝟙 T) (𝟙 S) (by rw [Category.comp_id, hm])
        (by rw [Category.comp_id, Category.id_comp])) m (pullback.fst a₂ q) := by
  subst hm
  refine (IsPullback.of_right ?_ (pullback.lift_fst _ _ _)
    (IsPullback.of_hasPullback a₂ q).flip).flip
  have h : pullback.map (m ≫ a₂) q a₂ q m (𝟙 T) (𝟙 S) (by rw [Category.comp_id])
      (by rw [Category.comp_id, Category.id_comp]) ≫ pullback.snd a₂ q =
      pullback.snd (m ≫ a₂) q := by
    rw [pullback.lift_snd, Category.comp_id]
  rw [h]
  exact (IsPullback.of_hasPullback _ _).flip

end ChartSquares

section Exchange

variable {k : Type u} [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]

local notation "Λ" => Profinite.padicAlgClRingObj ℓ
local notation "f" => fourierTraitProjection (infiniteFourierProjection k) (infiniteFourierTargetTrait k)
local notation "ι" => endStrictRingHom k

/-- The shift and both pullbacks of the extended kernel preserve bounded constructibility. -/
theorem boundedConstructible_infiniteFourierChartKernel (ψ : AddChar k (PadicAlgCl ℓ))
    (K : Dᵇc((fourierLine k).left)⟦Λ⟧) :
    boundedConstructible (condensedRingObj Λ (strictChart ι f))
      (strictChartPullback Λ ι f (infiniteFourierChartKernel ℓ ψ K)) :=
  boundedConstructible_leftDerivedUpperStar_obj_of_scheme _ _ _
    (boundedConstructible_leftDerivedUpperStar_obj_of_scheme _ _ _
      ((boundedConstructible _).le_shift (1 : ℤ) _ ((extendedFourierKernel k ℓ ψ).obj K).property))

/-- Proper exchange of nearby cycles at the strict pullback of the chart kernel. -/
theorem isIso_infiniteFourierPushforwardExchange
    (ψ : AddChar k (PadicAlgCl ℓ)) (K : Dᵇc((fourierLine k).left)⟦Λ⟧) :
    IsIso (((infiniteFourierChartModelMap k).pushforwardExchange Λ).app
      (strictChartPullback Λ ι f (infiniteFourierChartKernel ℓ ψ K))) := by
  have hi := isPullback_strictChartSpecialMap ι f (Category.comp_id f)
  have hε := isPullback_traitNearbyGenericMap ι f (Category.comp_id f)
  exact (isIso_properExchange_components_padicAlgCl ℓ
    (φ := infiniteFourierChartModelMap k) rfl hi hε _
    (boundedConstructible_infiniteFourierChartKernel ℓ ψ K)).2

/-- The vanishing of the special restriction from chart acyclicity identifies nearby cycles
with vanishing cycles at the strict pullback of the chart kernel. -/
theorem isIso_infiniteFourierChartVanishingTriangle_mor₂
    (hA : InfiniteFourierChartAcyclicityStatement.{u})
    (ψ : AddChar k (PadicAlgCl ℓ)) (hψ : ψ ≠ 1) (K : Dᵇc((fourierLine k).left)⟦Λ⟧) :
    IsIso (chartVanishingTriangle Λ f
      (strictChartPullback Λ ι f (infiniteFourierChartKernel ℓ ψ K))).mor₂ :=
  isIso_chartVanishingTriangle_mor₂_of_isZero Λ f _ ((hA k).2 ℓ ψ hψ K).1

end Exchange

/-- The special restriction in the chart acyclicity statement gives the first isomorphism
condition of stationary phase at infinity, for every input complex. -/
def InfiniteFourierNearbyToVanishingReductionStatement : Prop :=
  InfiniteFourierChartAcyclicityStatement.{u} →
    ∀ (k : Type u) [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
      (ψ : AddChar k (PadicAlgCl ℓ)), ψ ≠ 1 →
      ∀ (K : Dᵇc((fourierLine k).left)⟦Profinite.padicAlgClRingObj ℓ⟧),
        let Λ := Profinite.padicAlgClRingObj ℓ
        let ι := endStrictRingHom k
        let f := fourierTraitProjection (infiniteFourierProjection k) (infiniteFourierTargetTrait k)
        IsIso (chartVanishingTriangle Λ f
          (strictChartPullback Λ ι f (infiniteFourierChartKernel ℓ ψ K))).mor₂

/-- The nearby-to-vanishing isomorphism in stationary phase follows from chart acyclicity. -/
theorem infiniteFourierNearbyToVanishingReduction :
    InfiniteFourierNearbyToVanishingReductionStatement.{u} := by
  intro hA k _ _ ℓ _ _ ψ hψ K
  exact isIso_infiniteFourierChartVanishingTriangle_mor₂ ℓ hA ψ hψ K

end Langlands.Henniart.Laumon
