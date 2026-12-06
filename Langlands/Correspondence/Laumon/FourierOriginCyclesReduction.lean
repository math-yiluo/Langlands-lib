import Langlands.Correspondence.Laumon.FourierLissityReduction
import Langlands.Correspondence.Laumon.FourierOriginCyclesInputs
import Langlands.Correspondence.Laumon.OriginSpecializationLisseLift

/-! # Reduction of the natural vanishing-cycles comparison at the Fourier origin -/

noncomputable section

universe u v w

open CategoryTheory AlgebraicGeometry
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Functor CategoryTheory.Obj

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived
attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian
attribute [local instance] Langlands.LocalField.Laurent.valuativeRel

namespace Langlands.Henniart.Laumon

local notation "Λ" => Profinite.padicAlgClRingObj

/-- The finite-chart comparison at zero in Laumon (1987), (2.3.2.1) (iii), for a
lisse representative of the shifted arithmetic generic specialization cone of the
Fourier transform. One chart system works for all input functors with perverse
values. The linear identifications intertwine the Galois action and commute with
the maps induced by the input functor. -/
def FourierOriginFiniteChartComparisonStatement : Prop :=
  ∀ (k : Type u) [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
    (ψ : AddChar k (PadicAlgCl ℓ)), ψ ≠ 1 →
    ∃ S : VanishingCyclesMaps (endStrictRingHom k) (finiteFourierOriginChart k), S.IsSystem ∧
      ∀ (C : Type v) [Category.{w} C] (K : C ⥤ Dᵇc((fourierLine k).left)⟦Λ ℓ⟧),
        (∀ X : C, letI : (fourierLine k).left.Over (Spec (.of k)) := ⟨(fourierLine k).hom⟩;
          WeilComplex.IsCurvePerverse ((weilRealization k ℓ (fourierLine k)).obj (K.obj X))) →
        ∀ (V : C ⥤ LocalFourierEndLisse k ℓ .zero),
          (V ⋙ originLisseInput k ℓ ≅
            K ⋙ boundedConstructibleArithmeticFourier k ℓ ψ ⋙ originShiftedGenericCone k ℓ) →
          ∃ θ : ∀ X : C,
            fieldMonodromyRepresentation ℓ (endField k) (endGenericClosure k) (V.obj X) ≃ₗ[PadicAlgCl ℓ]
              (localFourierStalkScalars ℓ).obj (finiteFourierOriginStalk ℓ ψ (K.obj X)),
            (∀ X : C, IsLocalFourierStalkIdentification ℓ
              (finiteFourierOriginStalkAction ℓ ψ S (K.obj X))
              (fieldMonodromyRepresentation ℓ (endField k) (endGenericClosure k) (V.obj X)) (θ X)) ∧
            ∀ (X Y : C) (g : X ⟶ Y) x,
              θ Y (lisseStalkMap ℓ (endField k) (endGenericClosure k) (V.map g) x) =
                ((localFourierStalkScalars ℓ).map
                  (finiteFourierOriginStalkMap ℓ ψ S (K.map g))).hom (θ X x)

/-- The generic cone concentration for perverse complexes and the natural finite-chart
comparison for the degree-zero lisse representative suffice for the specialization
triangle and identification at the Fourier origin. -/
def FourierOriginVanishingCyclesReduction : Prop :=
  CurvePerverseOriginGenericConeStatement.{u} →
    FourierOriginFiniteChartComparisonStatement.{u, v, w} →
    FourierOriginVanishingCyclesStatement.{u, v, w}

set_option maxHeartbeats 2000000 in
theorem fourierOriginVanishingCyclesReduction : FourierOriginVanishingCyclesReduction.{u, v, w} := by
  intro hdeg hchart k _ _ ℓ _ _ ψ hψ
  obtain ⟨S, hS, hcompare⟩ := hchart k ℓ ψ hψ
  refine ⟨S, hS, fun C _ K hK => ?_⟩
  let F := boundedConstructibleArithmeticFourier k ℓ ψ
  obtain ⟨V, e, q, ht⟩ := exists_originSpecializationLisseLift k ℓ hdeg
    (K ⋙ F)
    (fun X => isCurvePerverse_boundedConstructibleArithmeticFourier k ℓ ψ hψ (K.obj X) (hK X))
  obtain ⟨θ, hθ, hn⟩ := hcompare C K hK V
    (e ≪≫ Functor.associator K F (originShiftedGenericCone k ℓ))
  exact ⟨V, q, θ, ht, hθ, hn⟩

end Langlands.Henniart.Laumon
