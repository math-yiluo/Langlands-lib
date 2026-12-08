import Langlands.Correspondence.Laumon.LocalFourierOriginStalkMap
import Langlands.Correspondence.Laumon.OriginPhaseEquivariance

/-!
# The comparison of stalks at the origin is equivariant

`localFourierOriginStalkMapOf_comm`: the map `localFourierOriginStalkMapOf Θ` of stalks at the
origin of the chart at `∞'` intertwines the arithmetic action on degree `-1` of the global stalk
with the action defining `F^(0,∞')(V)` when `Θ` intertwines the actions on the strict local
special fibre (`IsLocalFourierChartEquivariant`). `localFourierOriginStalkMap_comm` is the case of
the chart comparison `localFourierChartComparison`.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry Pretriangulated MonoidalCategory
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Functor CategoryTheory.Obj

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived
attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian

namespace Langlands.Henniart.Laumon

section Equivariance

variable {k : Type u} [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]

local notation "Λ" => Profinite.padicAlgClRingObj ℓ

set_option maxHeartbeats 400000 in
/-- **The map of stalks at the origin is equivariant** when `Θ` intertwines the arithmetic
actions on the strict local special fibre: the naturality of the stalk actions along maps of stalk
complexes (`pointStalkAction_comp_pointComplexMap_pullback`) and their compatibility with the
shift (`pointStalkAction_shiftedChartAction`). -/
theorem localFourierOriginStalkMapOf_comm (ψ : AddChar k (PadicAlgCl ℓ))
    (S : VanishingCyclesMaps (endStrictRingHom k) (LocalFourierPhase.globalChart k .zeroInfinity))
    (T : LocalFourierSystem k)
    (K : Dᵇc((fourierLine k).left)⟦Λ⟧) (V : ProEtale.LisseSheaf ℓ (puncturedEnd k .zero))
    (Θ : L((strictChartSpecialMap (endStrictRingHom k) (localFourierGlobalChartMap k .zeroInfinity)
        (localFourierGlobalChartMap_comp k .zeroInfinity))^*⟦Λ⟧).obj
        (localFourierGlobalVanishingCycles ℓ ψ .zeroInfinity K) ⟶
      (vanishingCycles Λ (ι := endStrictRingHom k) (localFourierChart k)
        ((localFourierTraitKernel ℓ ψ .zeroInfinity).obj
          (D((puncturedEndToTrait k .zero)_!open⟦Λ⟧).obj (localFourierInput ℓ V)))) ⟦(2 : ℤ)⟧)
    (heq : IsLocalFourierChartEquivariant ℓ ψ .zeroInfinity S T K
        ((localFourierTraitKernel ℓ ψ .zeroInfinity).obj
          (D((puncturedEndToTrait k .zero)_!open⟦Λ⟧).obj (localFourierInput ℓ V))) Θ)
    (σ : Gal(endGenericClosure k/endField k)) :
    (DerivedCategory.homologyFunctor _ (-1)).map
        (localFourierGlobalStalkAction ℓ ψ .zeroInfinity S K σ) ≫
        localFourierOriginStalkMapOf ℓ ψ K V Θ =
      localFourierOriginStalkMapOf ℓ ψ K V Θ ≫ localFourierZeroInfinityAction ℓ ψ T V σ := by
  refine (heq σ).elim fun sq hsq => ?_
  have E1 := opaque_app% [pointStalkComplex, shiftedChartAction]
    (pointStalkAction_comp_pointComplexMap_pullback Λ _ _ _
      (shiftedChartAction Λ (T.1.act Λ _) 2)
      (S.act Λ ((localFourierGlobalKernelFunctor ℓ ψ .zeroInfinity).obj K))
      Θ (localFourierStrictPoint k) _ (localFourierStrictPoint_comp k .zeroInfinity) σ
      (strictRingGalois_comp_endStrictRingHom σ) sq
      (by opaque_cast [shiftedChartAction] hsq) (strictResidueGalois σ)
      (rationalStrictChartPoint_galois _ _ σ) (rationalStrictChartPoint_galois _ _ σ))
  have key := (homology_shift_intertwining_aux
      (Hm1 := DerivedCategory.homologyFunctor _ (-1)) (H1 := DerivedCategory.homologyFunctor _ 1)
      ((DerivedCategory.homologyFunctor _ 0).shiftIso (2 : ℤ) (-1) 1 (by norm_num)) _ _ _ _ _ E1
      (pointStalkAction_shiftedChartAction Λ _ _ (localFourierStrictPoint k) 2 σ
        (strictRingGalois_comp_endStrictRingHom σ) (strictResidueGalois σ)
        (rationalStrictChartPoint_galois _ _ σ)))
  unfold localFourierOriginStalkMapOf
  opaque_cast [localFourierZeroInfinityAction, localFourierStalkAction,
    localFourierGlobalStalkAction, rationalPointStalkAction, pointStalkComplex,
    pointStalkCohomology, localFourierStalk, localFourierZeroInfinity] key

/-- **The comparison of stalks at the origin is equivariant** when the chart comparison with `q`
intertwines the arithmetic actions on the strict local special fibre. -/
theorem localFourierOriginStalkMap_comm (ψ : AddChar k (PadicAlgCl ℓ))
    (S : VanishingCyclesMaps (endStrictRingHom k) (LocalFourierPhase.globalChart k .zeroInfinity))
    (T : LocalFourierSystem k) (bc : LocalFourierKernelIdentification ℓ ψ .zeroInfinity)
    (K : Dᵇc((fourierLine k).left)⟦Λ⟧) (V : ProEtale.LisseSheaf ℓ (puncturedEnd k .zero))
    (q : ((localFourierSourceRestriction ℓ .zeroInfinity).obj K) ⟦(-1 : ℤ)⟧ ⟶
      D((puncturedEndToTrait k .zero)_!open⟦Λ⟧).obj (localFourierInput ℓ V))
    (t : LocalFourierChartExchange ℓ ψ .zeroInfinity K)
    (θ : chartVanishingCycles Λ (localFourierChart k)
        ((localFourierLocalStrictKernel ℓ ψ .zeroInfinity V) ⟦(2 : ℤ)⟧) ⟶
      (chartVanishingCycles Λ (localFourierChart k)
        (localFourierLocalStrictKernel ℓ ψ .zeroInfinity V)) ⟦(2 : ℤ)⟧)
    (heq : IsLocalFourierChartEquivariant ℓ ψ .zeroInfinity S T K
        ((localFourierTraitKernel ℓ ψ .zeroInfinity).obj
          (D((puncturedEndToTrait k .zero)_!open⟦Λ⟧).obj (localFourierInput ℓ V)))
        (localFourierChartComparison ℓ ψ .zeroInfinity T bc K q t θ))
    (σ : Gal(endGenericClosure k/endField k)) :
    (DerivedCategory.homologyFunctor _ (-1)).map
        (localFourierGlobalStalkAction ℓ ψ .zeroInfinity S K σ) ≫
        localFourierOriginStalkMap ℓ ψ T bc K V q t θ =
      localFourierOriginStalkMap ℓ ψ T bc K V q t θ ≫ localFourierZeroInfinityAction ℓ ψ T V σ :=
  localFourierOriginStalkMapOf_comm ℓ ψ S T K V _ heq σ

end Equivariance

end Langlands.Henniart.Laumon
