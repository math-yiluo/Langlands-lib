import Langlands.Correspondence.Laumon.LocalFourierChartComparisonReduction
import Langlands.Correspondence.Laumon.ChartVanishingShiftProof
import Langlands.Correspondence.Laumon.LocalFourierOriginPhaseInputs

/-!
# Laumon's chart comparison for an arbitrary morphism of source complexes

This file proves `LocalFourierChartFunctorialComparisonStatement`: the form of Laumon 1987,
Lemme (2.4.2.1), printed p. 162, in which the identification of the shifted source restriction is
replaced by an arbitrary morphism `d : R(K)[-1] ⟶ Y` of complexes on the source trait, with the
functoriality of the vanishing cycles of SGA 7 XIII (2.1.1)–(2.1.2), printed pp. 98–100.

The global and local systems are the chosen vanishing cycles of the functorial specialization
cones (`chartVanishingSystem`, `localFourierChartSystem`), the kernel identification is
`localFourierKernelIdentification`, the exchange is the weakly étale exchange of the chosen
vanishing-cycles triangles and the shift comparison is the one of `chartVanishingShift`. The
equivariance of the comparison `t ≫ T(κ_d) ≫ θ` pastes three squares: the exchange square
`chartVanishingMapExchange_galois`, the naturality of the action of the local system along
`(bc.app K).hom ≫ (k_Y(d))[2]`, where `k_Y(d) = (localFourierTraitKernel ℓ ψ φ).map d`, and the
action square of `θ`. None of them uses that `d` is invertible.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry Pretriangulated MonoidalCategory

open scoped CategoryTheory.Functor CategoryTheory.Obj

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived

attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian

namespace Langlands.Henniart.Laumon

open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing

section Comparison

variable {k : Type u} [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]

local notation "Λ" => Profinite.padicAlgClRingObj ℓ
local notation "ιₜ" => endStrictRingHom k
local notation "DΛ[" X "]" => DerivedCategory (CategoryTheory.Mod
  (Sheaf (Scheme.ProEt.topology X) Ab) (condensedRingObj Λ X))
local notation "A₀" => affineLine k
local notation "T₀" => endTrait k FourierEnd.zero

variable (ψ : AddChar k (PadicAlgCl ℓ)) (φ : LocalFourierPhase)

attribute [local instance] weaklyEtale_localFourierGlobalChartMap

set_option maxHeartbeats 1000000 in
/-- **Equivariance of the chart comparison for every morphism of source complexes.** For a kernel
identification `bc`, an input `K`, a complex `Y` on the source trait and the weakly étale
exchange `t` of the chosen vanishing-cycles triangles, the shift comparison `θ` of
`chartVanishingShift` makes the comparison `localFourierChartComparison` induced by every
morphism `d : R(K)[-1] ⟶ Y` intertwine the arithmetic actions. -/
theorem exists_localFourierChartFunctorialComparison
    (bc : LocalFourierKernelIdentification ℓ ψ φ) (K : Dᵇc(A₀)⟦Λ⟧) (Y : DΛ[T₀])
    (t : LocalFourierChartExchange ℓ ψ φ K)
    (ht : t.hom₃ = chartVanishingMapExchange Λ ιₜ (localFourierGlobalChartMap k φ)
      (localFourierGlobalChartMap_comp k φ) strictTraitGenericPointsWeaklyEtale.{u}
      (localFourierGlobalStrictKernel ℓ ψ φ K)) :
    ∃ θ, IsChartVanishingShift Λ (localFourierChart k)
        (strictChartPullback Λ ιₜ (localFourierChart k) ((localFourierTraitKernel ℓ ψ φ).obj Y)) 2 θ ∧
      ∀ d : ((localFourierSourceRestriction ℓ φ).obj K) ⟦(-1 : ℤ)⟧ ⟶ Y,
        IsLocalFourierChartEquivariant ℓ ψ φ (chartVanishingSystem (φ.globalChart k))
          (localFourierChartSystem k) K ((localFourierTraitKernel ℓ ψ φ).obj Y)
          (localFourierChartComparison ℓ ψ φ (localFourierChartSystem k) bc K d t θ) := by
  have hSh' := chartVanishingShift Λ ιₜ (localFourierChart k)
    ((localFourierTraitKernel ℓ ψ φ).obj Y) 2 even_two
  obtain ⟨θ, hθ, hθa⟩ := hSh'
  refine ⟨θ, hθ, fun d σ => ?_⟩
  have hσ := strictRingGalois_comp_endStrictRingHom σ
  refine ⟨(strictChartSpecialGaloisSquare ιₜ (localFourierGlobalChartMap k φ)
    (localFourierGlobalChartMap_comp k φ) σ hσ).flip, ?_⟩
  have hG := chartVanishingMapExchange_galois Λ ιₜ (localFourierGlobalChartMap k φ)
    (localFourierGlobalChartMap_comp k φ) strictTraitGenericPointsWeaklyEtale.{u} σ hσ
    ((localFourierGlobalKernelFunctor ℓ ψ φ).obj K)
  have hN := (chartConeSystemOf (ι := ιₜ) (localFourierChart k)).toMaps_act_naturality
    (chartConeSystem_isEquivariant _ _ _) Λ
    ((bc.app K).hom ≫ ((localFourierTraitKernel ℓ ψ φ).map d) ⟦(2 : ℤ)⟧') σ hσ
  have hF := (localFourierChartSystem k).2.1
  have hmap : (localFourierChartSystem k).1.map Λ (localFourierStrictKernelIso ℓ ψ φ bc K d) =
      (localFourierChartSystem k).1.map Λ (strictChartMapPullbackHom Λ ιₜ
        (localFourierGlobalChartMap k φ) (localFourierGlobalChartMap_comp k φ)
        ((localFourierGlobalKernelFunctor ℓ ψ φ).obj K)) ≫
      (localFourierChartSystem k).1.map Λ (L((strictChartProjection ιₜ (localFourierChart k))^*⟦Λ⟧).map
        ((bc.app K).hom ≫ ((localFourierTraitKernel ℓ ψ φ).map d) ⟦(2 : ℤ)⟧')) ≫
      (localFourierChartSystem k).1.map Λ
        ((L((strictChartProjection ιₜ (localFourierChart k))^*⟦Λ⟧).commShiftIso (2 : ℤ)).hom.app
          ((localFourierTraitKernel ℓ ψ φ).obj Y)) :=
    (congrArg ((localFourierChartSystem k).1.map Λ) (localFourierStrictKernelIso_eq ℓ ψ φ bc K d)).trans
    ((hF.2.2 Λ _ _).trans (congrArg (_ ≫ ·) (hF.2.2 Λ _ _)))
  hkapply @localFourierComparison_chase using ht, hmap, hG, hN, hθa σ hσ

end Comparison

set_option maxHeartbeats 400000 in
/-- **Laumon's chart comparison for an arbitrary morphism of source complexes** (Laumon 1987,
Lemme (2.4.2.1); SGA 7 XIII (2.1.1)–(2.1.2)). The global and local systems are those of the
chosen vanishing cycles of the functorial specialization cones, the kernel identification is
`localFourierKernelIdentification`, the exchange is the weakly étale exchange of the chosen
vanishing-cycles triangles and the shift comparison is that of `chartVanishingShift`. -/
theorem localFourierChartFunctorialComparison :
    LocalFourierChartFunctorialComparisonStatement.{u} := by
  intro k _ _ ℓ _ _ ψ φ
  have hbc := localFourierKernelIdentification.{u} k ℓ ψ φ
  obtain ⟨bc⟩ := hbc
  refine ⟨chartVanishingSystem (φ.globalChart k), localFourierChartSystem k, bc,
    chartVanishingSystem_isSystem _, fun K => ?_⟩
  have := weaklyEtale_localFourierGlobalChartMap k φ
  have hex := exists_chartVanishingTriangle_mapExchange (Profinite.padicAlgClRingObj ℓ)
    (endStrictRingHom k) (localFourierGlobalChartMap k φ) (localFourierGlobalChartMap_comp k φ)
    strictTraitGenericPointsWeaklyEtale.{u} (localFourierGlobalStrictKernel ℓ ψ φ K)
  obtain ⟨t, ht₁, ht₂, ht₃⟩ := hex
  have h₃ := (congrArg (fun x => IsIso x) ht₃).mpr
    (isIso_chartVanishingMapExchange (Profinite.padicAlgClRingObj ℓ) (endStrictRingHom k)
      (localFourierGlobalChartMap k φ) (localFourierGlobalChartMap_comp k φ)
      strictTraitGenericPointsWeaklyEtale.{u} (localFourierGlobalStrictKernel ℓ ψ φ K))
  -- the exchange's type, as instantiated, writes the base of the global chart as `endTrait`
  have hT : type_of% t = LocalFourierChartExchange ℓ ψ φ K := by kexact (Eq.refl (type_of% t))
  have e₁ : IsLocalFourierChartExchange ℓ ψ φ K (cast hT t) := by
    refine ⟨?_, ?_, ?_⟩
    · kexact ht₁
    · kexact ht₂
    · kexact h₃
  have ht : (cast hT t).hom₃ = chartVanishingMapExchange (Profinite.padicAlgClRingObj ℓ)
      (endStrictRingHom k) (localFourierGlobalChartMap k φ) (localFourierGlobalChartMap_comp k φ)
      strictTraitGenericPointsWeaklyEtale.{u} (localFourierGlobalStrictKernel ℓ ψ φ K) := by
    kexact ht₃
  exact ⟨cast hT t, e₁, fun Y =>
    exists_localFourierChartFunctorialComparison ℓ ψ φ bc K Y (cast hT t) ht⟩

end Langlands.Henniart.Laumon
