import Langlands.Correspondence.Laumon.ChartVanishingMapExchange
import Langlands.Correspondence.Laumon.ChartVanishingShiftStatement
import Langlands.Correspondence.Laumon.LocalFourierKernelIdentificationProof
import Langlands.Correspondence.Laumon.LocalFourierChartWeaklyEtale
import Langlands.Correspondence.Laumon.VanishingCyclesMapsProof
import Langlands.Correspondence.Laumon.VanishingCyclesTriangleReduction
import Langlands.Correspondence.Laumon.NearbyGenericFibreProof
import Langlands.Tactic.KernelCongr
import Langlands.Correspondence.Laumon.VanishingBaseLineTwistSquare

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry Pretriangulated MonoidalCategory

open scoped CategoryTheory.Functor CategoryTheory.Obj

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived

attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian

namespace Langlands.Henniart.Laumon

open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing

open Langlands.CategoryTheory (FunctorialCone)

section System

variable {k : Type u} [Field k] {A : Type u} [CommRing A] {ι : A →+* endStrictRing k}
  {X : Scheme.{u}} (f : X ⟶ Spec (.of A))

/-- The functorial specialization cones of the strict chart with the arithmetic action and the
coefficient comparisons `chartConeCoefficient`. -/
abbrev chartConeSystemOf : VanishingCyclesConeSystem ι f :=
  chartConeSystem (ι := ι) f strictTraitGenericPointsWeaklyEtale.{u}
    (fun a _ K => chartConeCoefficient f strictTraitGenericPointsWeaklyEtale.{u} a K)

/-- The compatible system of maps on the chosen vanishing cycles of a strict chart. -/
def chartVanishingSystem : VanishingCyclesMaps ι f where
  map := (chartConeSystemOf f).toMaps.map
  act := (chartConeSystemOf f).toMaps.act
  coeff := (chartConeSystemOf f).toMaps.coeff
  generic Λ _ _ K := (Classical.choose (exists_chartVanishingTriangle_hom_algebraic Λ K
    (((nearbyGenericFibreComparison_spec.{u} k).2 Λ A ι X f).2.2.1 K))).hom₃

theorem chartVanishingSystem_isSystem : (chartVanishingSystem (ι := ι) f).IsSystem := by
  have hF : (chartVanishingSystem (ι := ι) f).IsFunctorial :=
    (chartConeSystemOf (ι := ι) f).toMaps_isFunctorial
  have hE : (chartVanishingSystem (ι := ι) f).IsEquivariant :=
    (chartConeSystemOf (ι := ι) f).toMaps_isEquivariant (chartConeSystem_isEquivariant f _ _)
  have hC : (chartVanishingSystem (ι := ι) f).IsCoefficientCompatible :=
    (chartConeSystemOf (ι := ι) f).toMaps_isCoefficientCompatible
      (chartConeSystem_isCoefficientCompatible f _)
  exact ⟨hF, hE, hC, VanishingCyclesMaps.isGenericCompatible_of nearbyGenericFibreComparison_spec
    _ hF hE hC (fun Λ _ _ K => ⟨_, (Classical.choose_spec (exists_chartVanishingTriangle_hom_algebraic
      Λ K (((nearbyGenericFibreComparison_spec.{u} k).2 Λ A ι X f).2.2.1 K))).1,
      (Classical.choose_spec (exists_chartVanishingTriangle_hom_algebraic
      Λ K (((nearbyGenericFibreComparison_spec.{u} k).2 Λ A ι X f).2.2.1 K))).2, rfl⟩)⟩

end System

/-- The diagram chase behind the equivariance of the local Fourier comparison: the exchange square
`hG`, the naturality square `hN` of the action and the shift square `hS` paste to the square of
the composite `x ≫ t ≫ θ`. -/
theorem localFourierComparison_chase {C D : Type*} {_ : Category C} {_ : Category D}
    (F : D ⥤ D) (G : C ⥤ D) (H : C ⥤ C) (q : G ⋙ F ≅ H ⋙ G) {P : C}
    {O₁ O₂ O₃ O₄ O₅ W : D} (aP : H.obj P ⟶ P) (x x' : G.obj P ⟶ O₁) (t : O₁ ⟶ O₄)
    (t₁ : O₁ ⟶ O₂) (t₂ : O₂ ⟶ O₃) (t₃ : O₃ ⟶ O₄) (θ : O₄ ⟶ O₅) (a₂ : F.obj O₂ ⟶ O₂)
    (a₃ : F.obj O₃ ⟶ O₃) (c : F.obj O₅ ⟶ W) (s : W ⟶ O₅)
    (hx : x = x') (ht : t = t₁ ≫ t₂ ≫ t₃)
    (hG : F.map x' ≫ F.map t₁ ≫ a₂ = q.hom.app P ≫ G.map aP ≫ x' ≫ t₁)
    (hN : F.map t₂ ≫ a₃ = a₂ ≫ t₂)
    (hS : F.map (t₃ ≫ θ) ≫ c ≫ s = a₃ ≫ t₃ ≫ θ) :
    F.map (x ≫ t ≫ θ) ≫ c ≫ s = q.hom.app P ≫ G.map aP ≫ x ≫ t ≫ θ := by
  subst hx ht
  simp only [Functor.map_comp, Category.assoc] at hS ⊢
  rw [hS, reassoc_of% hN, reassoc_of% hG]

/-- The compatible system on the local chart `T ×_k T' → T'` given by the chosen vanishing cycles
of the functorial specialization cones. -/
def localFourierChartSystem (k : Type u) [Field k] : LocalFourierSystem k :=
  ⟨chartVanishingSystem (localFourierChart k), chartVanishingSystem_isSystem _⟩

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

/-- The identification on the strict local chart is the identification of the pullback of the
strict global kernel with the strict local pullback, followed by the pullback of the kernel map
and the shift compatibility. -/
theorem localFourierStrictKernelIso_eq (bc : LocalFourierKernelIdentification ℓ ψ φ)
    (K : Dᵇc(A₀)⟦Λ⟧) {Y : DΛ[T₀]}
    (d : ((localFourierSourceRestriction ℓ φ).obj K) ⟦(-1 : ℤ)⟧ ⟶ Y) :
    localFourierStrictKernelIso ℓ ψ φ bc K d =
      strictChartMapPullbackHom Λ ιₜ
        (localFourierGlobalChartMap k φ) (localFourierGlobalChartMap_comp k φ)
        ((localFourierGlobalKernelFunctor ℓ ψ φ).obj K) ≫
      L((strictChartProjection ιₜ (localFourierChart k))^*⟦Λ⟧).map
        ((bc.app K).hom ≫ ((localFourierTraitKernel ℓ ψ φ).map d) ⟦(2 : ℤ)⟧') ≫
      (L((strictChartProjection ιₜ (localFourierChart k))^*⟦Λ⟧).commShiftIso (2 : ℤ)).hom.app
          ((localFourierTraitKernel ℓ ψ φ).obj Y) := by
  unfold localFourierStrictKernelIso strictChartMapPullbackHom
  assoc_kernel_congr

/-- The comparison is an isomorphism when the exchange, the shifted source map and the shift
comparison are. -/
theorem isIso_localFourierChartComparison (T : LocalFourierSystem k)
    (bc : LocalFourierKernelIdentification ℓ ψ φ) (K : Dᵇc(A₀)⟦Λ⟧) {Y : DΛ[T₀]}
    (d : ((localFourierSourceRestriction ℓ φ).obj K) ⟦(-1 : ℤ)⟧ ⟶ Y) [IsIso d]
    (t : LocalFourierChartExchange ℓ ψ φ K) [IsIso t.hom₃]
    (θ : chartVanishingCycles Λ (localFourierChart k)
        ((strictChartPullback Λ ιₜ (localFourierChart k) ((localFourierTraitKernel ℓ ψ φ).obj Y)) ⟦(2 : ℤ)⟧) ⟶
      (vanishingCycles Λ (ι := ιₜ) (localFourierChart k) ((localFourierTraitKernel ℓ ψ φ).obj Y)) ⟦(2 : ℤ)⟧)
    [IsIso θ] :
    IsIso (localFourierChartComparison ℓ ψ φ T bc K d t θ) := by
  have : IsIso (localFourierStrictKernelIso ℓ ψ φ bc K d) := by
    unfold localFourierStrictKernelIso
    infer_instance
  have := T.1.isIso_map T.2.1 Λ (localFourierStrictKernelIso ℓ ψ φ bc K d)
  unfold localFourierChartComparison
  infer_instance

set_option maxHeartbeats 1000000 in
/-- For a kernel identification, a map `d` of shifted source restrictions and the weakly étale
exchange of the chosen vanishing-cycles triangles, a shift comparison of the chosen local
vanishing cycles compatible with the actions yields a comparison intertwining the actions. -/
theorem exists_localFourierChartComparison (hSh : ChartVanishingShiftStatement.{u})
    (bc : LocalFourierKernelIdentification ℓ ψ φ) (K : Dᵇc(A₀)⟦Λ⟧) {Y : DΛ[T₀]}
    (d : ((localFourierSourceRestriction ℓ φ).obj K) ⟦(-1 : ℤ)⟧ ⟶ Y) [IsIso d]
    (t : LocalFourierChartExchange ℓ ψ φ K)
    (ht : t.hom₃ = chartVanishingMapExchange Λ ιₜ (localFourierGlobalChartMap k φ)
      (localFourierGlobalChartMap_comp k φ) strictTraitGenericPointsWeaklyEtale.{u}
      (localFourierGlobalStrictKernel ℓ ψ φ K)) :
    ∃ θ, IsChartVanishingShift Λ (localFourierChart k)
        (strictChartPullback Λ ιₜ (localFourierChart k) ((localFourierTraitKernel ℓ ψ φ).obj Y)) 2 θ ∧
      IsIso (localFourierChartComparison ℓ ψ φ (localFourierChartSystem k) bc K d t θ) ∧
      IsLocalFourierChartEquivariant ℓ ψ φ (chartVanishingSystem (φ.globalChart k))
        (localFourierChartSystem k) K ((localFourierTraitKernel ℓ ψ φ).obj Y)
        (localFourierChartComparison ℓ ψ φ (localFourierChartSystem k) bc K d t θ) := by
  have hSh' := hSh Λ ιₜ (localFourierChart k) ((localFourierTraitKernel ℓ ψ φ).obj Y) 2 even_two
  obtain ⟨θ, hθ, hθa⟩ := hSh'
  have : IsIso t.hom₃ := (congrArg (fun x => IsIso x) ht).mpr
    (isIso_chartVanishingMapExchange Λ ιₜ (localFourierGlobalChartMap k φ)
      (localFourierGlobalChartMap_comp k φ) strictTraitGenericPointsWeaklyEtale.{u}
      (localFourierGlobalStrictKernel ℓ ψ φ K))
  have : IsIso θ := hθ.1
  refine ⟨θ, hθ, isIso_localFourierChartComparison ℓ ψ φ _ bc K d t θ, fun σ => ?_⟩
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
/-- Laumon's Lemme (2.4.2.1), from a shift comparison of the chosen vanishing cycles of the strict
charts compatible with the arithmetic actions (`ChartVanishingShiftStatement`). The global and
local systems are those of the chosen vanishing cycles of the functorial specialization cones,
the kernel identification is `localFourierKernelIdentification` and the exchange is the weakly
étale exchange of the chosen vanishing-cycles triangles. -/
theorem localFourierChartComparison_of_shift (hSh : ChartVanishingShiftStatement.{u}) :
    LocalFourierChartComparisonStatement.{u} := by
  intro k _ _ ℓ _ _ ψ φ
  have hbc := localFourierKernelIdentification.{u} k ℓ ψ φ
  obtain ⟨bc⟩ := hbc
  refine ⟨weaklyEtale_localFourierGlobalChartMap k φ, chartVanishingSystem (φ.globalChart k),
    localFourierChartSystem k, bc, chartVanishingSystem_isSystem _, fun K => ?_⟩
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
  refine ⟨cast hT t, e₁, fun V e => ?_⟩
  exact exists_localFourierChartComparison ℓ ψ φ hSh bc K (e.shiftedSourceIso ℓ).hom (cast hT t) ht

end Langlands.Henniart.Laumon
