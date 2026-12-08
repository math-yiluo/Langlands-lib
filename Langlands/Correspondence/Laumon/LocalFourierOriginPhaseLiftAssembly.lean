import Langlands.Correspondence.Laumon.LocalFourierOriginChartNaturality
import Langlands.Correspondence.Laumon.LocalFourierOriginStalkIso
import Langlands.Correspondence.Laumon.LocalFourierOriginStalkEquivariance
import Langlands.Correspondence.Laumon.LocalFourierPerverseInfinityStalk
import Langlands.Correspondence.Laumon.LocalFourierGlobalMonodromyReduction
import Langlands.Correspondence.Laumon.LocalFourierOriginPhaseLiftInputs
import Langlands.Correspondence.Laumon.LocalFourierOriginPhaseLift
import Langlands.Correspondence.Laumon.StationaryPhaseProof
import Langlands.Correspondence.Laumon.InfiniteChartLisseVanishingProof
import Langlands.Correspondence.Laumon.LocalFourierLisseLiftProperties

/-!
# Assembly of the finite-origin phase lift

`localFourierOriginPhaseLift_of_chartNaturality`: the inputs of
`LocalFourierOriginPhaseLiftReductionStatement`, together with the pointwise naturality of the
chart comparison at `(0, ∞')`, give the lisse lift `IsLocalFourierLisseLift` of the
finite-origin phase. The identification of an object `X` is the composite of the natural
identification of the generic monodromy at `∞'` with the nearby stalk, the restriction of the
nearby stalk to the stalk at `(0, ∞')` and the comparison of stalks at the origin.
-/

noncomputable section

universe u v w

open CategoryTheory Limits AlgebraicGeometry Pretriangulated MonoidalCategory
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Functor CategoryTheory.Obj

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived
attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian

namespace Langlands.Henniart.Laumon

section Squares

/-- Pasting two commutative squares. -/
theorem paste_squares {𝒞 : Type*} [Category 𝒞] {A₁ A₂ B₁ B₂ C₁ C₂ : 𝒞} {n : A₁ ⟶ A₂}
    {r₁ : A₁ ⟶ B₁} {r₂ : A₂ ⟶ B₂} {m : B₁ ⟶ B₂} {d₁ : B₁ ⟶ C₁} {d₂ : B₂ ⟶ C₂} {s : C₁ ⟶ C₂}
    (h₁ : r₁ ≫ m = n ≫ r₂) (h₂ : m ≫ d₂ = d₁ ≫ s) : n ≫ r₂ ≫ d₂ = r₁ ≫ d₁ ≫ s := by
  rw [← reassoc_of% h₁, h₂]

/-- Pasting two commutative squares, with the last edge replaced by an equal morphism. -/
theorem paste_squares_of_eq {𝒞 : Type*} [Category 𝒞] {A₁ A₂ B₁ B₂ C₁ C₂ : 𝒞} {n : A₁ ⟶ A₂}
    {r₁ : A₁ ⟶ B₁} {r₂ : A₂ ⟶ B₂} {m : B₁ ⟶ B₂} {d₁ : B₁ ⟶ C₁} {d₂ : B₂ ⟶ C₂} {s s' : C₁ ⟶ C₂}
    (h₁ : r₁ ≫ m = n ≫ r₂) (h₂ : m ≫ d₂ = d₁ ≫ s) (hs : s = s') :
    n ≫ r₂ ≫ d₂ = r₁ ≫ d₁ ≫ s' := by
  subst hs
  exact paste_squares h₁ h₂

/-- A commutative square of complexes over `Spec F` gives a commutative square of the degree-`n`
cohomology of their stalk complexes. -/
theorem homology_pointComplexMap_square (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1})
    [MonObj Λ] [IsCommMonObj Λ] {F : Type u} [CommRing F]
    {W X Y Z : DerivedCategory (CategoryTheory.Mod
      (Sheaf (Scheme.ProEt.topology (Spec (.of F))) Ab.{u + 1}) (condensedRingObj Λ (Spec (.of F))))}
    {a : W ⟶ X} {b : X ⟶ Z} {c : W ⟶ Y} {d : Y ⟶ Z} (h : a ≫ b = c ≫ d) (n : ℤ) :
    (DerivedCategory.homologyFunctor _ n).map (pointComplexMap Λ a) ≫
        (DerivedCategory.homologyFunctor _ n).map (pointComplexMap Λ b) =
      (DerivedCategory.homologyFunctor _ n).map (pointComplexMap Λ c) ≫
        (DerivedCategory.homologyFunctor _ n).map (pointComplexMap Λ d) := by
  simp only [pointComplexMap, ← Functor.map_comp, h]

/-- Composing identifications `θᵢ` with the scalar extensions of isomorphisms `ρᵢ` preserves
naturality: if `θ₂ ∘ f = a ∘ θ₁` and `a ≫ ρ₂ = ρ₁ ≫ b`, then the composites intertwine `f` and
`b`. -/
theorem stalkIdentification_trans_naturality (ℓ : ℕ) [Fact ℓ.Prime] {W₁ W₂ : Type*}
    [AddCommGroup W₁] [Module (PadicAlgCl ℓ) W₁] [AddCommGroup W₂] [Module (PadicAlgCl ℓ) W₂]
    {M₁ M₂ N₁ N₂ : ModuleCat.{u + 1} (MonObj.Γ (Profinite.padicAlgClRingObj.{u} ℓ))}
    (θ₁ : W₁ ≃ₗ[PadicAlgCl ℓ] (localFourierStalkScalars ℓ).obj M₁)
    (θ₂ : W₂ ≃ₗ[PadicAlgCl ℓ] (localFourierStalkScalars ℓ).obj M₂)
    (ρ₁ : M₁ ≅ N₁) (ρ₂ : M₂ ≅ N₂) (f : W₁ → W₂) (a : M₁ ⟶ M₂) (b : N₁ ⟶ N₂)
    (hθ : ∀ x, θ₂ (f x) = ((localFourierStalkScalars ℓ).map a).hom (θ₁ x))
    (hsq : a ≫ ρ₂.hom = ρ₁.hom ≫ b) (x : W₁) :
    (θ₂ ≪≫ₗ ((localFourierStalkScalars ℓ).mapIso ρ₂).toLinearEquiv) (f x) =
      ((localFourierStalkScalars ℓ).map b).hom
        ((θ₁ ≪≫ₗ ((localFourierStalkScalars ℓ).mapIso ρ₁).toLinearEquiv) x) := by
  rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply, hθ]
  change ((localFourierStalkScalars ℓ).map ρ₂.hom).hom
      (((localFourierStalkScalars ℓ).map a).hom (θ₁ x)) =
    ((localFourierStalkScalars ℓ).map b).hom (((localFourierStalkScalars ℓ).map ρ₁.hom).hom (θ₁ x))
  rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, ← Functor.map_comp, hsq, Functor.map_comp,
    ModuleCat.hom_comp, LinearMap.comp_apply]

end Squares

section Assembly

variable {k : Type u} [Field k] [Fintype k] {ℓ : ℕ} [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
  {ψ : AddChar k (PadicAlgCl ℓ)}

set_option quotPrecheck false

local notation "Λ" => Profinite.padicAlgClRingObj ℓ
local notation "𝐬𝐩" => L((strictChartSpecialMap (endStrictRingHom k)
  (localFourierGlobalChartMap k .zeroInfinity) (localFourierGlobalChartMap_comp k .zeroInfinity))^*⟦Λ⟧)
local notation "𝐩𝐠" => L((strictChartProjection (endStrictRingHom k)
  (LocalFourierPhase.globalChart k .zeroInfinity))^*⟦Λ⟧)
local notation "𝐩𝐥" => L((strictChartProjection (endStrictRingHom k) (localFourierChart k))^*⟦Λ⟧)
local notation "𝐆𝐊" => localFourierGlobalKernelFunctor ℓ ψ .zeroInfinity
local notation "𝐓𝐊" => localFourierTraitKernel ℓ ψ .zeroInfinity
local notation "𝐒𝐑" => localFourierSourceRestriction ℓ .zeroInfinity
local notation "𝐣" => D((puncturedEndToTrait k .zero)_!open⟦Λ⟧)
local notation "DΛT₀" => DerivedCategory (CategoryTheory.Mod
  (Sheaf (Scheme.ProEt.topology (endTrait k .zero)) Ab) (condensedRingObj Λ (endTrait k .zero)))

set_option maxHeartbeats 1000000 in
/-- **The finite-origin phase lift from its inputs and the naturality of the chart comparison.**
The identification of `X` is `θ₁ ≪≫ R ≪≫ d`: the natural identification `θ₁` of the generic
monodromy at `∞'` with the nearby stalk (`InfiniteFourierTargetMonodromyNaturalStatement`), the
restriction `R` of the nearby stalk to the stalk at `(0, ∞')` (an isomorphism by the stationary
phase, the singular points of `𝔾_m` and the vanishing at `(∞, ∞')` for tame inputs), and the
comparison `d = localFourierOriginStalkMap` of stalks at the origin (an isomorphism by the
vanishing of the pulled-back term). The actions match by the stationary phase, the independence
of the global action from the system, the equivariance of the chart comparison and the
canonicity of the local action. The naturality follows from the naturality clause of `θ₁`, the
naturality clause of the stationary phase, `localFourierOriginStalkMap_naturality` with the
pointwise chart square `hb`, and the independence of the local stalk maps from the system. -/
theorem localFourierOriginPhaseLift_of_chartNaturality
    (hTM : InfiniteFourierTargetMonodromyNaturalStatement.{u})
    (hB2 : InfiniteFourierGmSingularPointsStatement.{u})
    (hD : LocalFourierChartFunctorialComparisonStatement.{u})
    (hCC : LocalFourierChartComparisonStatement.{u})
    (hTV : LocalFourierTameVanishingStatement.{u}) (hψ : ψ ≠ 1)
    (hb : ∀ (S₀ : VanishingCyclesMaps (endStrictRingHom k)
        (LocalFourierPhase.globalChart k .zeroInfinity)), S₀.IsFunctorial →
      ∀ (T : LocalFourierSystem k) (bc : LocalFourierKernelIdentification ℓ ψ .zeroInfinity)
        {K₁ K₂ : Dᵇc((fourierLine k).left)⟦Λ⟧} (g : K₁ ⟶ K₂) {Y₁ Y₂ : DΛT₀} (y : Y₁ ⟶ Y₂)
        (d₁ : ((𝐒𝐑).obj K₁) ⟦(-1 : ℤ)⟧ ⟶ Y₁) (d₂ : ((𝐒𝐑).obj K₂) ⟦(-1 : ℤ)⟧ ⟶ Y₂),
        ((𝐒𝐑).map g) ⟦(-1 : ℤ)⟧' ≫ d₂ = d₁ ≫ y →
      ∀ (t₁ : LocalFourierChartExchange ℓ ψ .zeroInfinity K₁)
        (t₂ : LocalFourierChartExchange ℓ ψ .zeroInfinity K₂),
        IsLocalFourierChartExchange ℓ ψ .zeroInfinity K₁ t₁ →
        IsLocalFourierChartExchange ℓ ψ .zeroInfinity K₂ t₂ →
      ∀ (θ₁ : chartVanishingCycles Λ (localFourierChart k)
          ((strictChartPullback Λ (endStrictRingHom k) (localFourierChart k) ((𝐓𝐊).obj Y₁))
            ⟦(2 : ℤ)⟧) ⟶
          (chartVanishingCycles Λ (localFourierChart k)
            (strictChartPullback Λ (endStrictRingHom k) (localFourierChart k) ((𝐓𝐊).obj Y₁)))
              ⟦(2 : ℤ)⟧)
        (θ₂ : chartVanishingCycles Λ (localFourierChart k)
          ((strictChartPullback Λ (endStrictRingHom k) (localFourierChart k) ((𝐓𝐊).obj Y₂))
            ⟦(2 : ℤ)⟧) ⟶
          (chartVanishingCycles Λ (localFourierChart k)
            (strictChartPullback Λ (endStrictRingHom k) (localFourierChart k) ((𝐓𝐊).obj Y₂)))
              ⟦(2 : ℤ)⟧),
        IsChartVanishingShift Λ (localFourierChart k)
          (strictChartPullback Λ (endStrictRingHom k) (localFourierChart k) ((𝐓𝐊).obj Y₁)) 2 θ₁ →
        IsChartVanishingShift Λ (localFourierChart k)
          (strictChartPullback Λ (endStrictRingHom k) (localFourierChart k) ((𝐓𝐊).obj Y₂)) 2 θ₂ →
        L((localFourierStrictPoint k)^*⟦Λ⟧).map ((𝐬𝐩).map (S₀.map Λ ((𝐩𝐠).map ((𝐆𝐊).map g))) ≫
            localFourierChartComparison ℓ ψ .zeroInfinity T bc K₂ d₂ t₂ θ₂) =
          L((localFourierStrictPoint k)^*⟦Λ⟧).map
            (localFourierChartComparison ℓ ψ .zeroInfinity T bc K₁ d₁ t₁ θ₁ ≫
              (T.1.map Λ ((𝐩𝐥).map ((𝐓𝐊).map y))) ⟦(2 : ℤ)⟧'))
    (S : LocalFourierSystem k) {C : Type v} [Category.{w} C]
    (K : C ⥤ Dᵇc((fourierLine k).left)⟦Λ⟧) (V : C ⥤ LocalFourierEndLisse k ℓ .zero)
    (q : K ⋙ originTraitShiftedRestriction k ℓ ⟶ V ⋙ originZeroExtensionInput k ℓ)
    (hperv : ∀ X : C, letI : (fourierLine k).left.Over (Spec (.of k)) := ⟨(fourierLine k).hom⟩;
      WeilComplex.IsCurvePerverse ((weilRealization k ℓ (fourierLine k)).obj (K.obj X)))
    (hlisse : ∀ (X : C) (n : ℤ), IsAdicLisseSheaf (((gmOpen k).ι)^*ᵃ[ℓ].obj
      (curveCohomologySheaf ℓ (fourierLine k).left (K.obj X) n)))
    (htame : ∀ X : C,
      IsTameEndLisse k ℓ ((lineEndCohomologyFunctor k ℓ .infinity (-1)).obj (K.obj X)))
    (htri : ∀ X : C, ∃ (P : DerivedCategory (CategoryTheory.Mod
        (Sheaf (Scheme.ProEt.topology (Spec (.of k))) Ab.{u + 1})
        (condensedRingObj Λ (Spec (.of k)))))
      (a : L((endTraitBase k)^*⟦Λ⟧).obj P ⟶ (originTraitShiftedRestriction k ℓ).obj (K.obj X))
      (c : (originZeroExtensionInput k ℓ).obj (V.obj X) ⟶ (L((endTraitBase k)^*⟦Λ⟧).obj P) ⟦(1 : ℤ)⟧),
      Triangle.mk a (q.app X) c ∈ distTriang _) :
    IsLocalFourierLisseLift ℓ ψ .zeroInfinity S V
      (K ⋙ boundedConstructibleArithmeticFourier k ℓ ψ ⋙
        lineEndCohomologyFunctor k ℓ .dualInfinity (-1)) := by
  obtain ⟨-, S₀, hS₀, hSP⟩ := fourierInfinityStationaryPhase k ℓ ψ hψ
  obtain ⟨θ₁, hθ₁, hθ₁n⟩ := hTM k ℓ ψ (-1)
  obtain ⟨S₁, T, bc, hS₁, hX⟩ := hD k ℓ ψ .zeroInfinity
  choose t ht hY using hX
  choose θ hθ heq using hY
  have hiso : ∀ X : C, IsIso ((DerivedCategory.homologyFunctor _ (-1)).map (pointComplexMap Λ
      (infiniteFourierStalkRestriction ℓ ψ (K.obj X) (localFourierGlobalStrictPoint k .zeroInfinity)
        (localFourierGlobalStrictPoint_zeroInfinity_comp k)))) := fun X =>
    isIso_homology_infiniteFourierStalkRestriction_zeroInfinity hB2
      ((hSP (K.obj X)).2.1 (gmOpen k) (hlisse X)).2.some
      (isZero_infiniteFourierChartStalk_infinityInfinity
        (isZero_infinityInfinity_globalStalk_of_isTame ℓ hCC hTV hψ (K.obj X) (hperv X) (htame X)))
  have hdiso : ∀ X : C, IsIso (localFourierOriginStalkMap ℓ ψ T bc (K.obj X) (V.obj X) (q.app X)
      (t (K.obj X)) (θ (K.obj X) (𝐣.obj (localFourierInput ℓ (V.obj X))))) := fun X => by
    obtain ⟨P, a, c, h⟩ := htri X
    exact isIso_localFourierOriginStalkMap ℓ infiniteFourierLisseVanishing ψ hψ T bc
      (fun K' => ⟨t K', ht K'⟩) (K.obj X) (V.obj X) P a (q.app X) c h _ _ (ht _) (hθ _ _)
  refine ⟨fun X => θ₁ (K.obj X) ≪≫ₗ ((localFourierStalkScalars ℓ).mapIso
    (zeroInfinityStalkRestrictionIso (hiso X) ≪≫ @asIso _ _ _ _ _ (hdiso X))).toLinearEquiv,
    fun X => ?_, fun X Y g x => ?_⟩
  · have hcan := localFourierGlobalStalkAction_zeroInfinity_eq S₀ S₁ hS₀.2.1 hS₁.2.1 (K.obj X)
      (hSP (K.obj X)).1
    exact IsLocalFourierStalkIdentification.trans_iso ℓ (hθ₁ (K.obj X)) _ fun σ =>
      comp_comp_eq_of_comm (zeroInfinityStalkRestrictionIso_comm (hSP (K.obj X)) hcan (hiso X) σ)
        (localFourierOriginStalkMap_comm ℓ ψ S₁ T bc (K.obj X) (V.obj X) (q.app X) (t _) (θ _ _)
          (heq _ _ (q.app X)) σ)
        ((isLocalFourierStalkCanonical ℓ ψ .zeroInfinity T S).2 (localFourierInput ℓ (V.obj X)) σ)
  · have hq : ((𝐒𝐑).map (K.map g)) ⟦(-1 : ℤ)⟧' ≫ q.app Y =
        q.app X ≫ 𝐣.map (localFourierLisseInputMap ℓ (V.map g)) := q.naturality g
    have h₁ := homology_pointComplexMap_square Λ
      ((hSP (K.obj X)).2.2.2 (K.obj Y) (K.map g) (localFourierGlobalStrictPoint k .zeroInfinity)
        (localFourierGlobalStrictPoint_zeroInfinity_comp k)) (-1)
    have h₂ := localFourierOriginStalkMap_naturality ℓ ψ T bc (K₁ := K.obj X) (K₂ := K.obj Y)
      (V₁ := V.obj X) (V₂ := V.obj Y)
      (S₀.map Λ (L((strictChartProjection (endStrictRingHom k)
        (fourierTraitProjection (infiniteFourierProjection k) (infiniteFourierTargetTrait k)))^*⟦Λ⟧).map
          (infiniteFourierChartKernelMap ℓ ψ (K.map g))))
      (localFourierLisseInputMap ℓ (V.map g)) (q.app X) (q.app Y) (t (K.obj X)) (t (K.obj Y))
      (θ (K.obj X) (𝐣.obj (localFourierInput ℓ (V.obj X))))
      (θ (K.obj Y) (𝐣.obj (localFourierInput ℓ (V.obj Y))))
      (by opaque_cast [localFourierGlobalKernelFunctor, infiniteFourierChartKernelMap,
          localFourierGlobalVanishingCycles, localFourierVanishingCycles, localFourierKernel, localFourierTraitKernel,
          localFourierLocalStrictKernel, vanishingCycles, strictChartPullback]
        (hb S₀ hS₀.1 T bc (K.map g) (𝐣.map (localFourierLisseInputMap ℓ (V.map g))) (q.app X)
          (q.app Y) hq (t (K.obj X)) (t (K.obj Y)) (ht (K.obj X)) (ht (K.obj Y))
          (θ (K.obj X) (𝐣.obj (localFourierInput ℓ (V.obj X))))
          (θ (K.obj Y) (𝐣.obj (localFourierInput ℓ (V.obj Y))))
          (hθ (K.obj X) (𝐣.obj (localFourierInput ℓ (V.obj X))))
          (hθ (K.obj Y) (𝐣.obj (localFourierInput ℓ (V.obj Y))))))
    have h₃ := paste_squares_of_eq h₁
      (d₁ := localFourierOriginStalkMap ℓ ψ T bc (K.obj X) (V.obj X) (q.app X) (t (K.obj X))
        (θ (K.obj X) (𝐣.obj (localFourierInput ℓ (V.obj X)))))
      (d₂ := localFourierOriginStalkMap ℓ ψ T bc (K.obj Y) (V.obj Y) (q.app Y) (t (K.obj Y))
        (θ (K.obj Y) (𝐣.obj (localFourierInput ℓ (V.obj Y)))))
      (s := localFourierStalkMap ℓ ψ .zeroInfinity T (localFourierLisseInputMap ℓ (V.map g)))
      (by opaque_cast [pointComplexMap, pointStalkComplex, pointStalkCohomology,
          zeroInfinityStalkRestrictionIso, localFourierZeroInfinity, localFourierStalk,
          localFourierStalkMap, infiniteFourierTargetNearbyCycles, chartNearbyCycles,
          strictChartPullback, LocalFourierPhase.globalChart, LocalFourierPhase.globalProjection,
          LocalFourierPhase.globalTargetMap, localFourierGlobalVanishingCycles, vanishingCycles,
          localFourierVanishingCycles, localFourierKernel, localFourierTraitKernel,
          localFourierLocalStrictKernel, infiniteFourierChartKernel,
          infiniteFourierChartVanishingCycles, infiniteFourierShiftedKernel,
          infiniteFourierShiftedKernelMap, infiniteFourierChartKernelMap,
          localFourierGlobalKernelFunctor, localFourierGlobalStrictKernel] h₂)
      (localFourierStalkMap_eq_of_systems ℓ ψ .zeroInfinity T S
        (localFourierLisseInputMap ℓ (V.map g)))
    exact stalkIdentification_trans_naturality ℓ (θ₁ (K.obj X)) (θ₁ (K.obj Y)) _ _ _ _
      (localFourierStalkMap ℓ ψ .zeroInfinity S (localFourierLisseInputMap ℓ (V.map g)))
      (hθ₁n (K.obj X) (K.obj Y) (K.map g))
      (by opaque_cast [pointComplexMap, pointStalkComplex, pointStalkCohomology,
          zeroInfinityStalkRestrictionIso, localFourierZeroInfinity, localFourierStalk,
          localFourierStalkMap, infiniteFourierTargetNearbyCycles, chartNearbyCycles,
          strictChartPullback, LocalFourierPhase.globalChart, LocalFourierPhase.globalProjection,
          LocalFourierPhase.globalTargetMap, localFourierGlobalVanishingCycles, vanishingCycles,
          localFourierVanishingCycles, localFourierKernel, localFourierTraitKernel,
          localFourierLocalStrictKernel, infiniteFourierChartKernel,
          infiniteFourierChartVanishingCycles, infiniteFourierShiftedKernel,
          infiniteFourierShiftedKernelMap, infiniteFourierChartKernelMap,
          localFourierGlobalKernelFunctor, localFourierGlobalStrictKernel] h₃) x

end Assembly

end Langlands.Henniart.Laumon
