import Langlands.Correspondence.Laumon.FiniteFourierChartAcyclicityProof
import Langlands.Correspondence.Laumon.FourierEndChartPullbacks
import Langlands.Correspondence.Laumon.FourierFiniteCyclesReduction
import Langlands.Correspondence.Laumon.FourierOriginCyclesInputs
import Langlands.Correspondence.Laumon.FourierTraitRestrictionIsomorphisms
import Langlands.Correspondence.Laumon.LocalFourierFiniteTargetPhaseReduction
import Langlands.Correspondence.Laumon.TraitGenericConeStalk
import Langlands.Correspondence.Laumon.VanishingCyclesNaturalProperExchangeProof

/-! # The finite-chart comparison of the Fourier origin stalk -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Functor Limits AlgebraicGeometry Pretriangulated
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Functor CategoryTheory.Obj

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived
attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian

namespace Langlands.Henniart.Laumon

set_option maxHeartbeats 600000

section Exchange

variable {k : Type u} [Field k] {A : Type u} [CommRing A] (ι : A →+* endStrictRing k)
  {X Y : Scheme.{u}} {f : X ⟶ Spec (.of A)} {g : Y ⟶ Spec (.of A)}
  (π : X ⟶ Y) (hπ : π ≫ g = f)
  (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]

/-- The proper exchange given by the chosen pushforward exchange is natural and equivariant
for the maps on vanishing cycles transported from the specialization cones. -/
theorem isNaturalVanishingCyclesProperExchange_chartConeMaps :
    IsNaturalVanishingCyclesProperExchange ι π hπ Λ (chartConeMaps (ι := ι) f)
      (chartConeMaps (ι := ι) g)
      (fun B => (chosenChartPushforwardExchange Λ ι π hπ strictTraitGenericPointsWeaklyEtale B).hom₃) := by
  let h := strictTraitGenericPointsWeaklyEtale.{u}
  refine ⟨fun B => ⟨_, isVanishingCyclesProperExchange_chosenChartPushforwardExchange
    Λ ι π hπ h B, rfl⟩, ?_, ?_⟩
  · intro B B' e
    have he := chosenChartPushforwardExchange_naturality Λ ι π hπ h e
    apply_unchecked id with [] using [he]
  · intro B σ hσ
    exact chosenChartPushforwardExchange_galois Λ ι π hπ σ hσ h
      (chartConeMaps (ι := ι) f) (chartConeMaps (ι := ι) g)
      (fun _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl) B

end Exchange

section Origin

variable {k : Type u} [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
  (ψ : AddChar k (PadicAlgCl ℓ))

local notation "Λ" => Profinite.padicAlgClRingObj ℓ
local notation "T₀" => endTrait k FourierEnd.zero
local notation "ι₀" => endStrictRingHom k
local notation "f₀" => (𝟙 (endTrait k FourierEnd.zero))
local notation "q₀" => finiteFourierOriginChart k
local notation "S" => chartConeMaps (ι := ι₀) q₀
local notation "T" => chartConeMaps (ι := ι₀) f₀
set_option quotPrecheck false in
local notation "A₀" => (fourierLine k).left
local notation "Fourier" => boundedConstructibleArithmeticFourier k ℓ ψ
local notation "b₀" => endTraitToChart k FourierEnd.zero
local notation "b₀'" => finiteFourierTargetTrait k k (0 : k)
set_option hygiene false in
local notation "H" => DerivedCategory.homologyFunctor (ModuleCat.{u + 1} (MonObj.Γ Λ)) (-1)

private def originExchangeThird (K : Dᵇc(A₀)⟦Λ⟧) : FiniteFourierExchangeThird ℓ ψ (0 : k) K :=
  (chosenChartPushforwardExchange Λ ι₀ q₀ (Category.comp_id q₀) strictTraitGenericPointsWeaklyEtale
    (strictChartPullback Λ ι₀ q₀ (finiteFourierChartKernel ℓ ψ (0 : k) K))).hom₃

private theorem originStalkComparison (K : Dᵇc(A₀)⟦Λ⟧) :
    IsFiniteFourierStalkComparison ℓ ψ (0 : k) S T (originExchangeThird ℓ ψ) K :=
  isFiniteFourierStalkComparison_of_exchange ℓ ψ (0 : k) (chartConeMaps_isSystem f₀)
    (isNaturalVanishingCyclesProperExchange_chartConeMaps ι₀ q₀ (Category.comp_id q₀) Λ)
    (isIso_finiteFourierTraitRestrictionMap ℓ ψ k 0) (finiteFourierChartAcyclicity k ℓ ψ k 0) K

private def restrictionStalkFunctor (b : T₀ ⟶ A₀) :
    Dᵇc(A₀)⟦Λ⟧ ⥤ ModuleCat.{u + 1} (MonObj.Γ Λ) :=
  (boundedConstructible (condensedRingObj Λ A₀)).ι ⋙ L((b)^*⟦Λ⟧) ⋙ traitVanishingStalkFunctor Λ ⋙ (H)

private def restrictionStalkAction (b : T₀ ⟶ A₀) (M : Dᵇc(A₀)⟦Λ⟧)
    (σ : Gal(endGenericClosure k/endField k)) :
    (restrictionStalkFunctor ℓ b).obj M ⟶ (restrictionStalkFunctor ℓ b).obj M :=
  (H).map (traitVanishingStalkAction Λ (L((b)^*⟦Λ⟧).obj M.obj) σ)

private def restrictionStalkIso (F : Dᵇc(A₀)⟦Λ⟧ ⥤ Dᵇc(A₀)⟦Λ⟧)
    {b b' : T₀ ⟶ A₀} (h : b = b') :
    F ⋙ restrictionStalkFunctor ℓ b ≅ F ⋙ restrictionStalkFunctor ℓ b' := by
  subst b'
  exact Iso.refl _

omit [Fintype k] [Fact (ringChar k ≠ ℓ)] in
private theorem restrictionStalkIso_hom_comm (F : Dᵇc(A₀)⟦Λ⟧ ⥤ Dᵇc(A₀)⟦Λ⟧)
    {b b' : T₀ ⟶ A₀} (h : b = b')
    (M : Dᵇc(A₀)⟦Λ⟧) (σ : Gal(endGenericClosure k/endField k)) :
    restrictionStalkAction ℓ b (F.obj M) σ ≫ ((restrictionStalkIso ℓ F h).app M).hom =
      ((restrictionStalkIso ℓ F h).app M).hom ≫ restrictionStalkAction ℓ b' (F.obj M) σ := by
  subst b'
  exact (Category.comp_id _).trans (Category.id_comp _).symm

/-- The degree `-1` vanishing stalk of the restricted transform on the identity chart
of the origin trait. -/
def originFourierTraitStalkFunctor : Dᵇc(A₀)⟦Λ⟧ ⥤ ModuleCat.{u + 1} (MonObj.Γ Λ) :=
  Fourier ⋙ restrictionStalkFunctor ℓ b₀

/-- The degree `-1` vanishing stalk of the shifted kernel at infinity on the finite chart. -/
def finiteFourierOriginStalkFunctor : Dᵇc(A₀)⟦Λ⟧ ⥤ ModuleCat.{u + 1} (MonObj.Γ Λ) :=
  localFourierGlobalKernelFunctor ℓ ψ .infinityZero ⋙ L((strictChartProjection ι₀ q₀)^*⟦Λ⟧) ⋙
    chartVanishingCyclesFunctor (ι := ι₀) Λ q₀ ⋙
    pointStalkFunctor Λ (finiteFourierInfinityStrictPoint k (0 : k)) ⋙ (H)

private def originRestrictionIso :
    Fourier ⋙ restrictionStalkFunctor ℓ b₀' ≅ finiteFourierOriginStalkFunctor ℓ ψ :=
  NatIso.ofComponents (fun K => finiteFourierOriginRestrictionIso ℓ ψ T K
    (originExchangeThird ℓ ψ K) (originStalkComparison ℓ ψ K).2.2.1) (fun {K K'} e => by
      have he := finiteFourierOriginRestrictionIso_naturality ℓ ψ S T (originExchangeThird ℓ ψ)
        (originStalkComparison ℓ ψ K) (originStalkComparison ℓ ψ K') e
      apply_unchecked id with [] using [he])

private theorem originRestrictionIso_hom_comm (K : Dᵇc(A₀)⟦Λ⟧)
    (σ : Gal(endGenericClosure k/endField k)) :
    restrictionStalkAction ℓ b₀' ((Fourier).obj K) σ ≫ ((originRestrictionIso ℓ ψ).app K).hom =
      ((originRestrictionIso ℓ ψ).app K).hom ≫ finiteFourierOriginStalkAction ℓ ψ S K σ := by
  have hf := finiteFourierOriginRestrictionIso_equivariant ℓ ψ S T (originExchangeThird ℓ ψ)
    K (originStalkComparison ℓ ψ K) σ
  apply_unchecked id with [] using [hf]

omit [Fintype k] in
private theorem originTargetTrait_eq : b₀' = b₀ :=
  finiteFourierTargetTrait_origin k

/-- The identity-chart vanishing stalk of the Fourier transform at the origin identifies
naturally with the finite-chart vanishing stalk of the shifted kernel at infinity. -/
def originFourierTraitStalkIso :
    originFourierTraitStalkFunctor ℓ ψ ≅ finiteFourierOriginStalkFunctor ℓ ψ :=
  restrictionStalkIso ℓ Fourier (originTargetTrait_eq (k := k)).symm ≪≫ originRestrictionIso ℓ ψ

private theorem natIso_trans_app_hom_comm {C D : Type*} [Category C] [Category D]
    {F G J : C ⥤ D} (e : F ≅ G) (f : G ≅ J) (X : C)
    {a : F.obj X ⟶ F.obj X} {b : G.obj X ⟶ G.obj X} {c : J.obj X ⟶ J.obj X}
    (he : a ≫ (e.app X).hom = (e.app X).hom ≫ b)
    (hf : b ≫ (f.app X).hom = (f.app X).hom ≫ c) :
    a ≫ ((e ≪≫ f).app X).hom = ((e ≪≫ f).app X).hom ≫ c := by
  change a ≫ (e.app X).hom ≫ (f.app X).hom = ((e.app X).hom ≫ (f.app X).hom) ≫ c
  rw [reassoc_of% he, hf, Category.assoc]

/-- The comparison between the identity-chart and finite-chart vanishing stalks
commutes with the arithmetic Galois action. -/
theorem originFourierTraitStalkIso_hom_comm (K : Dᵇc(A₀)⟦Λ⟧)
    (σ : Gal(endGenericClosure k/endField k)) :
    restrictionStalkAction ℓ b₀ ((Fourier).obj K) σ ≫
        ((originFourierTraitStalkIso ℓ ψ).app K).hom =
      ((originFourierTraitStalkIso ℓ ψ).app K).hom ≫ finiteFourierOriginStalkAction ℓ ψ S K σ := by
  let e := restrictionStalkIso ℓ Fourier (originTargetTrait_eq (k := k)).symm
  have he := restrictionStalkIso_hom_comm ℓ Fourier (originTargetTrait_eq (k := k)).symm K σ
  have hf := originRestrictionIso_hom_comm ℓ ψ K σ
  apply_unchecked natIso_trans_app_hom_comm with [e := e, f := originRestrictionIso ℓ ψ, X := K]
    using [he, hf]

end Origin

end Langlands.Henniart.Laumon
