import Langlands.Covering.CentralCoverFiniteLeviRestrictions
import Langlands.Covering.CentralCoverLeviCompactProfiles
import Langlands.Covering.CentralCoverParabolicLeviRestriction

/-! # Parabolic fixed-profile finiteness from rational Levi finiteness -/

noncomputable section

universe u v

open AlgebraicGeometry CategoryTheory
open scoped CategoryTheory.MonObj ContDiff Manifold

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Covering.CentralCover

open Langlands.GroupScheme Langlands.Global AdelicGroupPoints InfiniteAdelicGroupPoints
open Langlands.Automorphic.GroupSchemeFunctions RepresentationGrowth

/-- Rational fixed-profile finiteness for the finite central coverings of one group. -/
def CoverRationalFixedProfileFinitenessFor
    (F : Type u) [Field F] [NumberField F] (G : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffine G.X.left] : Prop :=
  IsConnectedReductive G →
  ∀ (E : Type v) [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
    (π : E →* AdelicGroupPoints F G) (σ : rationalSubgroup F G →* E)
    (hπ : IsFiniteCentralCovering π), IsRationalLift π σ →
  ∀ {N d : ℕ} (rho : MatrixRepresentation G (Fin N)), 0 < N → IsClosedSubgroup rho →
  ∀ (hsmooth : SmoothOfRelativeDimension d G.X.hom) (hcalc : AdelicDifferentialCommutator F G hsmooth)
    (L : Subgroup E) (hL : IsFiniteLevelSubgroup π L), IsCompact (L : Set E) →
  ∀ (Kinf : Subgroup (InfiniteAdelicGroupPoints F G)), CompactIwasawa.IsMaximalCompact Kinf →
  ∀ (J : Ideal (AdelicEnvelopingCenter F G hsmooth)),
    Module.Finite ℂ (AdelicEnvelopingCenter F G hsmooth ⧸ J.restrictScalars ℂ) →
  ∀ (W : Submodule ℂ (infiniteSubgroupPreimage π Kinf → ℂ)), FiniteDimensional ℂ W →
  ∀ V : Submodule ℂ (coverSmoothLevel π L),
    (∀ f ∈ V, IsLeftInvariantUnder σ.range f.val) →
    (∀ f ∈ V, ∀ z ∈ J, coverSmoothLevelEnvelopingAction hπ hsmooth hcalc hL z.val f = 0) →
    (∀ f ∈ V, HasCoverCompactProfiles Kinf W f.val) →
    (∀ f ∈ V, HasModerateGrowth rho π f.val) → FiniteDimensional ℂ V

variable {F : Type u} [Field F] [NumberField F]
  {G P M U : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [IsAffine M.X.left] [IsAffine U.X.left]
  {E : Type v} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  {π : E →* AdelicGroupPoints F G} (hπ : IsFiniteCentralCovering π)
  {σ : rationalSubgroup F G →* E} (hσ : IsRationalLift π σ)
  {p : P ⟶ G} (iU : U ⟶ P) (l : M ⟶ P)
  {jU : parabolicUnipotentImage F p iU →* E} (hjU : IsUnipotentLift π σ _ jU)
  {d N : ℕ} (hsmooth : SmoothOfRelativeDimension d G.X.hom)
  (hcalc : AdelicDifferentialCommutator F G hsmooth)
  (rho : MatrixRepresentation G (Fin N))

local notation "A" => AdelicGroupPoints F G
local notation "q" => (l ≫ p)
local notation "j" => ContinuousMonoidHom.toMonoidHom (AdelicGroupPoints.map F M G q)
local notation "E₁" => CoverPullback π j
local notation "pM" => coverPullbackProjection π j
local notation "SM" => coverPullbackRationalLift q hσ
local notation "ZG" => AdelicEnvelopingCenter F G hsmooth
local notation "Γ" => parabolicCoverSubgroup σ iU l jU

/-- For a fixed parabolic, rational finiteness on its Levi implies finiteness for
the smooth spaces on the lifted parabolic quotient with fixed profiles. -/
def CoverParabolicFinitenessFromLeviStatement : Prop :=
  have := ‹IsAffine U.X.left›;
  have := ‹IsTopologicalGroup E›
  have := hσ
  have := hjU
  IsConnectedReductive G → IsParabolicSubgroup p →
    LeviSubgroup.IsGeometricUnipotentRadical iU → IsRationalLeviSubgroup l →
    IsIso (subgroupMultiplication l iU) → CoverRationalFixedProfileFinitenessFor.{u, max u v} F M →
    0 < N → IsClosedSubgroup rho →
  ∀ (K : Subgroup A), IsMaximalCompactSubgroup F G K → IsIwasawaCompact p K →
  ∀ (L : Subgroup E) (hL : IsFiniteLevelSubgroup π L), IsCompact (L : Set E) →
  ∀ (J : Ideal ZG), Module.Finite ℂ (ZG ⧸ J.restrictScalars ℂ) →
  let Kinf := K.comap (ofInfinite F G).toMonoidHom
  ∀ (W : Submodule ℂ (infiniteSubgroupPreimage π Kinf → ℂ)), FiniteDimensional ℂ W →
  ∀ V : Submodule ℂ (coverSmoothLevel π L),
    (∀ f ∈ V, IsLeftInvariantUnder Γ f.val) →
    (∀ f ∈ V, ∀ z ∈ J, coverSmoothLevelEnvelopingAction hπ hsmooth hcalc hL z.val f = 0) →
    (∀ f ∈ V, HasCoverCompactProfiles Kinf W f.val) →
    (∀ f ∈ V, HasModerateGrowth rho π f.val) → FiniteDimensional ℂ V

set_option maxHeartbeats 1700000 in
theorem coverParabolicFinitenessFromLevi :
    CoverParabolicFinitenessFromLeviStatement hπ hσ iU l hjU hsmooth hcalc rho := by
  classical
  intro hG hp hU hLevi hmul hAt hN hρ K hKmax hK L hL hLcomp J hJ Kinf W hW V hInv hKill hProfile hGrow
  let : IsClosedImmersion (l ≫ p).hom.hom.left := hLevi.isClosedSubgroup.comp hp.isClosedSubgroup
  let hsM := hLevi.isConnectedReductive.smoothDimension_spec
  let hcM := adelicDifferentialCommutator_of_smooth F M hsM
  let hπM := coverPullback (π := π) q hπ
  let hσM := isRationalLift_coverPullback q hσ
  have hρM : IsClosedSubgroup (rho.restrict q) := (hLevi.isClosedSubgroup.comp hp.isClosedSubgroup).comp hρ
  obtain ⟨H, hH, hCompact⟩ := coverLeviCompactProfiles hπ iU l jU hjU.lift
    hG hp hU hLevi hmul K hKmax
  obtain ⟨I, hI, hRestrict⟩ := coverParabolicLeviRestriction hπ hσ iU l hjU hsmooth hsM hcalc hcM rho
    hG hp hU hLevi hmul hN J hJ
  obtain ⟨T, hT, hDetect⟩ := coverFiniteLeviRestrictions hπ iU l jU hjU.lift hmul K hKmax hK L hL W hW
  have hRad (f : V) : IsLeftInvariantUnder jU.range f.val.val :=
    fun y hy x => hInv f.val f.property y (Subgroup.mem_sup_left hy) x
  have hRest (t : T) (f : V) := hRestrict t.val L hL f.val (hInv f.val f.property) (hGrow f.val f.property)
    (fun z hz => funext fun x => by
      rw [← coverSmoothLevelEnvelopingAction_apply hπ hsmooth hcalc hL, hKill f.val f.property z hz]
      rfl)
  let LM (t : T) := coverPullbackLevel (π := π) q t.val L
  have hLM (t : T) : IsFiniteLevelSubgroup pM (LM t) := isFiniteLevelSubgroup_coverPullbackLevel q t.val hL
  have hLMc (t : T) : IsCompact (LM t : Set E₁) := isCompact_coverPullbackLevel q hπ t.val hLcomp
  let res (t : T) : V →ₗ[ℂ] coverSmoothLevel pM (LM t) :=
    ((coverPullbackRestriction (π := π) q t.val).comp ((coverSmoothLevel π L).subtype.comp V.subtype)).codRestrict
      (coverSmoothLevel pM (LM t)) (fun f => by
        obtain ⟨_, _, hFix, hf, _⟩ := hRest t f
        exact ⟨hf.1, hf.2.1, hFix⟩)
  have hFin (t : T) : FiniteDimensional ℂ (LinearMap.range (res t)) := by
    obtain ⟨WM, hWM, hPr⟩ := hCompact t.val (hT t.val t.property) W hW
    refine hAt hLevi.isConnectedReductive E₁ pM SM hπM hσM (rho.restrict q) hN hρM
      hsM hcM (LM t) (hLM t) (hLMc t) H hH I hI WM hWM (LinearMap.range (res t)) ?_ ?_ ?_ ?_
    · rintro _ ⟨f, rfl⟩
      exact (hRest t f).1
    · rintro _ ⟨f, rfl⟩ z hz
      obtain ⟨_, _, _, hf, hAnn⟩ := hRest t f
      apply Subtype.ext
      funext x
      rw [coverSmoothLevelEnvelopingAction_apply]
      exact congrFun (hAnn z hz) x
    · rintro _ ⟨f, rfl⟩
      exact hPr f.val.val (hRad f) (hProfile f.val f.property)
    · rintro _ ⟨f, rfl⟩
      exact (hRest t f).2.1
  let : ∀ t : T, FiniteDimensional ℂ (LinearMap.range (res t)) := hFin
  let : FiniteDimensional ℂ (∀ t : T, LinearMap.range (res t)) :=
    FiniteDimensional.finiteDimensional_pi' ℂ (fun t => ↥(LinearMap.range (res t)))
  let eval : V →ₗ[ℂ] (∀ t : T, LinearMap.range (res t)) :=
    LinearMap.pi fun t => (res t).rangeRestrict
  have hZero (f : V) (hf : eval f = 0) : f = 0 := by
    apply Subtype.ext
    apply Subtype.ext
    apply hDetect f.val.val (hRad f) f.val.property.2.2 (hProfile f.val f.property)
    intro t ht
    exact congrArg (fun g : ∀ t : T, LinearMap.range (res t) => (g ⟨t, ht⟩).val.val) hf
  have hInj : Function.Injective eval := by
    intro f g hfg
    exact sub_eq_zero.mp (hZero (f - g) ((map_sub eval f g).trans (sub_eq_zero.mpr hfg)))
  exact FiniteDimensional.of_injective (V₂ := ∀ t : T, LinearMap.range (res t)) eval hInj

end Langlands.Covering.CentralCover
