import Langlands.Covering.CentralCoverRationalFixedProfileFiniteness

/-! # Fixed-profile finiteness of covering parabolic inducing functions -/

noncomputable section

universe u v

open AlgebraicGeometry CategoryTheory
open scoped CategoryTheory.MonObj ContDiff Manifold

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Covering.CentralCover

open Langlands.GroupScheme Langlands.Global AdelicGroupPoints InfiniteAdelicGroupPoints
open Langlands.Automorphic.GroupSchemeFunctions

section FixedData

variable {F : Type u} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
  {E : Type v} [Group E] [TopologicalSpace E]
  {π : E →* AdelicGroupPoints F G}
  {N d : ℕ} (rho : MatrixRepresentation G (Fin N))
  (hsmooth : SmoothOfRelativeDimension d G.X.hom)
  (hcalc : AdelicDifferentialCommutator F G hsmooth)

/-- Every operator from the fixed central ideal vanishes on all archimedean slices
at the identity. -/
def IsCoverCenterAnnihilated (J : Ideal (AdelicEnvelopingCenter F G hsmooth)) (f : E → ℂ) : Prop :=
  ∀ z ∈ J, ∀ x : E, ∀ g : InfinitePlotSmoothFunctions F G, IsArchimedeanSlice π f x g.val →
    (plotSmoothCenterAction F G hsmooth hcalc z g).val 1 = 0

/-- The continuous functions with fixed left invariance, right level, central ideal
and compact profiles, with moderate growth on the covering. -/
def coverFixedProfileFunctions (Γ L : Subgroup E) (Kinf : Subgroup (InfiniteAdelicGroupPoints F G))
    (J : Ideal (AdelicEnvelopingCenter F G hsmooth))
    (W : Submodule ℂ (infiniteSubgroupPreimage π Kinf → ℂ)) : Set C(E, ℂ) :=
  {f | IsLeftInvariantUnder Γ f ∧ IsSmoothFunction π f ∧ IsRightInvariantUnder L f ∧
    IsCoverCenterAnnihilated hsmooth hcalc (π := π) J f ∧
    HasCoverCompactProfiles Kinf W f ∧ HasModerateGrowth rho π f}

end FixedData

/-- Harish-Chandra finiteness for the continuous inducing functions of a covering
parabolic, with level, central ideal and compact profiles fixed. -/
def CoverParabolicFixedProfileFinitenessStatement : Prop :=
  ∀ (F : Type u) [Field F] [NumberField F]
    (G P M U : GroupScheme (Spec (CommRingCat.of F))) [IsAffine G.X.left]
    [LocallyOfFiniteType G.X.hom] [IsAffine P.X.left]
    (p : P ⟶ G) [IsClosedImmersion p.hom.hom.left] (iU : U ⟶ P) (l : M ⟶ P),
    IsConnectedReductive G → IsParabolicSubgroup p →
    LeviSubgroup.IsGeometricUnipotentRadical iU → IsRationalLeviSubgroup l →
    IsIso (subgroupMultiplication l iU) →
    ∀ (E : Type v) [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
      (π : E →* AdelicGroupPoints F G) (σ : rationalSubgroup F G →* E)
      (jU : parabolicUnipotentImage F p iU →* E),
      IsFiniteCentralCovering π → IsRationalLift π σ → IsUnipotentLift π σ _ jU →
    ∀ (K : Subgroup (AdelicGroupPoints F G)), IsMaximalCompactSubgroup F G K → IsIwasawaCompact p K →
    ∀ {N d : ℕ} (rho : MatrixRepresentation G (Fin N)), 0 < N → IsClosedSubgroup rho →
    ∀ (hsmooth : SmoothOfRelativeDimension d G.X.hom) (hcalc : AdelicDifferentialCommutator F G hsmooth)
      (L : Subgroup E), IsFiniteLevelSubgroup π L → IsCompact (L : Set E) →
    ∀ (J : Ideal (AdelicEnvelopingCenter F G hsmooth)),
      Module.Finite ℂ (AdelicEnvelopingCenter F G hsmooth ⧸ J.restrictScalars ℂ) →
    let Kinf := K.comap (ofInfinite F G).toMonoidHom
    ∀ (W : Submodule ℂ (infiniteSubgroupPreimage π Kinf → ℂ)), FiniteDimensional ℂ W →
      FiniteDimensional ℂ (Submodule.span ℂ
        (coverFixedProfileFunctions rho hsmooth hcalc (parabolicCoverSubgroup σ iU l jU) L Kinf J W))

set_option maxHeartbeats 1500000 in
theorem coverParabolicFixedProfileFiniteness : CoverParabolicFixedProfileFinitenessStatement.{u, v} := by
  intro F _ _ G P M U _ _ _ p _ iU l hG hp hU hLevi hmul
    E _ _ _ π σ jU hπ hσ hjU K hKmax hK N d rho hN hρ hsmooth hcalc L hL hLcomp J hJ Kinf W hW
  let : IsClosedImmersion iU.hom.hom.left := hU.1.isClosedSubgroup
  let : IsAffine U.X.left := isAffine_of_isAffineHom iU.hom.hom.left
  let : IsAffine M.X.left := hLevi.isConnectedReductive.affineScheme
  let B := coverSmoothLevel π L
  let act := coverSmoothLevelEnvelopingAction hπ hsmooth hcalc hL
  let Γ := parabolicCoverSubgroup σ iU l jU
  let growth := coverModerateGrowthSubmodule (π := π) rho hN
  let S : Submodule ℂ B :=
    { carrier := {f | IsLeftInvariantUnder Γ f.val ∧ (∀ z ∈ J, act z.val f = 0) ∧
        HasCoverCompactProfiles Kinf W f.val ∧ f.val ∈ growth}
      zero_mem' := ⟨fun _ _ _ => rfl, fun z _ => map_zero (act z.val),
        fun _ => W.zero_mem, growth.zero_mem⟩
      add_mem' {f g} hf hg := by
        refine ⟨?_, ?_, fun x => W.add_mem (hf.2.2.1 x) (hg.2.2.1 x), growth.add_mem hf.2.2.2 hg.2.2.2⟩
        · intro y hy x
          exact congrArg₂ (· + ·) (hf.1 y hy x) (hg.1 y hy x)
        · intro z hz
          change act z.val (f + g) = 0
          rw [map_add, hf.2.1 z hz, hg.2.1 z hz, add_zero]
      smul_mem' c f hf := by
        refine ⟨?_, ?_, fun x => W.smul_mem c (hf.2.2.1 x), growth.smul_mem c hf.2.2.2⟩
        · intro y hy x
          exact congrArg (c * ·) (hf.1 y hy x)
        · intro z hz
          change act z.val (c • f) = 0
          rw [map_smul, hf.2.1 z hz, smul_zero] }
  have hLeviFin : CoverRationalFixedProfileFinitenessFor.{u, max u v} F M :=
    coverRationalFixedProfileFiniteness.{u, v} F M
  let : FiniteDimensional ℂ S :=
    coverParabolicFinitenessFromLevi hπ hσ iU l hjU hsmooth hcalc rho
      hG hp hU hLevi hmul hLeviFin hN hρ K hKmax hK L hL hLcomp J hJ W hW S
      (fun _ hf => hf.1) (fun _ hf => hf.2.1) (fun _ hf => hf.2.2.1) (fun _ hf => hf.2.2.2)
  let intoContinuous : B →ₗ[ℂ] C(E, ℂ) :=
    { toFun := fun f => ⟨f.val, f.property.1⟩
      map_add' _ _ := ContinuousMap.ext fun _ => rfl
      map_smul' _ _ := ContinuousMap.ext fun _ => rfl }
  let : FiniteDimensional ℂ (S.map intoContinuous) := Module.Finite.map _ _
  apply Submodule.finiteDimensional_of_le (S₂ := S.map intoContinuous)
  apply Submodule.span_le.mpr
  intro f hf
  obtain ⟨hInv, hSm, hFix, hAnn, hProf, hGrow⟩ := hf
  let g : B := ⟨f, hSm.1, hSm.2.1, hFix⟩
  refine Submodule.mem_map.mpr ⟨g, ⟨hInv, ?_, hProf, hGrow⟩, ContinuousMap.ext fun _ => rfl⟩
  intro z hz
  apply Subtype.ext
  funext x
  rw [coverSmoothLevelEnvelopingAction_apply]
  obtain ⟨s, hs⟩ := hSm.2.1 x
  rw [coverEnvelopingValue_of_slice hcalc hπ (isSmoothFunction_of_coverSmoothLevel hL g) z.val hs]
  exact hAnn z hz x s hs

end Langlands.Covering.CentralCover
