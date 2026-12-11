import Langlands.Covering.CentralCoverParabolicLeviRestriction
import Langlands.Covering.CentralCoverLeviCompactProfiles

/-! # Automorphic Levi restrictions on a finite central covering -/

noncomputable section

universe u v

open AlgebraicGeometry CategoryTheory
open scoped Classical CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Covering.CentralCover

open Langlands.GroupScheme Langlands.Global AdelicGroupPoints InfiniteAdelicGroupPoints
open Langlands.Automorphic.GroupSchemeFunctions

variable {F : Type u} [Field F] [NumberField F]
  {G P M U : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [IsAffine M.X.left] [IsAffine U.X.left]
  {E : Type v} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  {π : E →* AdelicGroupPoints F G} {σ : AdelicGroupPoints.rationalSubgroup F G →* E}
  (hπ : IsFiniteCentralCovering π) (hσ : IsRationalLift π σ)
  {p : P ⟶ G} (iU : U ⟶ P) (l : M ⟶ P) (jU : parabolicUnipotentImage F p iU →* E)
  {d m N : ℕ} (hG : SmoothOfRelativeDimension d G.X.hom) (hM : SmoothOfRelativeDimension m M.X.hom)
  (hcG : AdelicDifferentialCommutator F G hG) (hcM : AdelicDifferentialCommutator F M hM)
  (rho : MatrixRepresentation G (Fin N))

local notation "q" => (l ≫ p)
local notation "j" => ContinuousMonoidHom.toMonoidHom (AdelicGroupPoints.map F M G q)
local notation "πM" => coverPullbackProjection π j
local notation "σM" => coverPullbackRationalLift q hσ
local notation "Γ" => parabolicCoverSubgroup σ iU l jU

/-- At translates over a maximal adelic compact, parabolic automorphic functions
restrict to automorphic functions on the induced Levi covering. One maximal
archimedean compact of the Levi works for all these restrictions. -/
def CoverAutomorphicLeviRestrictionStatement : Prop :=
  have := ‹IsAffine U.X.left›;
  have := ‹IsTopologicalGroup E›
  have := hπ
  IsConnectedReductive G → IsParabolicSubgroup p →
    LeviSubgroup.IsGeometricUnipotentRadical iU → IsRationalLeviSubgroup l →
    IsIso (subgroupMultiplication l iU) → IsUnipotentLift π σ _ jU → 0 < N →
  ∀ (K : Subgroup (AdelicGroupPoints F G)), IsMaximalCompactSubgroup F G K →
    ∃ H : Subgroup (InfiniteAdelicGroupPoints F M), CompactIwasawa.IsMaximalCompact H ∧
      ∀ (t : E), π t ∈ K →
      ∀ f : E → ℂ,
        IsCoverAutomorphicFunctionOn hG hcG π Γ (K.comap (ofInfinite F G).toMonoidHom) rho f →
        IsCoverAutomorphicFunctionOn hM hcM πM (MonoidHom.range σM) H
          (rho.restrict q) (coverPullbackRestriction (π := π) q t f)

theorem coverAutomorphicLeviRestriction :
    CoverAutomorphicLeviRestrictionStatement hπ hσ iU l jU hG hM hcG hcM rho := by
  intro hred hp hU hLevi hmul hjU hN K hK
  let : IsClosedImmersion (iU ≫ p).hom.hom.left := hU.1.isClosedSubgroup.comp hp.isClosedSubgroup
  obtain ⟨H, hH, hProfiles⟩ :=
    coverLeviCompactProfiles hπ iU l jU hjU.lift hred hp hU hLevi hmul K hK
  refine ⟨H, hH, fun t ht f hf => ?_⟩
  obtain ⟨L, hL, hFix⟩ := hf.2.1.2.2
  let g : coverSmoothLevel π L := ⟨f, hf.2.1.1, hf.2.1.2.1, hFix⟩
  obtain ⟨J, hJ, hJf⟩ := hf.2.2.2.1
  have hKill (z) (hz : z ∈ J) : coverEnvelopingValue hcG hf.2.1 z.val = 0 := by
    funext x
    obtain ⟨s, hs⟩ := hf.2.1.2.1 x
    rw [coverEnvelopingValue_of_slice hcG hπ hf.2.1 z.val hs]
    exact hJf z hz x s hs
  obtain ⟨I, hI, hRestrict⟩ :=
    coverParabolicLeviRestriction hπ hσ iU l hjU hG hM hcG hcM rho hred hp hU hLevi hmul hN J hJ
  obtain ⟨hInv, hGrow, _, hSmooth, hAnnihilation⟩ :=
    hRestrict t L hL g hf.1 hf.2.2.2.2 hKill
  obtain ⟨W, hW, _, _, hWf⟩ :=
    exists_finite_coverCompactProfiles (K.comap (ofInfinite F G).toMonoidHom)
      ⟨f, hf.2.1.1⟩ hf.2.2.1
  obtain ⟨V, hV, hVf⟩ := hProfiles t ht W hW
  let : FiniteDimensional ℂ V := hV
  refine ⟨hInv, hSmooth, ?_, ⟨I, hI, fun z hz x s hs => ?_⟩, hGrow⟩
  · exact (hVf f (fun u hu => hf.1 u (Subgroup.mem_sup_left hu)) hWf).isInfiniteSubgroupFinite H
  · change (plotSmoothEnvelopingAction F M hM hcM z.val s).val 1 = 0
    rw [← coverEnvelopingValue_of_slice hcM (coverPullback q hπ) hSmooth z.val hs, hAnnihilation z hz]
    rfl

end Langlands.Covering.CentralCover
