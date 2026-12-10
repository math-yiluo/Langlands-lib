import Langlands.Global.StandardConjugateLeviRadical
import Langlands.Covering.CentralCoverIntertwiningConjugateTarget
import Langlands.Covering.CentralCoverLeviFibreConstantTerm
import Langlands.Covering.CentralCoverParabolicConstantTermInvariance
import Langlands.Covering.CentralCoverSolutionComponents
import Langlands.Global.AdelicLeviFibreCuspidality

/-! # Intrinsic cuspidality of Levi fibres on a finite central covering -/

noncomputable section

universe u v

open AlgebraicGeometry CategoryTheory
open scoped Classical CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Covering.CentralCover

open Langlands.GroupScheme Langlands.Global AdelicGroupPoints AdelicSubgroupPoints
open StandardParabolicFamily

variable {F : Type u} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {E : Type v} [Group E] [TopologicalSpace E]

/-- Intrinsic cuspidality on the covering means vanishing periods along the
unipotent radicals of all proper rational parabolics. -/
def IsCoverCuspidal (π : E →* AdelicGroupPoints F G)
    (σ : AdelicGroupPoints.rationalSubgroup F G →* E) (f : E → ℂ) : Prop :=
  ∀ (P U : GroupScheme (Spec (CommRingCat.of F))) (p : P ⟶ G) (r : U ⟶ P)
    [IsAffine U.X.left] [IsClosedImmersion (r ≫ p).hom.hom.left],
    IsParabolicSubgroup p → LeviSubgroup.IsGeometricUnipotentRadical r →
    SubgroupFunctor.range p ≠ ⊤ →
    ∀ (j : adelicPoints F G (SubgroupFunctor.range (r ≫ p)) →* E),
      IsUnipotentLift π σ _ j → coverSubgroupConstantTerm (r ≫ p) j f = 0

variable [IsAffineHom G.X.hom] [IsTopologicalGroup E]
  (fam : StandardParabolicFamily F G)
  {π : E →* AdelicGroupPoints F G} {σ : AdelicGroupPoints.rationalSubgroup F G →* E}
  (hπ : IsFiniteCentralCovering π) (hσ : IsRationalLift π σ)
  (lifts : CoverStandardRadicalLifts fam π σ)

local notation "Idx" => StandardIndex F G fam.i fam.ν
local notation "q[" P "]" => (fam.l P ≫ fam.p P)
local notation "j[" P "]" => ContinuousMonoidHom.toMonoidHom
  (AdelicGroupPoints.map F (fam.M P) G q[P])

/-- Relative cuspidality along a standard parabolic implies intrinsic cuspidality
of each right-translated fibre on its induced Levi covering. -/
def CoverLeviFibreCuspidalityStatement : Prop :=
  have := ‹IsTopologicalGroup E›
  have := hπ
  ∀ (P : Idx) (jP : parabolicUnipotentImage F (fam.p P) (fam.iU P) →* E),
    IsUnipotentLift π σ _ jP →
    ∀ (f : E → ℂ), Continuous f →
      IsLeftInvariantUnder (parabolicCoverSubgroup σ (fam.iU P) (fam.l P) jP) f →
      lifts.IsCuspidalAlong P f → ∀ t : E,
        IsCoverCuspidal (coverPullbackProjection π j[P]) (coverPullbackRationalLift q[P] hσ)
          (coverPullbackRestriction (π := π) q[P] t f)

set_option maxHeartbeats 850000 in
theorem coverLeviFibreCuspidality : CoverLeviFibreCuspidalityStatement fam hπ hσ lifts := by
  intro P jP hJP f hf hInv hCusp t
  let M := fam.M P
  let πM := coverPullbackProjection π j[P]
  let σM := coverPullbackRationalLift q[P] hσ
  let hπM := coverPullback q[P] hπ
  let hσM := isRationalLift_coverPullback q[P] hσ
  let aM := coverPullbackToAmbient π j[P]
  let fiber := coverPullbackRestriction (π := π) q[P] t f
  have hFiberInv : IsLeftInvariantUnder σM.range fiber := by
    rintro _ ⟨r, rfl⟩ x
    change f (aM (σM r * x) * t) = f (aM x * t)
    rw [map_mul, coverPullbackToAmbient_rationalLift, mul_assoc]
    apply hInv
    apply Subgroup.mem_sup_right
    refine ⟨coverPullbackRationalMap q[P] r, ?_, rfl⟩
    obtain ⟨y, hy⟩ := r.property
    exact ⟨y, congrArg (AdelicGroupPoints.map F M G q[P]) hy⟩
  change IsCoverCuspidal πM σM fiber
  intro P' V p' r _ _ hPar hRad hProper j₀ hJ₀
  obtain ⟨Q, hQP, c, hc⟩ := fam.exists_conjugate_radical_of_proper P p' r hPar hRad hProper
  let k₀ := r ≫ p'
  let k := k₀ ≫ (M.innerIso c).hom
  have hk₀ : IsClosedSubgroup k₀ := ‹IsClosedImmersion (r ≫ p').hom.hom.left›
  have hk : IsClosedSubgroup k := (IsClosedSubgroup.comp_iso_iff k₀ (M.innerIso c)).mpr hk₀
  let : IsClosedImmersion k.hom.hom.left := hk
  let : Smooth V.X.hom := hRad.1.smooth
  let hY := compactSpace_rationalQuotient_range_unipotent F k hRad.1.smooth
    hRad.1.connectedSpace hRad.1.isUnipotent
  obtain ⟨jV, hJV, _⟩ := coverUnipotentLift F M V k hk hRad.1.isUnipotent
    inferInstance _ πM σM hπM hσM
  obtain ⟨jQ, hJQ, _⟩ := hπ.existsUnique_parabolicUnipotentLift hσ
    (fam.isCompatible Q).parabolic (fam.isUnipotentRadical Q)
  let jP' := coverRepresentedRadicalLift (fam.iU P) jP
  let jQ' := coverRepresentedRadicalLift (fam.iU Q) jQ
  let hJP' := isUnipotentLift_coverRepresentedRadicalLift (fam.iU P) jP hJP
  let hJQ' := isUnipotentLift_coverRepresentedRadicalLift (fam.iU Q) jQ hJQ
  have hP (x : E) (hx : x ∈ jP'.range) (y : E) : f (x * y) = f y := by
    apply hInv x (Subgroup.mem_sup_left ?_) y
    obtain ⟨u, rfl⟩ := hx
    exact ⟨Subgroup.inclusion (adelicPoints_range_le_parabolicUnipotentImage F (fam.p P) (fam.iU P)) u,
      rfl⟩
  have hZero (m : CoverPullback π j[P]) : coverSubgroupConstantTerm k jV fiber m = 0 := by
    rw [coverLeviFibreConstantTerm fam k hπ hσ hQP.le hc hRad.1.isUnipotent hY
      jP' jQ' jV hJP'.lift hJQ'.lift hJV f t hf hP hFiberInv m,
      lifts.coverSubgroupConstantTerm_eq_constantTerm hπ hσ (fam.iU Q ≫ fam.p Q) Q
        (fam.range_radical_eq_standardUnipotent Q) jQ' hJQ', hCusp Q hQP]
    rfl
  funext m
  have he := coverSubgroupConstantTerm_conjugate c k₀ k rfl hRad.1.isUnipotent
    hπM hσM hJ₀ hJV hFiberInv m
  exact he.symm.trans (hZero _)

end Langlands.Covering.CentralCover
