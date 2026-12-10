import Langlands.Covering.CentralCoverFixedProfileInterior
import Langlands.Covering.CentralCoverFixedProfileConstantTerm
import Langlands.Covering.CentralCoverNormOneCuspidalFamilyRapidDecay
import Langlands.Covering.CentralCoverNormOneQuotientMeasure

/-! # Rapid decay of covering automorphic cusp forms on norm-one representatives -/

noncomputable section

universe u v

open AlgebraicGeometry CategoryTheory Set
open scoped Classical CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Covering.CentralCover

open Langlands.GroupScheme Langlands.Global AdelicGroupPoints InfiniteAdelicGroupPoints
open Langlands.Automorphic.GroupSchemeFunctions RepresentationGrowth

variable {F : Type u} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {E : Type v} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  {π : E →* AdelicGroupPoints F G} {σ : AdelicGroupPoints.rationalSubgroup F G →* E}
  (hπ : IsFiniteCentralCovering π) (hσ : IsRationalLift π σ)
  {d N : ℕ} (hsmooth : SmoothOfRelativeDimension d G.X.hom)
  (hcalc : AdelicDifferentialCommutator F G hsmooth) (rho : MatrixRepresentation G (Fin N))

local notation "height" => adelicHeight F G rho
local notation "A" => AdelicEnvelopingAlgebra F G hsmooth

include hπ in
/-- Every archimedean derivative of an automorphic covering function admits a
height bound with one exponent, provided its archimedean compact is maximal. -/
theorem exists_coverAutomorphicDerivativeHeightBound (hG : IsConnectedReductive G)
    {K : Subgroup (InfiniteAdelicGroupPoints F G)} (hK : CompactIwasawa.IsMaximalCompact K)
    (hN : 0 < N) {Γ : Subgroup E} {f : E → ℂ}
    (hf : IsCoverAutomorphicFunctionOn hsmooth hcalc π Γ K rho f) :
    ∃ r : ℝ, 0 ≤ r ∧ ∀ D : A, ∃ C : ℝ, 0 ≤ C ∧
      ∀ x, ‖coverEnvelopingValue hcalc hf.2.1 D x‖ ≤ C * height (π x) ^ r := by
  obtain ⟨L, hL, hFix⟩ := hf.2.1.2.2
  let g : coverSmoothLevel π L := ⟨f, hf.2.1.1, hf.2.1.2.1, hFix⟩
  obtain ⟨J, hJ, hAnn⟩ := hf.2.2.2.1
  obtain ⟨W, hW, _, _, hProf⟩ :=
    exists_finite_coverCompactProfiles K ⟨f, hf.2.1.1⟩ hf.2.2.1
  have hKill (z) (hz : z ∈ J) : coverSmoothLevelEnvelopingAction hπ hsmooth hcalc hL z.val g = 0 := by
    apply Subtype.ext
    funext x
    obtain ⟨s, hs⟩ := hf.2.1.2.1 x
    change coverEnvelopingValue hcalc hf.2.1 z.val x = 0
    rw [coverEnvelopingValue_of_slice hcalc hπ hf.2.1 z.val hs]
    exact hAnn z hz x s hs
  obtain ⟨s, r, hs, hr, hBnd⟩ :=
    (coverModerateGrowth_iff_heightBound (π := π) rho hN f).mp hf.2.2.2.2
  refine ⟨r, hr, fun D => ?_⟩
  obtain ⟨C, hC, h⟩ :=
    coverFixedProfileDerivativeHeightBound hπ K hL hsmooth hcalc hG hK J hJ W hW rho hN hr D
  exact ⟨C * s, mul_nonneg hC hs.le, h g hKill hProf s hs.le hBnd⟩

variable [IsAffineHom G.X.hom]

/-- One standard family and one set of norm-one representatives suffice for the
rapid decay estimates of covering automorphic functions cuspidal along the full index. -/
def CoverAutomorphicCuspidalRapidDecayStatement : Prop :=
  have := ‹IsTopologicalGroup E›
  have := hπ
  IsConnectedReductive G → 0 < N →
  ∃ (P : StandardParabolicFamily F G) (lifts : CoverStandardRadicalLifts P π σ) (S : Set E),
    (∀ x : coverNormOneSubgroup π,
      ∃ q : rationalNormOneSubgroup F G, (coverNormOneRationalLift hσ q * x).val ∈ S) ∧
    ∀ K : Subgroup (InfiniteAdelicGroupPoints F G), CompactIwasawa.IsMaximalCompact K →
      ∀ f : E → ℂ, IsCoverAutomorphicFunctionOn hsmooth hcalc π σ.range K rho f →
        lifts.IsCuspidalAlong P.top f →
        ∀ m : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ S, ‖f x‖ * height (π x) ^ m ≤ C

theorem coverAutomorphicCuspidalRapidDecay :
    CoverAutomorphicCuspidalRapidDecayStatement hπ hσ hsmooth hcalc rho := by
  intro hG hN
  obtain ⟨P, lifts, S, _, hRep, hDecay⟩ :=
    coverNormOneCuspidalFamilyRapidDecay.{u,v,0} hsmooth hcalc rho hπ hσ hG hN
  refine ⟨P, lifts, S, ?_, fun K hK f hf hc m => ?_⟩
  · intro x
    obtain ⟨q, hq⟩ := hRep x.val x.property
    obtain ⟨y, hy⟩ := q.property
    let b : rationalNormOneSubgroup F G := ⟨rationalNormOne F G y, ⟨y, rfl⟩⟩
    have hb : rationalNormOneSubgroupInclusion F G b = q := Subtype.ext hy
    refine ⟨b, ?_⟩
    change σ (rationalNormOneSubgroupInclusion F G b) * x.val ∈ S
    rw [hb]
    exact hq
  · obtain ⟨r, hr, hBound⟩ :=
      exists_coverAutomorphicDerivativeHeightBound hπ hsmooth hcalc rho hG hK hN hf
    obtain ⟨L, hL, hFix⟩ := hf.2.1.2.2
    obtain ⟨C, hC, h⟩ := hDecay L hL Unit (fun _ => f) (fun _ => 1)
      (fun _ => zero_le_one) (fun _ => hf.2.1) (fun _ => hf.1) (fun _ => hFix) (fun _ => hc)
      r hr (fun w => by
        obtain ⟨B, hB, hD⟩ := hBound (adelicDirectionalWordEnveloping hsmooth w)
        refine ⟨B, hB, fun _ x => ?_⟩
        simpa only [mul_one] using hD x) m
    exact ⟨C, hC, fun x hx => by simpa only [mul_one] using h () x hx⟩

end Langlands.Covering.CentralCover
