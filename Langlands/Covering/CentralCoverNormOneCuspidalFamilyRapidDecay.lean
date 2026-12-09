import Langlands.Covering.CentralCoverRelativeCuspidalRapidDecay
import Langlands.Global.AdelicNormOneCuspidalFamilyRapidDecay

/-! # Cuspidal rapid decay on a covering norm-one fundamental set -/

noncomputable section

universe u v w

open AlgebraicGeometry CategoryTheory Set
open scoped CategoryTheory.MonObj ContDiff Manifold NNReal Pointwise

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Covering.CentralCover

open Langlands.GroupScheme Langlands.Global Langlands.Automorphic.GroupSchemeFunctions
  Langlands.LinearAlgebra.RationalSpan
open AdelicGroupPoints AdelicSubgroupPoints InfiniteAdelicGroupPoints AdelicSiegelFactors
  RepresentationGrowth WeightedSiegel

variable {F : Type u} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {E : Type v} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  {π : E →* AdelicGroupPoints F G} {σ : AdelicGroupPoints.rationalSubgroup F G →* E}
  {d N : ℕ} (hG : SmoothOfRelativeDimension d G.X.hom)
  (hcalc : AdelicDifferentialCommutator F G hG) (rho : MatrixRepresentation G (Fin N))

local notation "A" => AdelicGroupPoints F G
local notation "height" => adelicHeight F G rho

/-- With a common standard parabolic family and set of norm-one representatives, fixed-level
families cuspidal along the full index have rapid decay controlled by their derivative bounds. -/
def CoverNormOneCuspidalFamilyRapidDecayStatement : Prop :=
  have := ‹IsTopologicalGroup E›
  IsFiniteCentralCovering π → IsRationalLift π σ → IsConnectedReductive G → 0 < N →
  ∃ (P : StandardParabolicFamily F G) (lifts : CoverStandardRadicalLifts P π σ) (S : Set E),
    S ⊆ π ⁻¹' (normOneSubgroup F G : Set A) ∧
    (∀ x : E, π x ∈ normOneSubgroup F G →
      ∃ q : rationalSubgroup F G, σ q * x ∈ S) ∧
    ∀ (L : Subgroup E), IsFiniteLevelSubgroup π L →
    ∀ (I : Type w) (f : I → E → ℂ) (size : I → ℝ), (∀ i, 0 ≤ size i) →
    ∀ (hf : ∀ i, IsSmoothFunction π (f i)),
    (∀ i, IsLeftInvariantUnder σ.range (f i)) →
    (∀ i, IsRightInvariantUnder L (f i)) →
    (∀ i, lifts.IsCuspidalAlong P.top (f i)) →
    ∀ R : ℝ, 0 ≤ R →
    (∀ s : List (smoothModel F d), ∃ C : ℝ, 0 ≤ C ∧ ∀ i x,
      ‖coverEnvelopingValue hcalc (hf i) (adelicDirectionalWordEnveloping hG s) x‖ ≤
        C * height (π x) ^ R * size i) →
    ∀ m : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ i x, x ∈ S → ‖f i x‖ * height (π x) ^ m ≤ C * size i

private theorem top_radical_eq_one (P : StandardParabolicFamily F G)
    (u : adelicPoints F G (standardUnipotent P.i P.ν P.top.val)) : u = 1 := by
  apply Subtype.ext
  have hu := u.property
  change u.val ∈ (standardUnipotent P.i P.ν (simpleRelativeRoots P.i P.ν)).carrier _ at hu
  rw [standardUnipotent_simple_eq_bot] at hu
  exact Subgroup.mem_bot.mp hu

set_option maxHeartbeats 800000 in
theorem coverNormOneCuspidalFamilyRapidDecay :
    CoverNormOneCuspidalFamilyRapidDecayStatement.{u, v, w} (π := π) (σ := σ) hG hcalc rho := by
  classical
  intro hπ hσ hred hN
  obtain ⟨T, i, nu, T₀, j, hS, C, t, W, hW, hcover⟩ :=
    hasFiniteRightSiegelCover_of_connectedReductive F G hred
  let D := canonicalStandardFactors F G T i nu
  let S₀ := weakSiegelProduct F G T i nu D C T₀ j t
  let S : Set E := π ⁻¹' ((S₀ * W) ∩ normOneSubgroup F G)
  let P := StandardParabolicFamily.ofMaximalSplitTorus hred i hS.1 nu hS.2.1
  obtain ⟨lifts⟩ := nonempty_coverStandardRadicalLifts P hπ hσ
  refine ⟨P, lifts, S, fun _ hx => hx.2, ?_, ?_⟩
  · intro x hx
    obtain ⟨q, hq⟩ := hcover (⟨π x, hx⟩ : normOneSubgroup F G)
    let q' : rationalSubgroup F G := ⟨AdelicGroupPoints.rational F G q, ⟨q, rfl⟩⟩
    refine ⟨q', ?_⟩
    change π (σ q' * x) ∈ (S₀ * W) ∩ normOneSubgroup F G
    rw [map_mul, hσ q']
    exact ⟨hq, (normOneSubgroup F G).mul_mem (rationalNormOne F G q).property hx⟩
  intro L hL I f size hsize hf hfR hfL hfC R hR hGrowth m
  let B₀ : StandardIndex F G P.i P.ν := ⟨∅, Set.empty_subset _⟩
  have hT₀ : IsSplitTorus T₀.toGrp := by
    obtain ⟨_, _, _, _, ht₀, _⟩ := hS.2.2.2.2.2.2.2.1
    exact ht₀.1.1
  have hspan : ratSpan
      (((fun a : characterLattice P.T => j ≫ a) '' simpleRelativeRoots P.i P.ν) ∪ ∅) = ⊤ := by
    rw [Set.union_empty]
    exact ratSpan_restrict_simpleRelativeRoots_eq_top relativeRootNegation relativeCharacterRootComplement
      hred hS
  let Ω := compactPrefix F G T i nu D C
  let K := π ⁻¹' ((C.compactSubgroup : Set A) * W)
  have hΩ : IsCompact Ω := isCompact_compactPrefix F G T i nu D C
  have hK : IsCompact K :=
    hπ.isProperMap.isCompact_preimage (C.compact_compactSubgroup.mul hW.isCompact)
  have hΩP : Ω ⊆ (map F (P.P B₀) G (P.p B₀)).toMonoidHom.range := by
    rintro _ ⟨_, ⟨n, _, rfl⟩, _, ⟨md, _, rfl⟩, rfl⟩
    exact (standardParabolicImage F G T i nu).mul_mem
      (standardUnipotentImage_le_parabolic F G T i nu ⟨n, rfl⟩)
      (standardLeviImage_le_parabolic F G T i nu ⟨md.val, rfl⟩)
  obtain ⟨Ωf, hΩf, hSf⟩ :=
    exists_isCompact_finite_weakSiegelProduct F G T i nu T₀ j hT₀ D C t
  let Y := Ωf * (finite F G '' W)
  have hY : IsCompact Y := hΩf.mul (hW.isCompact.image (finite F G).continuous)
  have hRat (b : I) : IsLeftInvariantUnder
      (parabolicRationalLift σ (Standard.parabolicHom P.i P.ν ∅)).range (f b) := by
    rintro _ ⟨q, rfl⟩ x
    exact hfR b _ ⟨_, rfl⟩ x
  have hU (b : I) : IsLeftInvariantUnder (lifts.lift P.top).range (f b) := by
    rintro _ ⟨u, rfl⟩ x
    rw [top_radical_eq_one P u, map_one, one_mul]
  obtain ⟨c, hc, hdecay⟩ :=
    lifts.coverRelativeCuspidalRapidDecay j hG hcalc rho hπ hσ hT₀ hN
      P.top ∅ hspan t 0 le_rfl Ω K hΩ hK hΩP Y hY L hL
      I f size hsize hf hRat hU hfL hfC R hR hGrowth m
  refine ⟨c, hc, fun b x hx => ?_⟩
  obtain ⟨y, hy, w, hw, hprod⟩ := hx.1
  have hfy : finite F G (π x) ∈ Y := by
    rw [← hprod, map_mul]
    exact ⟨_, hSf y hy, _, ⟨w, hw, rfl⟩, rfl⟩
  change y ∈ (Ω * (positiveMap F G T i T₀ j ''
    PositiveRealTorus.weakSimpleRootChamber F T₀ T j G i nu t)) * C.compactSubgroup at hy
  obtain ⟨_, ⟨p, hp, _, ⟨a, ha, rfl⟩, rfl⟩, k, hk, rfl⟩ := hy
  obtain ⟨p', hp'⟩ := hπ.surjective p
  obtain ⟨a', ha'⟩ := hπ.surjective (positiveMap F G T i T₀ j a)
  let k' := (p' * a')⁻¹ * x
  have hx' : p' * a' * k' = x := mul_inv_cancel_left ..
  have hk' : k' ∈ K := by
    change π ((p' * a')⁻¹ * x) ∈ (C.compactSubgroup : Set A) * W
    rw [map_mul, map_inv, map_mul, hp', ha', ← hprod]
    change (p * positiveMap F G T i T₀ j a)⁻¹ *
      (p * positiveMap F G T i T₀ j a * k * w) ∈ (C.compactSubgroup : Set A) * W
    rw [mul_assoc (p * _) k w, inv_mul_cancel_left]
    exact ⟨k, hk, w, hw, rfl⟩
  rw [← hx'] at hfy ⊢
  exact hdecay b p' (hp' ▸ hp) a ha (fun _ h => h.elim)
    (fun _ h => (h.2 h.1).elim) a' ha' k' hk' hfy

end Langlands.Covering.CentralCover
