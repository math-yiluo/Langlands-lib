import Langlands.Covering.CentralCoverChamberRemainder
import Langlands.Global.AdelicNormOneCuspidalFamilyRapidDecay

/-! # Removing maximal constant terms on a norm-one fundamental set -/

noncomputable section

universe u v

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

open CoverStandardRadicalLifts
set_option maxHeartbeats 1800000

/-- A norm-one fundamental set of pairs consisting of a representative and
a possible root for subtraction. The rapid decay requirement applies to all
smooth functions with polynomial growth uniform over derivatives. -/
def IsRapidRemainderSet (P : StandardParabolicFamily F G) (lifts : CoverStandardRadicalLifts P π σ)
    (S : Set (E × Option P.top.val)) : Prop :=
  (∀ x s, (x,s) ∈ S → π x ∈ normOneSubgroup F G) ∧
  (∀ x : E, π x ∈ normOneSubgroup F G →
    ∃ (q : rationalSubgroup F G) (s : Option P.top.val), (σ q * x,s) ∈ S) ∧
  ∀ (f : E → ℂ) (hf : IsSmoothFunction π f), IsLeftInvariantUnder σ.range f →
  ∀ R : ℝ, 0 ≤ R → (∀ D : AdelicEnvelopingAlgebra F G hG, ∃ C : ℝ, 0 ≤ C ∧ ∀ x,
      ‖coverEnvelopingValue hcalc hf D x‖ ≤ C * height (π x) ^ R) →
  ∀ m : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ x s, (x,s) ∈ S →
    ‖lifts.chamberRemainder P.top s f x‖ * height (π x) ^ m ≤ C

/-- A single set of tagged representatives works for all functions and levels. -/
theorem exists_rapidRemainderSet (hπ : IsFiniteCentralCovering π) (hσ : IsRationalLift π σ)
    (hred : IsConnectedReductive G) (hN : 0 < N) :
    ∃ (P : StandardParabolicFamily F G) (lifts : CoverStandardRadicalLifts P π σ)
      (S : Set (E × Option P.top.val)), IsRapidRemainderSet hG hcalc rho P lifts S := by
  classical
  obtain ⟨T, i, nu, T₀, j, hS, C, t, W, hW, hcover⟩ :=
    hasFiniteRightSiegelCover_of_connectedReductive F G hred
  let D := canonicalStandardFactors F G T i nu
  let S₀ := weakSiegelProduct F G T i nu D C T₀ j t
  let S₁ : Set E := π ⁻¹' ((S₀ * W) ∩ normOneSubgroup F G)
  let P := StandardParabolicFamily.ofMaximalSplitTorus hred i hS.1 nu hS.2.1
  obtain ⟨lifts⟩ := nonempty_coverStandardRadicalLifts P hπ hσ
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
  let S : Set (E × Option P.top.val) := {z | z.1 ∈ S₁ ∧
    ∃ p : E, π p ∈ Ω ∧ ∃ a ∈ PositiveRealTorus.weakSimpleRootChamber F T₀ T j G i nu t,
      ∃ a' : E, π a' = positiveMap F G T i T₀ j a ∧ ∃ k ∈ K, p * a' * k = z.1 ∧
        ∀ u, rootLog j P.top a u ≤ rootLog j P.top a z.2}
  have htags (x : E) (hx : x ∈ S₁) : ∃ s, (x,s) ∈ S := by
    obtain ⟨y, hy, w, hw, hprod⟩ := hx.1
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
    obtain ⟨s,hs⟩ := exists_largest_rootLog j P.top a
    exact ⟨s, hx, p', hp' ▸ hp, a, ha, a', ha', k', hk', hx', hs⟩
  refine ⟨P, lifts, S, fun _ _ hx => hx.1.2, ?_, ?_⟩
  · intro x hx
    obtain ⟨q, hq⟩ := hcover (⟨π x, hx⟩ : normOneSubgroup F G)
    let q' : rationalSubgroup F G := ⟨AdelicGroupPoints.rational F G q, ⟨q, rfl⟩⟩
    refine ⟨q', htags _ ?_⟩
    change π (σ q' * x) ∈ (S₀ * W) ∩ normOneSubgroup F G
    rw [map_mul, hσ q']
    exact ⟨hq, (normOneSubgroup F G).mul_mem (rationalNormOne F G q).property hx⟩
  intro f hf hfR R hR hGrowth m
  obtain ⟨L,hL,hfL⟩ := hf.2.2
  obtain ⟨c, hc, hdecay⟩ := lifts.chamberRemainder_decay j hG hcalc rho hπ hσ hT₀ hN
    P.top ∅ hspan t 0 le_rfl Ω K hΩ hK hΩP Y hY L hL f hf hfR hfL R hR hGrowth m
  refine ⟨c, hc, fun x s hx => ?_⟩
  obtain ⟨hx, p, hp, a, ha, a', ha', k, hk, heq, hs⟩ := hx
  obtain ⟨y, hy, w, hw, hprod⟩ := hx.1
  have hfy : finite F G (π x) ∈ Y := by
    rw [← hprod, map_mul]
    exact ⟨_, hSf y hy, _, ⟨w, hw, rfl⟩, rfl⟩
  change p * a' * k = x at heq
  rw [← heq] at hfy ⊢
  exact hdecay p hp a ha (fun _ h => h.elim) (fun _ h => (h.2 h.1).elim) a' ha' k hk hfy s hs

end Langlands.Covering.CentralCover
