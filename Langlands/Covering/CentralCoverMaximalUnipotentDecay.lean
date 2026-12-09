import Langlands.Covering.CentralCoverConstantTermDifferentiation
import Langlands.Covering.CentralCoverMaximalUnipotentOscillation
import Langlands.Global.AdelicUniformDirectionalGrowth

/-! # Decay from one vanishing maximal-parabolic constant term on a covering -/

noncomputable section

universe u v

open AlgebraicGeometry CategoryTheory Filter Set Topology
open scoped Classical CategoryTheory.MonObj ContDiff Manifold NNReal

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Covering.CentralCover

open Langlands.GroupScheme Langlands.Global AdelicGroupPoints InfiniteAdelicGroupPoints
open AdelicSiegelFactors PositiveRealTorus AdelicSubgroupPoints
open Langlands.Automorphic.GroupSchemeFunctions

variable {F : Type u} [Field F] [NumberField F]
  {G U : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] [IsAffine U.X.left]
  (j : U ⟶ G) [IsClosedImmersion j.hom.hom.left]
  {E : Type v} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  {π : E →* AdelicGroupPoints F G}
  {σ : AdelicGroupPoints.rationalSubgroup F G →* E}
  {dG : ℕ} (hG : SmoothOfRelativeDimension dG G.X.hom)
  (hcalc : AdelicDifferentialCommutator F G hG)

local notation "A" => AdelicGroupPoints F G
local notation "Gf" => FiniteAdelicGroupPoints F G
local notation "H" => adelicPoints F G (SubgroupFunctor.range j)
local notation "Γ" => AdelicSubgroupPoints.rationalSubgroup F G (SubgroupFunctor.range j)
local notation "W" => smoothModel F dG

omit [LocallyOfFiniteType G.X.hom] in
private theorem adelicDirectionalWordEnveloping_append_single (s : List W) (X : W) :
    adelicDirectionalWordEnveloping hG (s ++ [X]) =
      adelicDirectionalWordEnveloping hG s * coverDirectionalEnveloping hG X := by
  induction s with
  | nil => simp [adelicDirectionalWordEnveloping, coverDirectionalEnveloping]
  | cons Y s ih =>
    change coverDirectionalEnveloping hG Y * adelicDirectionalWordEnveloping hG (s ++ [X]) =
      (coverDirectionalEnveloping hG Y * adelicDirectionalWordEnveloping hG s) *
        coverDirectionalEnveloping hG X
    rw [ih, mul_assoc]

omit [LocallyOfFiniteType G.X.hom] [IsTopologicalGroup E] in
private theorem coverEnvelopingValue_unit (hπ : IsFiniteCentralCovering π)
    {f : E → ℂ} (hf : IsSmoothFunction π f) :
    coverEnvelopingValue hcalc hf 1 = f := by
  funext x
  obtain ⟨h, hh⟩ := hf.2.1 x
  rw [coverEnvelopingValue_of_slice hcalc hπ hf 1 hh, map_one, Module.End.one_apply]
  have h₁ := hh.self_of_nhds 1 (by simp only [map_one])
  simpa only [mul_one] using h₁.symm

omit [LocallyOfFiniteType G.X.hom] [IsTopologicalGroup E] in
private theorem coverEnvelopingValue_eq_zero_of_eq_zero (hπ : IsFiniteCentralCovering π)
    {f : E → ℂ} (hf : IsSmoothFunction π f) (hzero : f = 0)
    (D : AdelicEnvelopingAlgebra F G hG) : coverEnvelopingValue hcalc hf D = 0 := by
  funext x
  let h : InfinitePlotSmoothFunctions F G := 0
  have hh : IsArchimedeanSlice π f x h.val := Eventually.of_forall fun y a _ => by
    rw [hzero]
    rfl
  rw [coverEnvelopingValue_of_slice hcalc hπ hf D hh]
  change ((plotSmoothEnvelopingAction F G hG hcalc D) 0).val 1 = _
  rw [map_zero]
  rfl

variable {T T₀ : CommGroupScheme (Spec (CommRingCat.of F))}
  (i : T.toGrp ⟶ G) (ν : cocharacterLattice T) (rT : T₀ ⟶ T) {dU : ℕ}

local notation "aG" => positiveMap F G T i T₀ rT

/-- For a function with zero maximal-parabolic constant term, each additional derivative
in the bound gives another inverse power of the corresponding archimedean root scale. -/
def CoverMaximalUnipotentDecayStatement : Prop :=
  have := ‹IsTopologicalGroup E›
  IsFiniteCentralCovering π →
  IsConnectedReductive G → IsMaximalSplitTorus i → IsGenericCocharacter i ν →
  SmoothOfRelativeDimension dU U.X.hom → ConnectedSpace U.X.left → IsUnipotent U →
  ∀ α ∈ simpleRelativeRoots i ν,
  SubgroupFunctor.range j = standardUnipotent i ν (simpleRelativeRoots i ν \ {α}) →
  ∀ (l : H →* E), IsUnipotentLift π σ H l →
  letI := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
  let basis := Module.finBasis ℝ W
  ∀ (Ω : Set A), IsCompact Ω → Ω ⊆ (Subgroup.normalizer (H : Set A) : Set A) →
  ∀ (Yf : Set Gf), IsCompact Yf → ∀ (L : Subgroup E), IsFiniteLevelSubgroup π L →
  ∀ (b : ℝ≥0ˣ) (n : ℕ) (K : Set E), IsCompact K →
  ∃ K' : Set E, IsCompact K' ∧ K ⊆ K' ∧ ∃ C : ℝ, 0 ≤ C ∧
    ∀ p : E, π p ∈ Ω → ∀ a ∈ weakSimpleRootChamber F T₀ T rT G i ν b,
    ∀ t : E, π t = aG a →
    ∀ k ∈ K, finite F G (π (p * t * k)) ∈ Yf →
    ∀ (f : E → ℂ) (hf : IsSmoothFunction π f),
    (∀ q : Γ, ∀ x : E, f (l q.val * x) = f x) →
    IsRightInvariantUnder L f → coverSubgroupConstantTerm j l f = 0 →
    ∀ M : ℝ, 0 ≤ M →
    (∀ k' ∈ K', finite F G (π k') = finite F G (π k) → ∀ (s : List (Fin (Module.finrank ℝ W))),
      s.length = n → ‖coverEnvelopingValue hcalc hf
        (adelicDirectionalWordEnveloping hG (s.map basis)) (p * t * k')‖ ≤ M) →
    ‖f (p * t * k)‖ ≤ C * relativeCharacterDecay rT α a ^ n * M

theorem coverMaximalUnipotentDecay :
    CoverMaximalUnipotentDecayStatement j hG hcalc i ν rT
      (dU := dU) (π := π) (σ := σ) := by
  intro hπ hRed hi hν hU hconn hu α hα hStd l hl
  let := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
  intro basis Ω hΩ hNorm Yf hY L hL b n
  have hOne := coverMaximalUnipotentOscillation j i ν rT hG hcalc
    hπ hRed hi hν hU hconn hu α hα hStd l hl Ω hΩ hNorm Yf hY L hL b
  induction n with
  | zero =>
    intro K hK
    refine ⟨K, hK, subset_rfl, 1, zero_le_one, ?_⟩
    intro p _ a _ t _ k hk _ f hf _ _ _ M _ hM
    have h := hM k hk rfl [] rfl
    change ‖coverEnvelopingValue hcalc hf 1 (p * t * k)‖ ≤ M at h
    rw [coverEnvelopingValue_unit hG hcalc hπ hf] at h
    simpa only [pow_zero, one_mul] using h
  | succ n ih =>
    intro K hK
    obtain ⟨K₁, hK₁, hKK₁, C₁, hC₁, hfirst⟩ := hOne K hK
    obtain ⟨K', hK', hK₁K', C₂, hC₂, hiter⟩ := ih K₁ hK₁
    refine ⟨K', hK', hKK₁.trans hK₁K', C₁ * C₂, mul_nonneg hC₁ hC₂, ?_⟩
    intro p hp a ha t ht k hk hx f hf hfR hfL hfCT M hM hBound
    let r := relativeCharacterDecay rT α a
    have hr : 0 ≤ r := (relativeCharacterDecay_pos rT α a).le
    have hQ := compactSpace_rationalQuotient_range_unipotent F j hU.smooth hconn hu
    obtain ⟨hct, hComm, _⟩ := coverConstantTermDifferentiation F G U j hQ E π dG hG hcalc
      hπ l hl.continuous f hf hfR
    have hdCT (D : AdelicEnvelopingAlgebra F G hG) :
        coverSubgroupConstantTerm j l (coverEnvelopingValue hcalc hf D) = 0 :=
      (hComm D).symm.trans (coverEnvelopingValue_eq_zero_of_eq_zero hG hcalc hπ hct hfCT D)
    have hDer (k' : E) (hk' : k' ∈ K₁) (hk'f : finite F G (π k') = finite F G (π k))
        (x : Fin (Module.finrank ℝ W)) :
        ‖coverEnvelopingValue hcalc hf (coverDirectionalEnveloping hG (basis x))
          (p * t * k')‖ ≤ C₂ * r ^ n * M := by
      have hx' : finite F G (π (p * t * k')) ∈ Yf := by
        simpa only [map_mul, hk'f] using hx
      let D := coverDirectionalEnveloping hG (basis x)
      let df := coverEnvelopingValue hcalc hf D
      have hdf := coverEnvelopingValue_smooth hcalc hπ hf D
      have hdR (q : Γ) (y : E) : df (l q.val * y) = df y := by
        have h := coverEnvelopingValue_left_covariant hcalc hπ hf D (l q.val) 1
          (fun z => by rw [hfR q z, one_mul]) y
        simpa only [one_mul] using h
      have hdL := coverEnvelopingValue_rightInvariant hcalc hπ hf D hL hfL
      refine hiter p hp a ha t ht k' hk' hx' df hdf hdR hdL (hdCT D) M hM ?_
      intro k'' hk'' hk''f s hs
      have h := hBound k'' hk'' (hk''f.trans hk'f) (s ++ [x]) (by simp [hs])
      rw [List.map_append, List.map_cons, List.map_nil,
        adelicDirectionalWordEnveloping_append_single hG, coverEnvelopingValue_mul hcalc hπ hf] at h
      exact h
    have h := hfirst p hp a ha t ht k hk hx f hf hfR hfL (C₂ * r ^ n * M)
      (mul_nonneg (mul_nonneg hC₂ (pow_nonneg hr _)) hM) hDer
    rw [hfCT, Pi.zero_apply, sub_zero] at h
    calc
      ‖f (p * t * k)‖ ≤ C₁ * r * (C₂ * r ^ n * M) := h
      _ = (C₁ * C₂) * r ^ (n + 1) * M := by rw [pow_succ]; ring

end Langlands.Covering.CentralCover
