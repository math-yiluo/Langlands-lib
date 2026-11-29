import Langlands.Global.RankinSelberg.RealBlockMultiplierWeakTaylor
import Langlands.Global.RankinSelberg.RealStandardSmoothTaylor
import Langlands.Representation.Archimedean.RealAffineBlockWord
import Langlands.Representation.Archimedean.RealRegularizedCrossingGrowth

/-! # Smooth Taylor operators of affine block crossing words -/

noncomputable section

open Filter Langlands.Archimedean Langlands.LocalFactor.Archimedean
open scoped Topology

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Global.RankinSelbergGlobal.RealStandardCompactBanach

open InductionStages RealAffineBlockCrossing RealAffineCharacterCrossing
open RealBlockFrobeniusMap RealCharacterPair RealCharacterPairReducible
open RealRegularizedCrossingSymbols WeakTaylorAffineIntertwiner

variable {r m : ℕ} {ds es : List RealBlock} {p : ℕ}

local notation "N" => r + 1
local notation:max "V" b:max => Automorphic.realStandardKFinite N b

private theorem hasSmoothTaylor_crossingSymbol (a b : RealCharacterData) (s t : ℂ)
    (h : ∀ z, IsBlockFrobData N ds es p (pairParity a b) (sigma0 a b) (crossingSymbol a b s t z)) :
    HasSmoothTaylor (r := r) (fun z => blockFrobMap (h z)) := by
  let μ := crossingSymbol a b s t
  have hdata : ∀ᶠ z in 𝓝 (0 : ℂ), IsBlockFrobData N ds es p (pairParity a b) (sigma0 a b) (μ z) :=
    Filter.Eventually.of_forall h
  have hμ (j : ℤ) : AnalyticAt ℂ (fun z => μ z j) 0 :=
    analyticAt_symbol (a.exponent - b.exponent) (pairParity a b) (s - t) j
  obtain ⟨han, hA⟩ := realBlockMultiplierWeakTaylor μ (fun z => blockFrobMap (h z)) hdata
    (Filter.Eventually.of_forall fun z => ⟨h z, rfl⟩) hμ
  have hε : 0 ≤ pairParity a b := by rcases pairParity_eq a b with h₀ | h₁ <;> simp [*]
  obtain ⟨R, B, d, hR, hB, hg⟩ := realRegularizedCrossingGrowth
    (a.exponent - b.exponent) (pairParity a b) (s - t) hε
  obtain ⟨C, hC⟩ := exists_continuous_blockMultiplierCoefficients hdata d
    (fun k => ⟨(k.factorial : ℝ) * B / R ^ k, by positivity, hg k⟩)
  exact ⟨fun d => blockFrobMap (isBlockFrobData_blockMultiplierCoefficient hdata d), C, han, hA, hC⟩

variable {xs ys pre post : List (RealBlock × ℂ)}

/-- Every finite character word has continuous Taylor maps in the genuine
smooth topologies, with arbitrary surrounding blocks. -/
theorem hasSmoothTaylor_stagedMap (w : CharacterWord m xs ys)
    (hn : realRank (pre.map Prod.fst) + m + realRank (post.map Prod.fst) = N) :
    HasSmoothTaylor (r := r) (w.stagedMap pre post hn) := by
  induction w with
  | nil => exact HasSmoothTaylor.identity
  | @cons p q a b s t ys hx hst w ih =>
    let h := crossingData_staged pre post hn hx
    have hT := hasSmoothTaylor_crossingSymbol a b s t h
    change HasSmoothTaylor (fun z => (w.stagedMap pre post hn z).comp (blockFrobMap (h z)))
    exact hT.comp ih (Filter.Eventually.of_forall fun z k f =>
      blockFrobMap_rightTranslation (h z) (toUnitary N k) f)

variable {ds₀ es₀ : List (RealBlock × ℂ)}

/-- Restrict the Taylor maps through the two genuine smooth model inclusions. -/
theorem hasSmoothTaylor_forwardMarked {w : CharacterWord m xs ys}
    {hn : realRank (pre.map Prod.fst) + m + realRank (post.map Prod.fst) = N}
    (h : IsWordRestriction w ds₀ es₀ pre post hn) : HasSmoothTaylor (r := r) h.forwardMarked := by
  have h₁ : markedKF N (pre ++ ds₀ ++ post) ≤ ambientKF N pre xs post := by
    simpa only [markedKF, List.map_append] using h.source_le
  have h₂ : markedKF N (pre ++ es₀ ++ post) ≤ ambientKF N pre ys post := by
    simpa only [markedKF, List.map_append] using h.target_le
  apply (hasSmoothTaylor_stagedMap w hn).restrict h₁ h₂
  filter_upwards [h.eventually_inclusions] with z hz f
  let g := (ambientEquiv N pre ds₀ post).symm f
  have hi : Submodule.inclusion h₁ f = Submodule.inclusion h.source_le g := Subtype.ext rfl
  rw [hi, ← hz.1 g]
  apply Subtype.ext
  rfl

theorem hasSmoothTaylor_backwardMarked {w : CharacterWord m xs ys}
    {hn : realRank (pre.map Prod.fst) + m + realRank (post.map Prod.fst) = N}
    (h : IsWordRestriction w ds₀ es₀ pre post hn) : HasSmoothTaylor (r := r) h.backwardMarked :=
  hasSmoothTaylor_forwardMarked h.reverse

/-- Both directions of a finite affine block word admit smooth Taylor maps. -/
def RealAffineBlockTaylorStatement (r : ℕ) : Prop :=
  ∀ {bs cs : List (RealBlock × ℂ)} (w : BlockWord (r + 1) bs cs),
    HasSmoothTaylor (r := r) w.forward ∧ HasSmoothTaylor (r := r) w.backward

theorem realAffineBlockTaylor : RealAffineBlockTaylorStatement r := by
  intro bs cs w
  induction w with
  | id => exact ⟨HasSmoothTaylor.identity, HasSmoothTaylor.identity⟩
  | adjacent pre post a b s t hn w h => exact ⟨hasSmoothTaylor_forwardMarked h, hasSmoothTaylor_backwardMarked h⟩
  | comp u v hu hv =>
    exact ⟨hu.1.comp hv.1 (u.isAffineReciprocal.mono fun _ h => h.1),
      hv.2.comp hu.2 (v.isAffineReciprocal.mono fun _ h => h.2.1)⟩

end Langlands.Global.RankinSelbergGlobal.RealStandardCompactBanach
