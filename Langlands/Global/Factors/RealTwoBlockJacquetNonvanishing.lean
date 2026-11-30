import Langlands.Global.Factors.RealTwoBlockJacquetTwist
import Langlands.Global.Factors.RealTwoBlockJacquetSlices
import Langlands.Global.RankinSelberg.RealExactBlockStandardEvaluation
import Langlands.Global.RankinSelberg.RealSmoothWhittakerEvaluation

/-! # A compact-finite vector with nonzero continued Jacquet value at the identity -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open scoped Matrix.Norms.Operator Manifold ContDiff

namespace Langlands.Global.CuspidalPairEisenstein.LocalJacquet.RealTwoBlock

open Langlands.Archimedean Langlands.GeneralLinear Langlands.LocalFactor.Archimedean
open Langlands.Global.RankinSelbergGlobal
open RealGodement RealGodementProfiles RealPrincipalSeries

/-! ## Identity values of exact coefficient maps -/

/-- A nonzero exact Whittaker coefficient map of a rank-matched real standard module has a
compact-finite vector whose coefficient is nonzero at the identity. -/
theorem exists_apply_one_ne_zero {n : ℕ} {ds : List RealBlock} (hr : realRank ds = n + 1) (a : ℝˣ)
    {B : Automorphic.realStandardKFinite (n + 1) ds →ₗ[ℂ] (Langlands.GeneralLinear (n + 1) ℝ → ℂ)}
    (hB : IsRealWhittakerIntertwiner n ds a B) (hB₀ : B ≠ 0) :
    ∃ f, B f 1 ≠ 0 := by
  by_contra! h
  obtain ⟨L, hL⟩ := RealExactBlockStandardEvaluation.realExactBlockStandardEvaluation n ds hr a B hB
  have hzero : ∀ f, L (RealStandardCompactBanach.compactFiniteEquiv ds f).val = 0 := by
    intro f
    have := hL.1 f 1
    rw [map_one, Module.End.one_apply] at this
    rw [this, h f]
  have hL0 : L = 0 := by
    have hd := RealStandardCompactBanach.denseRange_compactFiniteEquiv (r := n) ds
    refine ContinuousLinearMap.ext fun v => ?_
    have hclosed : IsClosed {v | L v = (0 : _ →L[ℂ] ℂ) v} := isClosed_eq L.continuous continuous_const
    exact hd.induction_on v hclosed (fun f => by simpa using hzero f)
  apply hB₀
  refine LinearMap.ext fun f => funext fun g => ?_
  rw [← hL.1 f g, hL0]
  rfl

/-! ## The twisted concatenation -/

variable {r t : ℕ} {p₁ : Fin (r + 1) → Fin 2} {p₂ : Fin (t + 1) → Fin 2}
  {z₁ : Fin (r + 1) → ℂ} {z₂ : Fin (t + 1) → ℂ} {d₁ d₂ : List RealBlock}

/-- The first block shift `s (t+1)/N`. -/
def shift₁ (r t : ℕ) (s : ℂ) : ℂ := s * ((t + 1 : ℕ) : ℂ) / ((r + t + 2 : ℕ) : ℂ)

/-- The second block shift `s (r+1)/N`. -/
def shift₂ (r t : ℕ) (s : ℂ) : ℂ := s * ((r + 1 : ℕ) : ℂ) / ((r + t + 2 : ℕ) : ℂ)

/-- The full exponent vector at the twist `s`. -/
def twistedExponents (z₁ : Fin (r + 1) → ℂ) (z₂ : Fin (t + 1) → ℂ) (s : ℂ) : Fin (r + t + 2) → ℂ :=
  blockCat (fun i => z₁ i + shift₁ r t s) (fun j => z₂ j + -shift₂ r t s)

/-- The twisted concatenation of the two block lists. -/
def twistedList (r t : ℕ) (d₁ d₂ : List RealBlock) (s : ℂ) : List RealBlock :=
  twistC (shift₁ r t s) d₁ ++ twistC (-shift₂ r t s) d₂

theorem realRank_twistedList (hr₁ : realRank d₁ = r + 1) (hr₂ : realRank d₂ = t + 1) (s : ℂ) :
    realRank (twistedList r t d₁ d₂ s) = r + t + 2 := by
  rw [twistedList, RealLeviSlices.realRank_append, realRank_twistC, realRank_twistC, hr₁, hr₂]
  omega

theorem expand_twistedList (he₁ : expand d₁ = characterList p₁ z₁)
    (he₂ : expand d₂ = characterList p₂ z₂) (s : ℂ) :
    expand (twistedList r t d₁ d₂ s) = characterList (blockCat p₁ p₂) (twistedExponents z₁ z₂ s) := by
  rw [twistedList, RealJacquet.expand_append', expand_twistC, expand_twistC, he₁, he₂,
    map_twistBlockC_characterList, map_twistBlockC_characterList, characterList_append]
  rfl

/-- The weights of the induction blocks of the twisted concatenation are those of `d₁ ++ d₂`. -/
theorem realInducedBlockAt_twistedList (hr₁ : realRank d₁ = r + 1) (s : ℂ) {p : ℕ}
    {d : ComplexCharacterData} (hd : realInducedBlockAt (d₁ ++ d₂) p = some d) :
    ∃ d' : ComplexCharacterData, realInducedBlockAt (twistedList r t d₁ d₂ s) p = some d' ∧
      d'.weight = d.weight := by
  by_cases hp : p < r + 1
  · rw [RealLeviSlices.realInducedBlockAt_append_left d₁ d₂ p (by omega)] at hd
    refine ⟨characterOfParams d.weight (d.exponent + shift₁ r t s), ?_, characterOfParams_weight _ _⟩
    rw [twistedList, RealLeviSlices.realInducedBlockAt_append_left _ _ p
      (by rw [realRank_twistC]; omega), realInducedBlockAt_twistC, hd]
    rfl
  · obtain ⟨q, rfl⟩ : ∃ q, p = r + 1 + q := ⟨p - (r + 1), by omega⟩
    rw [← hr₁, RealLeviSlices.realInducedBlockAt_append_right d₁ d₂ q] at hd
    refine ⟨characterOfParams d.weight (d.exponent + -shift₂ r t s), ?_, characterOfParams_weight _ _⟩
    rw [twistedList, ← hr₁, ← realRank_twistC (shift₁ r t s) d₁,
      RealLeviSlices.realInducedBlockAt_append_right, realInducedBlockAt_twistC, hd]
    rfl

/-! ## The nonvanishing profile -/

/-- **Nonvanishing at the identity.** At every twist `s₀` there is an orthogonal compact profile
whose standard section at the twisted exponents lies in the standard module of the twisted
concatenation and has nonzero continued Jacquet value at the identity. -/
theorem exists_profile_jacquet_ne_zero (hr₁ : realRank d₁ = r + 1) (hr₂ : realRank d₂ = t + 1)
    (he₁ : expand d₁ = characterList p₁ z₁) (he₂ : expand d₂ = characterList p₂ z₂) (a : ℝˣ)
    (s₀ : ℂ) :
    ∃ (φ : Matrix.unitaryGroup (Fin (r + t + 2)) ℝ → ℂ) (hφ : IsCompactProfile (blockCat p₁ p₂) φ),
      standardSection (twistedExponents z₁ z₂ s₀) φ ∈
        realStandardModule (r + t + 2) (twistedList r t d₁ d₂ s₀) ∧
      canonicalJacquetFamily (-a) hφ (twistedExponents z₁ z₂ s₀) 1 ≠ 0 := by
  set D := twistedList r t d₁ d₂ s₀
  set Z := twistedExponents z₁ z₂ s₀
  have hrD : realRank D = r + t + 1 + 1 := realRank_twistedList hr₁ hr₂ s₀
  have heD : expand D = characterList (blockCat p₁ p₂) Z := expand_twistedList he₁ he₂ s₀
  have hle : Automorphic.realStandardKFinite (r + t + 2) D ≤
      Automorphic.realStandardKFinite (r + t + 2) (characterList (blockCat p₁ p₂) Z) :=
    heD ▸ realStandardKFinite_le_expand (r + t + 2) D
  set B := canonicalJacquetMap (-a) (blockCat p₁ p₂) Z
  have hB : IsRealWhittakerIntertwiner (r + t + 1) (characterList (blockCat p₁ p₂) Z) a B := by
    have h := (realGodementCanonicalModel (r + t + 1) (-a) (blockCat p₁ p₂) Z).1
    rwa [neg_neg] at h
  have hB₀ : B ≠ 0 := canonicalJacquetMap_ne_zero (r + t + 1) (-a) (blockCat p₁ p₂) Z
  have key := restrict_expand_ne_zero (r + t + 1) D hrD a
  rw [heD] at key
  have hB' := isRealWhittakerIntertwiner_restrict hle hB
  obtain ⟨F, hF⟩ := exists_apply_one_ne_zero hrD a hB' (key hle B hB hB₀)
  set F' := Submodule.inclusion hle F
  have hφ := isCompactProfile_compactRestriction F'.property
  have hss : standardSection Z (compactRestriction F'.val) = F'.val :=
    standardSection_compactRestriction F'.property
  refine ⟨compactRestriction F'.val, hφ, ?_, ?_⟩
  · rw [hss]
    exact F.property.1
  · rw [← canonicalJacquetMap_standardSection]
    have : (⟨standardSection Z (compactRestriction F'.val), standardSection_mem hφ Z⟩ :
        Automorphic.realStandardKFinite (r + t + 2) (characterList (blockCat p₁ p₂) Z)) = F' :=
      Subtype.ext hss
    rw [this]
    exact hF

end Langlands.Global.CuspidalPairEisenstein.LocalJacquet.RealTwoBlock
