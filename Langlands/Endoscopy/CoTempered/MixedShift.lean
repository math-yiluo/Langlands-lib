import Langlands.Endoscopy.CoTempered.MixedGamma
import Langlands.Endoscopy.CoTempered.MixedCharacter

/-! # The component comparison of AGIKMS Lemma 7.6.2

In case (c) of Lemma 7.2.3 the value of `s_u` on the original member and on the
smaller mixed member differ by the sign `jacquetSign`, after correcting by the
mixed cross ratio of gamma factors. Combined with the gamma comparison of
`MixedGammaStatement`, equation (⋆) for the smaller mixed data implies (⋆) for
the original data.
-/

noncomputable section
open Filter Topology
namespace Langlands.Endoscopy.CoTempered
open Parameter Langlands.Endoscopy.LocalFactor JacquetBlocks MixedReplacement

universe u g r i o w v j

variable {W : Type w} [DecidableEq W]

namespace MixedShift

/-- The replacement of case (c) with GL block `ψ_GL = ρ_GL ⊠ S₁ ⊠ S_n`, where
`ρ_GL` is the class `X.block` and `n` the Arthur length `X.D.b`. -/
def replacement (X : StarCaseData.{u,g,r,i,o,w} W) (C : StarChain X.φ₀ X.p₀)
    (dual : W → W) (hρ : dual C.ρ = C.ρ) (hg : dual X.block = X.block) :
    MixedReplacement W :=
  C.mixed dual (X.block, X.D.factors.b) hρ hg

/-- The data of Lemma 7.6.2 on the tempered sides, with `b = X.block` and
`n = X.D.b`. The Aubert dual `σ` of `π₀` and the marked highly non-tempered
summand realize `⟨s_u, π⟩_ψ` as in §7.4. The member `σ'` is `σ₀'` of §7.6, with the
parameter and character given by `MixedCharacterStatement`. The representation `τ`
is the tempered label of the Aubert dual `π̂'` of the smaller mixed member: a
constituent of `ρ_GL ⋊ σ₀'`, so that `⟨ŝ_u, π̂'⟩` is the value of `τ` at the
generator of `(b, n)`. The remaining fields are the Jacquet conditions on `τ` used
in the proof of Lemma 7.6.2:
* `endpoint`: when `b = ρ`, `t = d ≤ n`, the derivatives lower `(ρ, n)` to `(ρ, d)`
  and the full derivative at `d` then vanishes;
* `upper`, `lower`: the occurrences of Lemma 7.1.3 for `ρ_GL ⋊ σ₀'`, as in
  `Setting.Inputs`, outside the case of `endpoint` for `lower`;
* `choice`: for odd `n` with no block over `b` in `σ₀'`, the choice of
  Definition 6.4.1 for `π̂'` agrees with that for `π̂`. -/
structure Data (X : StarCaseData.{u,g,r,i,o,w} W) (C : StarChain X.φ₀ X.p₀) where
  S : DerivativeSystem.{w,v} W
  criterion : S.Criterion
  σ : S.Rep
  pos : ∀ z ∈ X.φ₀, 0 < z.2
  param : S.param σ = X.φ₀
  values : ∀ c e, (c, e) ∈ X.φ₀ → X.p₀ c e = correction X.φ₀ c e * S.gen σ c e
  mark : JacquetMark.{u,g,r,i,o,w,v,j} S X σ
  dual : W → W
  selfDual : ∀ z ∈ X.φ₀, dual z.1 = z.1
  hρ : dual C.ρ = C.ρ
  hg : dual X.block = X.block
  σ' : S.Rep
  param' : S.param σ' = natBlocks (replacement X C dual hρ hg).blocks.base
  gen' : ∀ c e, (c, e) ∈ S.param σ' →
    S.gen σ' c e = shifted (S.gen σ) C.ρ (C.d + 2) C.t c e
  τ : S.Rep
  paramτ : S.param τ = S.param σ' + Multiset.replicate 2 (X.block, X.D.b)
  restrict : ∀ c e, (c, e) ∈ S.param σ' → S.gen τ c e = S.gen σ' c e
  endpoint : X.block = C.ρ → C.t = C.d → C.d ≤ X.D.b →
    ∃ τ', S.chain C.ρ X.D.b ((X.D.b - C.d) / 2) τ = some τ' ∧ S.deriv C.ρ C.d τ' = none
  upper : X.D.b < upperNeighbor (S.param σ') X.block X.D.b →
    S.chain X.block (upperNeighbor (S.param σ') X.block X.D.b)
        ((upperNeighbor (S.param σ') X.block X.D.b - X.D.b) / 2) σ' ≠ none →
    S.chain X.block (upperNeighbor (S.param σ') X.block X.D.b)
        ((upperNeighbor (S.param σ') X.block X.D.b - X.D.b) / 2) τ ≠ none
  lower : ¬(X.block = C.ρ ∧ C.t = C.d ∧ C.d ≤ X.D.b) →
    (∀ e, (X.block, e) ∈ S.param σ' → e < X.D.b) →
    S.chain X.block X.D.b ((X.D.b - lowerNeighbor (S.param σ') X.block X.D.b) / 2) τ ≠ none
  choice : ¬Even X.D.b → (∀ e, (X.block, e) ∉ S.param σ') →
    S.gen τ X.block X.D.b = S.gen (mark.T.dual mark.summand) X.block X.D.b

namespace Data
variable {X : StarCaseData.{u,g,r,i,o,w} W} {C : StarChain X.φ₀ X.p₀}
  (M : Data.{u,g,r,i,o,w,v,j} X C)

/-- The value `⟨ŝ_u, π̂'⟩`: the generator value of the tempered label `τ` of `π̂'`
at the GL block. -/
def value : ℂ := M.S.gen M.τ X.block X.D.b

/-- The sign `(-1)^(r(ψ̂') - r(ψ̂'_+) - r(ψ̂'_-))`, on the infinitesimal blocks of `ψ̂'`:
the diagonal restriction of the smaller mixed parameter together with the GL pair. -/
def rankSign : ℂ :=
  let R := replacement X C M.dual M.hρ M.hg
  correction (natBlocks (R.blocks.extend R.blocks.diagonal)) X.block X.D.b

end Data
end MixedShift

/-- Lemma 7.6.2 and the final induction step of case (c). Assume the comparison of
Corollary 4.5.3 on the smaller mixed side: near zero, the rank sign of `ψ̂'` times
the mixed cross ratio tends to `⟨s_u, π'⟩_ψ' / ⟨ŝ_u, π̂'⟩`. Then the mixed cross
ratio tends to `jacquetSign · ⟨s_u, π'⟩_ψ' / ⟨s_u, π⟩_ψ`. With equal Arthur length
and residual value, (⋆) for the smaller data implies (⋆) for the original data. -/
def MixedShiftStatement : Prop :=
  MixedReplacementStatement.{w} → MixedGammaStatement.{u,g,r,i,o,w} →
    InitialZetaStatement → RawZetaStatement → JacquetZetaStatement.{w} →
    ∀ {W : Type w} [DecidableEq W] (X : StarCaseData.{u,g,r,i,o,w} W)
      (C : StarChain X.φ₀ X.p₀) (D' : StarData.{u,g,r,i,o}),
    C.CaseC → ∀ (H : MixedGamma.Expansion X C D') (M : MixedShift.Data.{u,g,r,i,o,w,v,j} X C),
      ExtendsAtZero (fun z => M.rankSign *
          MixedCross.ratio X.D.factors.lift X.D.factors.ψE X.D.factors.μ H.A
            (swapRep X.D.factors.gl) z)
        (D'.ambientValue / M.value) →
      D'.b = X.D.b → D'.residualValue = X.D.residualValue → D'.ambientValue ^ 2 = 1 →
      ExtendsAtZero (MixedCross.ratio X.D.factors.lift X.D.factors.ψE X.D.factors.μ H.A
          (swapRep X.D.factors.gl))
        (jacquetSign X.block C.ρ X.D.b C.d C.t * D'.ambientValue / X.D.ambientValue) ∧
      (D'.Equation → X.D.Equation)

end Langlands.Endoscopy.CoTempered
