import Langlands.Endoscopy.CoTempered.JacquetStepA
import Langlands.Endoscopy.CoTempered.MixedCross

/-! # The gamma factors in the last inductive case of AGIKMS §7.6

In case (c) of Lemma 7.2.3 the smaller parameter `ψ₀'` replaces `m - 1` blocks
`ρ₁ ⊠ S₁ ⊠ S_d` and the block `ρ₁ ⊠ S₁ ⊠ S_t` by `m - 2` blocks `ρ₁ ⊠ S₁ ⊠ S_(d-2)`
and the mixed block `ρ₁ ⊠ S₂ ⊠ S_(d-1)`. The quotient of the two scalar ratios,
corrected by the gamma quotient of Lemma 7.6.2, is the product of case (a).
-/

noncomputable section
open Filter Topology
namespace Langlands.Endoscopy.CoTempered
open Parameter Parameter.LocalKind Langlands.LocalFactor CommonClosure JacquetBlocks JacquetGamma

universe u g r i o w

variable {W : Type w} [DecidableEq W]

namespace MixedGamma

/-- Product of `k` Deligne segments of length `l`, at the `k` Arthur weights
centered at the doubled center `c`. With `l = 1` this is `JacquetGamma.string`. -/
def segments (P : ℤ → ℕ → ℂ → ℂ) (c : ℤ) (k l : ℕ) (s : ℂ) : ℂ :=
  ∏ i ∈ Finset.range k, P (c + 2 * (i : ℤ) + 1 - (k : ℤ)) l s

/-- Multiplicative expansions of the factors in case (c). `P c l` represents the
modified gamma factor of the GL parameter tensored with one Deligne segment of
doubled center `c` and length `l`. The mixed block `A` is on the hatted side, so
`MixedCross.ratio` against the hatted GL block is the inverse of the quotient of
Lemma 7.6.2. -/
structure Expansion (X : StarCaseData.{u,g,r,i,o,w} W) (C : StarChain X.φ₀ X.p₀)
    (D' : StarData.{u,g,r,i,o}) where
  q : ℝ
  hq : 1 < q
  Z : Multiset ℂ
  unitary : ∀ z ∈ Z, ‖z‖ = 1
  inverse : Z.map (·⁻¹) = Z
  trivial : Z.count 1 = if X.block = C.ρ then 1 else 0
  P : ℤ → ℕ → ℂ → ℂ
  common : ℂ → ℂ
  regular : ∀ c l, 0 < l → ∀ᶠ s in 𝓝[≠] (0 : ℂ), P c l s ≠ 0
  segment : ∀ c l, 0 < l → (fun s => string P c l s / P c l s) =ᶠ[𝓝[≠] 0] raw q Z X.D.b c l
  original : num X.D.factors =ᶠ[𝓝[≠] 0] fun s =>
    common s * string P 0 C.d s ^ (C.m - 1) * string P 0 C.t s
  smaller : num D'.factors =ᶠ[𝓝[≠] 0] fun s =>
    common s * string P 0 (C.d - 2) s ^ (C.m - 2) * segments P 0 (C.d - 1) 2 s
  ordinary : den X.D.factors =ᶠ[𝓝[≠] 0] fun s =>
    den D'.factors s * pair P ((C.d : ℤ) - 1) 1 s ^ (C.m - 2) *
      pair P ((C.d : ℤ) - 1 + ((C.t - C.d) / 2 : ℕ)) ((C.t - C.d) / 2 + 1) s
  k : ℕ
  A : ARep nonarchimedean (weilSubgroup X.D.factors.F X.D.factors.E) k
  cross : MixedCross.ratio X.D.factors.lift X.D.factors.ψE X.D.factors.μ A
      (swapRep X.D.factors.gl) =ᶠ[𝓝[≠] 0] fun s =>
    string P 0 (C.d - 2) s * string P 0 C.d s / segments P 0 (C.d - 1) 2 s

end MixedGamma

/-- The scalar comparison of case (c), conditional on the zeta evaluations of §§7.3–7.4:
near zero, the ratio of (⋆) for the original data is the case (a) product times the
ratio for the smaller mixed data times the mixed cross ratio. -/
def MixedGammaStatement : Prop :=
  InitialZetaStatement → RawZetaStatement → JacquetZetaStatement.{w} →
    ∀ {W : Type w} [DecidableEq W] (X : StarCaseData.{u,g,r,i,o,w} W)
      (C : StarChain X.φ₀ X.p₀) (D' : StarData.{u,g,r,i,o}),
    C.CaseC → ∀ H : MixedGamma.Expansion X C D',
      X.D.factors.ratio =ᶠ[𝓝[≠] 0] fun s =>
        jacquetProduct H.q H.Z X.D.b C.d C.t s * D'.factors.ratio s *
          MixedCross.ratio X.D.factors.lift X.D.factors.ψE X.D.factors.μ H.A
            (swapRep X.D.factors.gl) s

end Langlands.Endoscopy.CoTempered
