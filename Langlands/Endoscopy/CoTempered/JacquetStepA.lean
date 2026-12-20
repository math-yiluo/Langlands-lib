import Langlands.Endoscopy.CoTempered.JacquetAscent
import Langlands.Endoscopy.CoTempered.JacquetZeta
import Langlands.Endoscopy.CoTempered.RawZeta
import Langlands.Endoscopy.CoTempered.StarCases

/-! # The induction step of AGIKMS §7.4 at a pair of marked summands -/

noncomputable section
open Filter Topology
namespace Langlands.Endoscopy.CoTempered
open Parameter JacquetBlocks

universe u g r i o w v j
variable {W : Type w} [DecidableEq W]

namespace JacquetGamma

/-- Product of singles with doubled center `c` and length `l`. `P c l` represents
one Deligne segment with these data, already tensored with the GL parameter. -/
def string (P : ℤ → ℕ → ℂ → ℂ) (c : ℤ) (l : ℕ) (s : ℂ) : ℂ :=
  ∏ i ∈ Finset.range l, P (c + 2 * (i : ℤ) + 1 - (l : ℤ)) 1 s

/-- Two Deligne segments, with opposite centers. -/
def pair (P : ℤ → ℕ → ℂ → ℂ) (c : ℤ) (l : ℕ) (s : ℂ) : ℂ := P c l s * P (-c) l s

/-- Contribution of a string divided by one Deligne segment, before reflection
of the GL weights. -/
def raw (q : ℝ) (Z : Multiset ℂ) (n : ℕ) (c : ℤ) (l : ℕ) (s : ℂ) : ℂ :=
  ∏ i ∈ Finset.range n, (Z.map fun z =>
    rawZetaTerm q z (2 * (i : ℤ) + 1 - (n : ℤ) + c) l s).prod

/-- Modified gamma factor in the numerator of (⋆). -/
def num (A : StarFactors.{u}) (s : ℂ) : ℂ :=
  normalizedGamma.{u,u} A.F A.E A.numerator A.ψE A.μ s

/-- Modified gamma factor in the denominator of (⋆). -/
def den (A : StarFactors.{u}) (s : ℂ) : ℂ :=
  normalizedGamma.{u,u} A.F A.E A.denominator A.ψE A.μ s

/-- Separate multiplicative expansions for the two Arthur parameters and the
change in the ordinary parameter. The segment evaluation is a separate input. -/
structure Expansion (X Y : StarCaseData.{u,g,r,i,o,w} W) (C : StarChain X.φ₀ X.p₀) where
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
  smaller : num Y.D.factors =ᶠ[𝓝[≠] 0] fun s => common s * string P 0 (C.d - 2) s ^ C.m
  ordinary : den X.D.factors =ᶠ[𝓝[≠] 0] fun s =>
    den Y.D.factors s * pair P ((C.d : ℤ) - 1) 1 s ^ (C.m - 1) *
      pair P ((C.d : ℤ) - 1 + ((C.t - C.d) / 2 : ℕ)) ((C.t - C.d) / 2 + 1) s

end JacquetGamma

/-- A same-type realization of the marked generator and the inducing and ambient
packet labels in the notation of Lemma 7.1.3. -/
structure JacquetMark (S : DerivativeSystem.{w,v} W) (X : StarCaseData.{u,g,r,i,o,w} W)
    (σ : S.Rep) where
  T : Setting.{w,v,j} S
  inputs : T.Inputs
  summand : T.Summand
  hnt : T.IsHNT summand
  atBase : T.σ₀ = σ
  blocks : T.φ₀ = X.φ₀
  label : T.b = X.block
  length : T.n = X.D.b
  marked : X.D.ambientValue = T.p summand T.b T.n

/-- Inputs at two marked summands for the first Jacquet step. The identities for
successful derivatives identify the chosen smaller labels. Nonvanishing, the block
change, the character transport, and the scalar comparison are conclusions. -/
structure JacquetDataA (X Y : StarCaseData.{u,g,r,i,o,w} W) (C : StarChain X.φ₀ X.p₀) where
  dim : Y.dim = X.dim
  pos : 0 < X.dim C.ρ
  lengths : ∀ x ∈ X.φ₀, 0 < x.2
  label : Y.block = X.block
  length : Y.D.b = X.D.b
  parity : ∀ e, (C.ρ,e) ∈ X.φ₀ → e % 2 = C.d % 2
  residual : Y.D.residual = X.D.residual
  generator : HEq Y.D.eτ X.D.eτ
  S : DerivativeSystem.{w,v} W
  criterion : S.Criterion
  σ : S.Rep
  σ' : S.Rep
  param : S.param σ = X.φ₀
  param' : S.param σ' = Y.φ₀
  values : ∀ c e, (c,e) ∈ X.φ₀ → X.p₀ c e = S.cotValue σ c e
  values' : ∀ c e, (c,e) ∈ Y.φ₀ → Y.p₀ c e = S.cotValue σ' c e
  identifies : ∀ τ, S.ascend C.ρ C.d σ ((C.t-C.d)/2) = some τ → τ = σ'
  marks : (X.D.su = none ∧ Y.D.su = none ∧
      (X.block = C.ρ → X.D.b % 2 ≠ C.d % 2)) ∨
    ∃ (A : JacquetMark.{u,g,r,i,o,w,v,j} S X σ) (B : JacquetMark.{u,g,r,i,o,w,v,j} S Y σ'),
      (¬Even X.D.b → (∀ e, (X.block,e) ∉ X.φ₀) →
        ∀ τ, S.ascend C.ρ C.d (A.T.dual A.summand) ((C.t-C.d)/2) = some τ →
          τ = B.T.dual B.summand)
  factors : JacquetGamma.Expansion X Y C

/-- The conditional scalar induction of §7.4. The smaller dimension is proved
before any use of the scalar equation on the smaller data. -/
def JacquetStepAStatement : Prop :=
  JacquetAscentStatement.{w,v} → InitialZetaStatement → RawZetaStatement →
    JacquetZetaStatement.{w} →
    ∀ {W : Type w} [DecidableEq W] (X Y : StarCaseData.{u,g,r,i,o,w} W) (C : StarChain X.φ₀ X.p₀),
    C.CaseA → ∀ H : JacquetDataA.{u,g,r,i,o,w,v,j} X Y C,
      H.S.ascend C.ρ C.d H.σ ((C.t-C.d)/2) = some H.σ' ∧
      Y.φ₀ = residualA X.φ₀ C.ρ C.d C.t C.m ∧
      (∀ c e, (c,e) ∈ Y.φ₀ → Y.p₀ c e = shifted X.p₀ C.ρ C.d C.t c e) ∧
      Y.D.factors.n < X.D.factors.n ∧
      X.D.ambientValue = jacquetSign X.block C.ρ X.D.b C.d C.t * Y.D.ambientValue ∧
      X.D.factors.ratio =ᶠ[𝓝[≠] 0] (fun s =>
        jacquetProduct H.factors.q H.factors.Z X.D.b C.d C.t s * Y.D.factors.ratio s) ∧
      (Y.D.Equation → X.D.Equation)

end Langlands.Endoscopy.CoTempered
