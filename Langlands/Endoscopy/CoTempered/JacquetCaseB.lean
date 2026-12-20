import Langlands.Endoscopy.CoTempered.StarCases
import Langlands.Endoscopy.CoTempered.JacquetTransport
import Langlands.Endoscopy.Parameter.BlockSum
import Langlands.Endoscopy.Parameter.SumGamma

/-! # The inductive case (b) of AGIKMS §7.5

The larger datum `X` and the smaller datum `Y` share the field, the GL block `ψ_GL`,
the additive character and the measure. In case (b) of Lemma 7.2.3, with
`m = m_{φ₀}(ρ₁ ⊠ S_d)` odd and greater than one, `m - 1` copies of `ρ₁ ⊠ S_d` are lowered
to length `d - 2` and one copy stays. -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Packet Parameter Parameter.LocalKind Langlands.Endoscopy.Classification
open Langlands.LocalFactor CommonClosure NonabelianSystem.DeligneHenniart

universe u g r i o w v s

variable {W : Type w} [DecidableEq W]

/-- The data of Lemma 7.1.3 on both sides, used when `φ_GL = ρ_GL ⊠ S_{2α+1}` has the
type of `φ₀`. `TX` and `TY` describe the highly non-tempered summands `π ⊂ I_P(π_GL ⊠ π₀)`
and `π' ⊂ I_{P'}(π_GL ⊠ π₀')` through their Aubert duals. -/
structure JacquetSignB (S : DerivativeSystem.{w,v} W) (prev : W → ℕ → S.Rep → Option S.Rep)
    (X Y : StarCaseData.{u,g,r,i,o} W) (C : StarChain X.φ₀ X.p₀) where
  TX : Setting.{w,v,s} S
  TY : Setting.{w,v,s} S
  inputsX : TX.Inputs
  inputsY : TY.Inputs
  φ₀X : TX.φ₀ = X.φ₀
  φ₀Y : TY.φ₀ = Y.φ₀
  p₀X : TX.p₀ = X.p₀
  p₀Y : TY.p₀ = Y.p₀
  bX : TX.b = X.block
  bY : TY.b = X.block
  nX : TX.n = X.D.b
  nY : TY.n = X.D.b
  πX : TX.Summand
  πY : TY.Summand
  hntX : TX.IsHNT πX
  hntY : TY.IsHNT πY
  /-- `⟨s_u, π⟩_ψ` is the ambient component value of `X`. -/
  valueX : X.D.ambientValue = TX.p πX TX.b TX.n
  /-- `⟨s_u, π'⟩_{ψ'}` is the ambient component value of `Y`. -/
  valueY : Y.D.ambientValue = TY.p πY TY.b TY.n
  /-- When `2α + 1` is odd and `ρ_GL` does not occur in `φ₀`, the embedding
  `π ↪ (ρ₁|·|^{-x})^{m-1} ⋊ π'`, read on Aubert duals by Lemma C.2.3. -/
  ambient : ¬Even X.D.b → (∀ e, (X.block, e) ∉ X.φ₀) →
    prev C.ρ C.d (TX.dual πX) = some (TY.dual πY)

/-- The explicit inputs of AGIKMS §7.5 relating the larger datum `X` to the smaller
datum `Y`, for the chain `C` of Lemma 7.2.3. -/
structure JacquetDataB (X Y : StarCaseData.{u,g,r,i,o} W) (C : StarChain X.φ₀ X.p₀) where
  /-- The dimension of `ψ₀'`. -/
  n' : ℕ
  /-- `ψ₀' = φ̂₀'`. -/
  ψ₀' : ARep nonarchimedean (weilSubgroup X.D.factors.F X.D.factors.E) n'
  /-- The L-parameter of `π₀'`. -/
  φπ₀' : LRep nonarchimedean (weilSubgroup X.D.factors.F X.D.factors.E) n'
  /-- Only `ψ₀` and `φ_{π₀}` change. -/
  factors : Y.D.factors = { X.D.factors with n := n', ψ₀ := ψ₀', φπ₀ := φπ₀' }
  dim_eq : Y.dim = X.dim
  dim_pos : 0 < X.dim C.ρ
  block : Y.block = X.block
  kK : ℕ
  kP : ℕ
  kM : ℕ
  kQ : ℕ
  /-- The common part of `φ_{ψ₀}` and `φ_{ψ₀'}`. -/
  K : LRep nonarchimedean (weilSubgroup X.D.factors.F X.D.factors.E) kK
  /-- `φ` of `(ρ₁ ⊠ S₁ ⊠ S_{2x+1})^{⊕ m-1}`. -/
  Pup : LRep nonarchimedean (weilSubgroup X.D.factors.F X.D.factors.E) kP
  /-- `φ` of `(ρ₁ ⊠ S₁ ⊠ S_{2x-1})^{⊕ m-1}`. -/
  Plow : LRep nonarchimedean (weilSubgroup X.D.factors.F X.D.factors.E) kM
  /-- `(ρ₁(|·|^x ⊕ |·|^{-x}) ⊠ S₁)^{⊕ m-1}`. -/
  Q : LRep nonarchimedean (weilSubgroup X.D.factors.F X.D.factors.E) kQ
  split : IsBlockSum (associatedArtinRep X.D.factors.ψ₀) K Pup
  split' : IsBlockSum (associatedArtinRep ψ₀') K Plow
  /-- `S_{2x+1}|_{diag} = |·|^x ⊕ S_{2x-1}|_{diag} ⊕ |·|^{-x}`. -/
  splitP : IsBlockSum Pup Plow Q
  /-- Corollary C.5.2: `φ_{π₀} = φ_{π₀'} ⊕ (ρ₁(|·|^x ⊕ |·|^{-x}) ⊠ S₁)^{⊕ m-1}`. -/
  splitL : IsBlockSum X.D.factors.φπ₀ φπ₀' Q
  /-- Tempered duals with Theorem C.4.3. -/
  S : DerivativeSystem.{w,v} W
  criterion : S.Criterion
  /-- The derivative `D^{(m-1)}_{ρ|·|^x}`. -/
  prev : W → ℕ → S.Rep → Option S.Rep
  /-- Theorem C.4.4 (1). -/
  oddRule : S.OddRule prev
  /-- `π̂₀`. -/
  σ₀ : S.Rep
  /-- `π̂₀'`. -/
  σ₀' : S.Rep
  param₀ : S.param σ₀ = X.φ₀
  param₀' : S.param σ₀' = Y.φ₀
  /-- Lemma 7.1.2 for `ψ₀`. -/
  pairing₀ : ∀ c e, (c, e) ∈ X.φ₀ → X.p₀ c e = S.cotValue σ₀ c e
  /-- Lemma 7.1.2 for `ψ₀'`. -/
  pairing₀' : ∀ c e, (c, e) ∈ Y.φ₀ → Y.p₀ c e = S.cotValue σ₀' c e
  /-- `π₀ ↪ (ρ₁|·|^{-x})^{m-1} ⋊ π₀'`, read on Aubert duals by Lemma C.2.3. -/
  residual : prev C.ρ C.d σ₀ = some σ₀'
  /-- `s_u` is trivial for `X` exactly when it is for `Y`. -/
  type : X.D.su = none ↔ Y.D.su = none
  sign : X.D.su ≠ none → JacquetSignB.{u,g,r,i,o,w,v,s} S prev X Y C
  /-- `π` and `π'` have the same tempered part `τ` of their Langlands data. -/
  residualValue : Y.D.residualValue = X.D.residualValue

/-- AGIKMS §7.5, conditional on multiplicativity of normalized gamma factors on
block-diagonal sums (`Parameter.SumGammaStatement`): in case
(b) of Lemma 7.2.3 the smaller datum has strictly smaller `dim ψ₀`, and (⋆) for it
implies (⋆) for the larger datum. -/
def JacquetCaseBStatement : Prop :=
  SumGammaStatement.{u,u} →
    ∀ {W : Type w} [DecidableEq W] (X Y : StarCaseData.{u,g,r,i,o} W)
      (C : StarChain X.φ₀ X.p₀), C.CaseB → JacquetDataB.{u,g,r,i,o,w,v,s} X Y C →
        Y.D.factors.n < X.D.factors.n ∧ (Y.D.Equation → X.D.Equation)

end Langlands.Endoscopy.CoTempered
