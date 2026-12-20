import Langlands.Endoscopy.CoTempered.JacquetCaseB
import Langlands.Endoscopy.CoTempered.JacquetOddRule
import Langlands.Endoscopy.CoTempered.StarRealization

/-! # Case (b) of AGIKMS §7.5 over one Jacquet spectrum

The derivative system of `JacquetDataB` is taken to be that of a Jacquet spectrum `Z`
containing the Aubert duals of both inducing representations. Theorem C.4.3 and
Theorem C.4.4 (1) for `Z` then reduce to realized derivatives of `Z`, the pairings of
Lemma 7.1.2 are recorded in the form `correction · gen`, and the positivity of `dim ρ₁`
comes from the packet realization of the larger datum. -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Packet Parameter Parameter.LocalKind Langlands.Endoscopy.Classification
open Langlands.LocalFactor CommonClosure NonabelianSystem.DeligneHenniart

universe u g r i o w v a s ti tj tk pt pv pk

variable {W : Type w} [DecidableEq W]

/-- The inputs of AGIKMS §7.5 relating the larger datum `X` to the smaller datum `Y`
for the chain `C`, with the Aubert duals `π̂₀`, `π̂₀'` labels of one Jacquet spectrum `Z`. -/
structure JacquetSpectrumB (Z : JacquetSpectrum.{w,v,a} W) (X Y : StarCaseData.{u,g,r,i,o} W)
    (C : StarChain X.φ₀ X.p₀) where
  /-- The dimension of `ψ₀'`. -/
  n' : ℕ
  /-- `ψ₀' = φ̂₀'`. -/
  ψ₀' : ARep nonarchimedean (weilSubgroup X.D.factors.F X.D.factors.E) n'
  /-- The L-parameter of `π₀'`. -/
  φπ₀' : LRep nonarchimedean (weilSubgroup X.D.factors.F X.D.factors.E) n'
  /-- Only `ψ₀` and `φ_{π₀}` change. -/
  factors : Y.D.factors = { X.D.factors with n := n', ψ₀ := ψ₀', φπ₀ := φπ₀' }
  dim_eq : Y.dim = X.dim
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
  /-- `π̂₀`. -/
  σ₀ : Z.Rep
  /-- `π̂₀'`. -/
  σ₀' : Z.Rep
  param₀ : Z.param σ₀ = X.φ₀
  param₀' : Z.param σ₀' = Y.φ₀
  /-- Lemma 7.1.2 for `ψ₀`. -/
  value₀ : ∀ c e, (c, e) ∈ X.φ₀ → X.p₀ c e = correction X.φ₀ c e * Z.gen σ₀ c e
  /-- Lemma 7.1.2 for `ψ₀'`. -/
  value₀' : ∀ c e, (c, e) ∈ Y.φ₀ → Y.p₀ c e = correction Y.φ₀ c e * Z.gen σ₀' c e
  /-- `π₀ ↪ (ρ₁|·|^{-x})^{m-1} ⋊ π₀'`, read on Aubert duals by Lemma C.2.3. -/
  residual : Z.prev C.ρ C.d σ₀ = some σ₀'
  /-- `s_u` is trivial for `X` exactly when it is for `Y`. -/
  type : X.D.su = none ↔ Y.D.su = none
  sign : X.D.su ≠ none → JacquetSignB.{u,g,r,i,o,w,v,s} Z.system Z.prev X Y C
  /-- `π` and `π'` have the same tempered part `τ` of their Langlands data. -/
  residualValue : Y.D.residualValue = X.D.residualValue

namespace JacquetSpectrumB
variable {Z : JacquetSpectrum.{w,v,a} W} {X Y : StarCaseData.{u,g,r,i,o} W}
  {C : StarChain X.φ₀ X.p₀}

/-- The explicit inputs `JacquetDataB` with the derivative system of `Z`: Theorem C.4.3
from `JacquetCriterionStatement`, Theorem C.4.4 (1) from `JacquetOddRuleStatement`, and
`0 < dim ρ₁` from a packet realization `R` of `X`. -/
def toData (A : JacquetSpectrumB.{u,g,r,i,o,w,v,a,s} Z X Y C)
    {V : Type pt} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{pt,pv,pk,i,g,r,o} K} {x : Key K} {p : B.Presentation x}
    {T : StarKeyData X.D B p} (R : StarCaseRealization X T)
    (hcrit : JacquetCriterionStatement.{w,v,a,ti,tj,tk})
    (hodd : JacquetOddRuleStatement.{w,v,a,ti,tj,tk})
    (hsq : ∀ σ c e, e < 2 → (c,e) ∈ Z.param σ → Z.gen σ c e ^ 2 = 1)
    (htop : ∀ σ ρ d, 2 ≤ d → (ρ,d) ∈ Z.param σ → Nonempty (Z.Top.{w,v,a,ti,tj,tk} σ ρ d))
    (hprev : ∀ σ ρ d, 2 ≤ d → Odd ((Z.param σ).count (ρ,d)) →
      Z.power ρ d σ ((Z.param σ).count (ρ,d)) = 0 → Nonempty (Z.OddPrevious σ ρ d)) :
    JacquetDataB.{u,g,r,i,o,w,v,s} X Y C where
  n' := A.n'
  ψ₀' := A.ψ₀'
  φπ₀' := A.φπ₀'
  factors := A.factors
  dim_eq := A.dim_eq
  dim_pos := R.dim_pos (C.mem C.d le_rfl C.dt rfl)
  block := A.block
  kK := A.kK
  kP := A.kP
  kM := A.kM
  kQ := A.kQ
  K := A.K
  Pup := A.Pup
  Plow := A.Plow
  Q := A.Q
  split := A.split
  split' := A.split'
  splitP := A.splitP
  splitL := A.splitL
  S := Z.system
  criterion := hcrit Z hsq htop
  prev := Z.prev
  oddRule := hodd Z htop hprev
  σ₀ := A.σ₀
  σ₀' := A.σ₀'
  param₀ := A.param₀
  param₀' := A.param₀'
  pairing₀ c e h := by
    rw [A.value₀ c e h]
    show _ = correction (Z.param A.σ₀) c e * Z.gen A.σ₀ c e
    rw [A.param₀]
  pairing₀' c e h := by
    rw [A.value₀' c e h]
    show _ = correction (Z.param A.σ₀') c e * Z.gen A.σ₀' c e
    rw [A.param₀']
  residual := A.residual
  type := A.type
  sign := A.sign
  residualValue := A.residualValue

end JacquetSpectrumB

end Langlands.Endoscopy.CoTempered
