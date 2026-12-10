import Langlands.Representation.NormalizedIntertwining.SpehBlockSplitFactors
import Langlands.Representation.NormalizedIntertwining.SpehBlockSplitTransport

/-!
# Assembly lemmas for the Speh-block splittings

Transport of pairs of blocks and of pair-factor splittings along equalities of ranks, and
irreducibility of Speh blocks, used to prove `SpehBlockLeftSplitStatement` and
`SpehBlockRightSplitStatement` (MW §I.6.3, printed p. 623).
-/

noncomputable section

namespace Langlands.NormalizedIntertwining

open _root_.CategoryTheory GeneralLinear HarmonicAnalysis Classification Shahidi
  PadicField.TopologicalData

universe uF uV

section PairBlocks

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p}

local notation "T" => F.canonicalTopologicalData

/-- The pair of blocks `(V, W)` on the shape `(m, n)`. -/
abbrev pairBlocks {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (V : letI := F.canonicalTopologicalData.topology
      SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear m F.Carrier))
    (W : letI := F.canonicalTopologicalData.topology
      SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear n F.Carrier)) :
    Blocks.{uF, max uF uV} T (twoBlocks m n hm hn) :=
  Fin.cases (motive := fun i => letI := F.canonicalTopologicalData.topology
      SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear ((twoBlocks m n hm hn).size i) F.Carrier)) V
    (Fin.cases (motive := fun i : Fin 1 => letI := F.canonicalTopologicalData.topology
        SmoothRep.{0, uF, max uF uV} ℂ
          (GeneralLinear ((twoBlocks m n hm hn).size i.succ) F.Carrier)) W finZeroElim)

/-- A pair of blocks is the pair of its two blocks. -/
theorem eq_pairBlocks {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (J : Blocks.{uF, max uF uV} T (twoBlocks m n hm hn)) :
    J = pairBlocks hm hn (J 0) (J 1) := by
  funext i
  fin_cases i <;> rfl

/-- Two-block shapes with equal block sizes are heterogeneously equal. -/
theorem twoBlocks_heq {m n m' n' : ℕ} (hm : 0 < m) (hn : 0 < n) (hm' : 0 < m') (hn' : 0 < n')
    (h₁ : m = m') (h₂ : n = n') : HEq (twoBlocks m n hm hn) (twoBlocks m' n' hm' hn') := by
  subst h₁ h₂
  rfl

/-- Pairs of heterogeneously equal blocks are heterogeneously equal. -/
theorem pairBlocks_heq {m n m' n' : ℕ} (hm : 0 < m) (hn : 0 < n) (hm' : 0 < m') (hn' : 0 < n')
    (h₁ : m = m') (h₂ : n = n')
    {V : letI := F.canonicalTopologicalData.topology
      SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear m F.Carrier)}
    {V' : letI := F.canonicalTopologicalData.topology
      SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear m' F.Carrier)}
    {W : letI := F.canonicalTopologicalData.topology
      SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear n F.Carrier)}
    {W' : letI := F.canonicalTopologicalData.topology
      SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear n' F.Carrier)}
    (hV : HEq V V') (hW : HEq W W') :
    HEq (pairBlocks hm hn V W) (pairBlocks hm' hn' V' W') := by
  subst h₁ h₂
  obtain rfl := eq_of_heq hV
  obtain rfl := eq_of_heq hW
  rfl

/-- Irreducibility and admissibility are unchanged under a heterogeneous equality. -/
theorem isIrreducible_isAdmissible_of_heq {N N' : ℕ} (hN : N = N')
    {V : letI := F.canonicalTopologicalData.topology
      SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear N F.Carrier)}
    {V' : letI := F.canonicalTopologicalData.topology
      SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear N' F.Carrier)}
    (hV : HEq V V')
    (h : letI := F.canonicalTopologicalData.topology
      Representation.IsIrreducible V.representation ∧ V.IsAdmissible) :
    letI := F.canonicalTopologicalData.topology
    Representation.IsIrreducible V'.representation ∧ V'.IsAdmissible := by
  subst hN
  obtain rfl := eq_of_heq hV
  exact h

end PairBlocks

section FactorTransport

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p}
  {ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier}
  {ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ}

/-- `IsPairFactorSplitting` is unchanged under a heterogeneous equality of the first
representation. -/
theorem IsPairFactorSplitting.congr_left {n₀ n₀' t₀ n₁ t₁ n₂ t₂ : ℕ} (hn : n₀ = n₀')
    {A₀ : letI := F.canonicalTopologicalData.topology
      SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear n₀ F.Carrier)}
    {A₀' : letI := F.canonicalTopologicalData.topology
      SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear n₀' F.Carrier)} (hA : HEq A₀ A₀')
    {B₀ : letI := F.canonicalTopologicalData.topology
      SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear t₀ F.Carrier)}
    {A₁ : letI := F.canonicalTopologicalData.topology
      SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear n₁ F.Carrier)}
    {B₁ : letI := F.canonicalTopologicalData.topology
      SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear t₁ F.Carrier)}
    {A₂ : letI := F.canonicalTopologicalData.topology
      SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear n₂ F.Carrier)}
    {B₂ : letI := F.canonicalTopologicalData.topology
      SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear t₂ F.Carrier)} {y₁ y₂ : ℂ}
    (h : IsPairFactorSplitting.{uF, uV} F ψ ν A₀ B₀ A₁ B₁ A₂ B₂ y₁ y₂) :
    IsPairFactorSplitting.{uF, uV} F ψ ν A₀' B₀ A₁ B₁ A₂ B₂ y₁ y₂ := by
  subst hn
  obtain rfl := eq_of_heq hA
  exact h

/-- `IsPairFactorSplitting` is unchanged when the second representation `R^∨` is replaced by
the contragredient of a heterogeneously equal representation. -/
theorem IsPairFactorSplitting.congr_contragredient {n₀ t₀ t₀' n₁ t₁ n₂ t₂ : ℕ}
    (ht : t₀ = t₀')
    {A₀ : letI := F.canonicalTopologicalData.topology
      SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear n₀ F.Carrier)}
    {R : letI := F.canonicalTopologicalData.topology
      SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear t₀ F.Carrier)}
    {R' : letI := F.canonicalTopologicalData.topology
      SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear t₀' F.Carrier)} (hR : HEq R R')
    {A₁ : letI := F.canonicalTopologicalData.topology
      SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear n₁ F.Carrier)}
    {B₁ : letI := F.canonicalTopologicalData.topology
      SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear t₁ F.Carrier)}
    {A₂ : letI := F.canonicalTopologicalData.topology
      SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear n₂ F.Carrier)}
    {B₂ : letI := F.canonicalTopologicalData.topology
      SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear t₂ F.Carrier)} {y₁ y₂ : ℂ}
    (h : IsPairFactorSplitting.{uF, uV} F ψ ν A₀
      (letI := F.canonicalTopologicalData.topology
       letI := F.canonicalTopologicalData.generalLinearTopologicalGroup t₀
       R.contragredient) A₁ B₁ A₂ B₂ y₁ y₂) :
    IsPairFactorSplitting.{uF, uV} F ψ ν A₀
      (letI := F.canonicalTopologicalData.topology
       letI := F.canonicalTopologicalData.generalLinearTopologicalGroup t₀'
       R'.contragredient) A₁ B₁ A₂ B₂ y₁ y₂ := by
  subst ht
  obtain rfl := eq_of_heq hR
  exact h

end FactorTransport

section SpehIrreducible

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p}

/-- A Speh block is irreducible and admissible. -/
theorem isIrreducible_isAdmissible_of_isSpehBlock
    (ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier)
    (ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ)
    {n : ℕ} (hn : 0 < n)
    {δ : letI := F.canonicalTopologicalData.topology
      SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear n F.Carrier)}
    (hδ : letI := F.canonicalTopologicalData.topology
      Representation.IsIrreducible δ.representation ∧ IsUnitarizable δ.representation ∧
        F.canonicalTopologicalData.IsSquareIntegrable δ.representation)
    {k : ℕ}
    {V : letI := F.canonicalTopologicalData.topology
      SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear ((k + 1) * n) F.Carrier)}
    (hV : IsSpehBlock F ψ ν hn δ k V) :
    letI := F.canonicalTopologicalData.topology
    Representation.IsIrreducible V.representation ∧ V.IsAdmissible := by
  let := F.canonicalTopologicalData.topology
  have hirr : Representation.IsIrreducible V.representation :=
    (isSpeh_of_isSpehBlock ψ ν hn hδ hV).2.1.1
  exact ⟨hirr,
    (CuspidalSupport.cuspidalEmbedding F F.canonicalTopologicalData ((k + 1) * n) V hirr).1⟩

end SpehIrreducible

end Langlands.NormalizedIntertwining
