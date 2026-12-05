import Langlands.Representation.NormalizedIntertwining.Normalized
import Langlands.Representation.Classification.LanglandsData
import Langlands.Representation.CuspidalSupport.MinimalJacquetProof

/-!
# Holomorphy of normalized intertwining operators through a refinement of the blocks

Mœglin–Waldspurger (1989), proof of Proposition I.10, p. 639 ("un argument facile"): if every
block `π_i` is an irreducible product `ν^(v_{i,1}) ρ_{i,1} × ⋯ × ν^(v_{i,r_i}) ρ_{i,r_i}`, the
normalized operators of `π` at `s` are holomorphic and nonzero as soon as those of the refined
blocks `ρ_{i,k}` are at the parameter `s_i + v_{i,k}`. See the paired Markdown.
-/

noncomputable section

namespace Langlands.NormalizedIntertwining

open CategoryTheory GeneralLinear HarmonicAnalysis

universe uF uV

/-- Refinement of the blocks. Let every block `π_i` be irreducible, admissible and isomorphic
to `ν^(v_{i,1}) ρ_{i,1} × ⋯ × ν^(v_{i,r_i}) ρ_{i,r_i}` with irreducible admissible `ρ_{i,k}`
(`Classification.twistedProductInduced`). Let `ρ'` be the flattened blocks
`ρ_{1,1}, …, ρ_{1,r_1}, …, ρ_{m,r_m}` and `s'` the parameter `s_i + v_{i,k}` at the block
`ρ_{i,k}`. If `N(σ', ρ', ·)` is holomorphic at `s'` with nonzero value for every `σ'`, then
`N(σ, π, ·)` is holomorphic at `s` with nonzero value for every `σ`. -/
def RefinementHolomorphyStatement : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (F : PadicField.{uF} p)
    (ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier)
    (ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ)
    (N : ℕ) (B : BlockShape N) (π : Blocks.{uF, max uF uV} F.canonicalTopologicalData B),
    (∀ i, letI := F.canonicalTopologicalData.topology
      Representation.IsIrreducible (π i).representation ∧ (π i).IsAdmissible) →
    ∀ (S : ∀ i, BlockShape (B.size i))
      (ρ : letI := F.canonicalTopologicalData.topology
        ∀ i k, SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear ((S i).size k) F.Carrier))
      (v : ∀ i, Fin (S i).length → ℝ),
    (∀ i k, letI := F.canonicalTopologicalData.topology
      Representation.IsIrreducible (ρ i k).representation ∧ (ρ i k).IsAdmissible) →
    (∀ i, Nonempty (π i ≅ F.canonicalTopologicalData.twistedProductInduced (S i) (ρ i) (v i))) →
    ∀ s : Fin B.length → ℂ,
    let e := B.flattenBlockEquiv S
    let ρ' : Blocks.{uF, max uF uV} F.canonicalTopologicalData (B.flatten S) :=
      fun k => ρ (e.symm k).1 (e.symm k).2
    let s' : Fin (B.flatten S).length → ℂ :=
      fun k => s (e.symm k).1 + ((v (e.symm k).1 (e.symm k).2 : ℝ) : ℂ)
    (∀ σ' : Equiv.Perm (Fin (B.flatten S).length),
      IsNormalizedHolomorphicAt F ψ ν σ' ρ' s' ∧
        ∀ A, IsNormalizedValue F ψ ν σ' ρ' s' A → A ≠ 0) →
    ∀ σ : Equiv.Perm (Fin B.length),
      IsNormalizedHolomorphicAt F ψ ν σ π s ∧
        ∀ A, IsNormalizedValue F ψ ν σ π s A → A ≠ 0

end Langlands.NormalizedIntertwining
