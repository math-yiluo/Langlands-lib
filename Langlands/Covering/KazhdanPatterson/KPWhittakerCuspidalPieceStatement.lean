import Langlands.Covering.KazhdanPatterson.GenuinePrincipalSeries
import Langlands.Group.GL.Mirabolic
import Langlands.Group.GL.TwoBlockShape

/-! # The cuspidal bottom piece of a generic genuine representation on the mirabolic cover

Kazhdan and Patterson (Metaplectic forms, §II.2, p. 123) work with an `n`-fold cover `G̃` of
`GL_d(F)` over a nonarchimedean local field `F`; their matrix size is called `r` (§0.2, p. 49), and
`d = r + 1` here. They restrict a genuine representation `V₀` to the preimage `P̃` of the
mirabolic subgroup `P` (last row `(0, …, 0, 1)`) and, as in Bernstein–Zelevinsky (Induced
representations I, 3.5), assert a filtration `V₀ ⊃ V₁ ⊃ … ⊃ V_{d-1} ⊃ 0` of `V₀` by
`P̃`-submodules. The source writes the filtration over `P̃ ×_{μ_n(F)} Z̃⁰`; that notation is
theirs, and it is not read here as a product of commuting actions, since by their
Proposition 0.1.1 (p. 42) the lifts of scalar matrices need not commute with `P̃`. In the source's
notation the last piece is `V_{d-1} = ind_{N*₊ × μ_n(F)}^{P̃}(e × ε) ⊗_{ℂ[μ_n(F)]} r(V₀)`: as a
`P̃`-module it is the compact induction to `P̃` of the character `e × ε` of the split upper
unipotent group `N*₊` times the coefficient group (`e` nondegenerate on `N*₊`, `ε` the
coefficient character on `μ_n(F)`), with multiplicity space the twisted coinvariants `r(V₀)`, the
quotient of `V₀` by the span of the vectors `π₀(n) v − e(n) v`, `n ∈ N*₊`. The space `r(V₀)` is
nonzero when `V₀` has a nonzero Whittaker functional. This last piece is cuspidal: its
coinvariants along every lifted unipotent radical `≠ 1` contained in `P` vanish.

`KPWhittakerCuspidalPieceStatement` records the consequence used in the proof of their
Theorem II.2.5: a genuine smooth representation with a nonzero Whittaker functional has a nonzero
`P̃`-stable subspace whose coinvariants along the lifted radicals of the block shapes
`(m, r + 1 - m)`, `0 < m < r + 1`, vanish.
-/

noncomputable section

namespace Langlands.KazhdanPatterson

open NormalizedTwoCocycle.Extension (projection)
open HarmonicAnalysis (UnitaryAdditiveCharacter)

attribute [local instance] trivialCoefficientAction

universe u

section Local

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {r n : ℕ} (σ : CentralTwoCocycle (GeneralLinear (r + 1) F) (rootsOfUnity n F))
  (D : LocalSplitData (projection σ)) (hn : (n : F) ≠ 0)

/-- The preimage in the cover of the mirabolic subgroup: the matrices with last row
`(0, …, 0, 1)`. -/
def kpMirabolicPreimage : Subgroup σ.Extension :=
  (GeneralLinear.mirabolic r F).comap (projection σ)

/-- The lifted unipotent radical of the standard parabolic of block shape `(m, r + 1 - m)`. -/
def kpTwoBlockRadical (m : ℕ) (hm : 0 < m) (hmr : m < r + 1) : Subgroup σ.Extension :=
  @ClosedSemidirect.Triple.U σ.Extension _ D.topology
    (kpParabolicTriple σ D hn (ProductLeviChamber.twoBlock (r + 1) m hm hmr))

/-- A representation `ρ` of the cover has a cuspidal piece on the mirabolic cover: a nonzero
subspace `W`, stable under the preimage of the mirabolic subgroup, that is spanned by the vectors
`ρ u w - w` with `w ∈ W` and `u` in the lifted radical of shape `(m, r + 1 - m)`, for every
`0 < m < r + 1`; that is, the coinvariants of `W` along each of these radicals vanish. -/
def KPWhittakerCuspidalPiece {V : Type*} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ σ.Extension V) : Prop :=
  ∃ W : Submodule ℂ V, W ≠ ⊥ ∧
    (∀ x ∈ kpMirabolicPreimage σ, ∀ w ∈ W, ρ x w ∈ W) ∧
    ∀ (m : ℕ) (hm : 0 < m) (hmr : m < r + 1),
      W ≤ Submodule.span ℂ
        {v | ∃ x ∈ kpTwoBlockRadical σ D hn m hm hmr, ∃ w ∈ W, v = ρ x w - w}

end Local

/-- Kazhdan–Patterson, §II.2, p. 123 (the analogue of Bernstein–Zelevinsky 3.5 for covers): over
a nonarchimedean local field `F` with `n ≠ 0` in `F`, every genuine smooth representation of a
cover of `GL_{r+1}(F)` by the `n`-th roots of unity with a nonzero Whittaker functional for a
nontrivial character `ψ` has a nonzero subspace, stable under the preimage of the mirabolic
subgroup, whose coinvariants along the lifted radicals of the block shapes `(m, r + 1 - m)`,
`0 < m < r + 1`, vanish. -/
def KPWhittakerCuspidalPieceStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (r n : ℕ) (σ : CentralTwoCocycle (GeneralLinear (r + 1) F) (rootsOfUnity n F))
    (D : LocalSplitData (projection σ)) (hn : (n : F) ≠ 0)
    (ε : FaithfulCoefficientCharacter (rootsOfUnity n F)) (ψ : UnitaryAdditiveCharacter F),
    letI := D.topology
    ∀ ρ : KPGenuineSmoothRep.{u, u} σ D.topology ε,
    kpWhittakerFunctionals σ D hn ψ ρ.obj.representation ≠ ⊥ →
      KPWhittakerCuspidalPiece σ D hn ρ.obj.representation

end Langlands.KazhdanPatterson
