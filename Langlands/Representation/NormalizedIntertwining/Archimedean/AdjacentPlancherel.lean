import Langlands.Group.GL.InversionRoots
import Langlands.Representation.NormalizedIntertwining.Archimedean.NormalizingFactor

/-!
# The opposite Plancherel scalar for an adjacent transposition

For irreducible admissible blocks `π` of `GL_N(F)`, `F = ℝ` or `ℂ`, and an adjacent
transposition `r = (k k')` of the blocks, the composite of the unnormalized intertwining
integral `M(r, π, s)` with the opposite integral `M(r, rπ, rs)` is the Harish-Chandra
Plancherel scalar. With the self-dual measure of the standard character `ψ_1`, this scalar
is the quotient of the two opposite Rankin–Selberg `L` factors of the Langlands parameters
by their shifts by one, times the action of the product of the two signed Weyl lifts
(Arthur 1989, §§2–3; Shahidi 1985, §3). See the paired Markdown.
-/

namespace Langlands.NormalizedIntertwining.Archimedean

open GeneralLinear

noncomputable section

variable {F : Type} [RCLike F] {N : ℕ} {B : BlockShape N}

variable [MeasurableSpace F] (S : ParameterSystem F)

/-- `L(c + z, xs × ys^∨)⁻¹ · L(c - z, ys × xs^∨)⁻¹`, the product of the reciprocal pair
`L` factors at the two opposite spectral arguments `c + z` and `c - z`. -/
def oppositeLProduct (xs ys : List S.Param) (c z : ℂ) : ℂ :=
  (S.pairL xs (ys.map S.dual)).denominator (c + z) *
    (S.pairL ys (xs.map S.dual)).denominator (c - z)

/-- The product `w̃(r, rB) · w̃(r, B)` of the signed Weyl lifts of the adjacent
transposition `r = (k k')` of the blocks of `B` and of the same transposition for the
permuted shape. -/
def adjacentWeylSquare (k k' : Fin B.length) : GeneralLinear N F :=
  weylRepresentative F (permutedShape B (simpleReflection k k')) (simpleReflection k k') *
    weylRepresentative F B (simpleReflection k k')

/-- The opposite Plancherel identity for the blocks `π`, the adjacent transposition
`r = (k k')`, the additive character `ψ_a` and a coordinate scale `scale`. For every
Langlands parameter `ds` of `π`, every presentation `P` of `M(r, π, s)` and `Q` of
`M(r, rπ, rs)` given by the convergent integrals for the self-dual measure of `ψ_a`, every
`s` at which `P` and `Q ∘ r` are regular, every `K`-finite `f ∈ I(π, s)` and every `g`,
with `z = s_k - s_k'`,
`L(z)⁻¹ L(-z)⁻¹ · (Q(rs) P(s) f)(g) = L(1 + z)⁻¹ L(1 - z)⁻¹ · (scale²)^(n_k n_k') · f(w̃² g)`,
where `L(c ± z)` are the opposite pair factors of `oppositeLProduct` for `ds k` and `ds k'`,
`n_k`, `n_k'` are the block sizes and `w̃²` is `adjacentWeylSquare k k'`. -/
def AdjacentPlancherelLocal (a : Fˣ) (scale : NNReal) (π : Blocks F B) (k k' : Fin B.length) :
    Prop :=
  let r := simpleReflection k k'
  ∀ ds, IsBlockParameters S π ds →
  ∀ (P : MeromorphicFamily π (permutedBlocks r π) id (permutedParameter r))
    (Q : MeromorphicFamily (permutedBlocks r π)
      (permutedBlocks (B := permutedShape B r) r (permutedBlocks r π)) id
      (permutedParameter (B := permutedShape B r) r)),
    IsUnnormalizedPresentation (S.selfDualMeasure a) r π P →
    IsUnnormalizedPresentation (S.selfDualMeasure a) (B := permutedShape B r) r
      (permutedBlocks r π) Q →
    ∀ s, P.IsRegularAt s → Q.IsRegularAt (permutedParameter r s) →
      ∀ (f : inducedKFinite π s) (g : GeneralLinear N F),
        let z := s k - s k'
        oppositeLProduct S (ds k) (ds k') 0 z *
            ((Q.value (permutedParameter r s)).1 ((P.value s).1 f)).1 g =
          (oppositeLProduct S (ds k) (ds k') 1 z *
            ((scale : ℂ) ^ 2) ^ (B.size k * B.size k')) *
              f.1 (adjacentWeylSquare (F := F) k k' * g)

/-- The opposite Plancherel identity at `ψ_a` and `scale` for every family of irreducible
admissible blocks and every adjacent pair `k' = k + 1`. -/
def AdjacentPlancherelAt (a : Fˣ) (scale : NNReal) : Prop :=
  ∀ (N : ℕ) (B : BlockShape N) (π : Blocks F B),
    (∀ i, (π i).IsIrreducibleAdmissible) →
    ∀ (k k' : Fin B.length), k.val + 1 = k'.val → AdjacentPlancherelLocal S a scale π k k'

end

/-- The opposite Plancherel identity for `GL_N(ℝ)` and `GL_N(ℂ)`, at the standard character
`ψ_1` with its self-dual measure (`scale = 1`): for irreducible admissible blocks and an
adjacent transposition `r`, `M(r, rπ, rs) ∘ M(r, π, s)` acts as the quotient of the opposite
pair `L` factors at `±z` by those at `1 ± z`, times the product of the signed Weyl lifts. -/
def AdjacentPlancherelStatement : Prop :=
  AdjacentPlancherelAt realParameterSystem 1 1 ∧ AdjacentPlancherelAt complexParameterSystem 1 1

end Langlands.NormalizedIntertwining.Archimedean
