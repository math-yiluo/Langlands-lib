import Langlands.Endoscopy.GenericIntertwining.ClassicalWeightData
import Langlands.Endoscopy.GenericIntertwining.UnramifiedTwistConjugation

/-! # Transport of the frame weight data along Tits lifts

A lift `x : Lift D E` whose representative the frame reads as the signed permutation matrix of
`a` transports the frame weight data of `D.M` to those of `E.M`: the dual weights by
`weightTransport a`, and the block characters by `a`.
-/

noncomputable section

namespace Langlands.Endoscopy.GenericIntertwining

open ClassicalTits ClassicalWeight ArthurNormalization Aubert.General

universe g r t

/-- Let `A : Frame k n K G` be a faithful frame (`A.read` is an injective homomorphism), `a` a
signed permutation valid for `k`, and `x : Lift D E` a lift whose representative `x̃` is read as
the matrix `matrix k K a` of `a`. Suppose `a` carries the split central cocharacters of `M̂`
onto those of `M̂'`. Then:
(1) for all subgroups `L, H`, the weights `leviWeights A M̂' (x̃ L x̃⁻¹) (x̃ H x̃⁻¹)` are the
images under `weightTransport a` of the weights `leviWeights A M̂ L H`;
(2) if the block characters `wt` represent the unramified twists of a block valuation `H` of
`D.M` (`ExponentsMatch`), then the block characters `a ∘ wt` represent those of the transported
block valuation `H ∘ x.levi⁻¹` of `E.M`. -/
def FrameWeightTransportStatement : Prop :=
  ∀ {k : Kind} {n : ℕ} {K : Type r} [Field K] {G : Type g} [Group G] [TopologicalSpace G]
    [NonarchimedeanGroup G] (A : Frame k n K G) (Mhat Mhat' : Levi k n) {D E : Parabolic G}
    (x : Lift D E) (a : Signed n),
    A.Faithful → a.valid k → A.read x.rep = matrix k K a →
    (∀ y, a.act y ∈ Mhat'.splitCenter ↔ y ∈ Mhat.splitCenter) →
    (∀ L H : Subgroup G,
      leviWeights A Mhat' (conjugateSubgroup x.rep L) (conjugateSubgroup x.rep H) =
        (leviWeights A Mhat L H).map (weightTransport a).toEmbedding) ∧
    (∀ {ι : Type t} [Fintype ι] (H : D.M →* Multiplicative (ι → ℤ)) (q qF : ℝ) (ϖ : Kˣ)
      (wt : ι → Lattice n),
      ExponentsMatch A Mhat H q qF ϖ wt →
        ExponentsMatch A Mhat' (H.comp x.levi.symm.toMonoidHom) q qF ϖ
          (fun i => a.act (wt i)))

end Langlands.Endoscopy.GenericIntertwining
