import Langlands.Endoscopy.Cover.PinnedDualGroup

/-! # Repinning a pinned complex dual group along a splitting of its torus

For a pinned complex dual group `D : PinnedDualGroup P b L` realized in a matrix L-group, this
file states `PinnedDualGroup.RepinStatement`: a second root pairing `P'` with base `b'`,
identified with `P` by an equivalence `e : P.flip ≃ P'.flip` of the flipped root pairings, a torus
embedding `j = D.torusEmbedding ∘ e^*` of `Hom(Y', ℂ^×)`, and injective (abstract) root
homomorphisms `x i` of `L.dual` for `j` and the simple coroots of `b'`, are the torus embedding and
the simple root embeddings of a pinned dual group of `(P', b')` realized in `L`; and `P'` is
reduced.

The file states and proves nothing else.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme

namespace Langlands.Endoscopy.Cover

open LocalDuality TransferFactor Parameter Generic

universe u v w

/-- A Γ-splitting of `L.dual` whose torus is the torus of a pinned dual group `D` of `(P, b)`, read
through an equivalence `e : P.flip ≃ P'.flip`, is the splitting of a pinned dual group of
`(P', b')`. Precisely: if `j t = D.torusEmbedding (t ∘ e)` for `t ∈ Hom(Y', ℂ^×)`, and for each
simple root `i` of `b'` the map `x i : ℂ → GL_n(ℂ)` is an injective (abstract) root homomorphism
of `L.dual` for the torus `j` and the coroot `P'.coroot i` (`IsDualRootHom`), then `P'` is
reduced and some `D' : PinnedDualGroup P' b' L` has torus embedding `j` and simple root
embeddings `x i` on the support of `b'`. -/
def PinnedDualGroup.RepinStatement : Prop :=
  ∀ (F K : Type u) [Field F] [Field K] [Algebra F K]
    (T T' : CommGroupScheme (Spec (CommRingCat.of F))) (I I' : Type v)
    (P : SplitPairing F K T I) (b : P.Base) (P' : SplitPairing F K T' I') (b' : P'.Base)
    (W : Type w) [Group W] (L : MatrixLGroup W) (D : PinnedDualGroup P b L)
    (e : RootPairing.Equiv P.flip P'.flip) (j : SplitDual F K T' →* ComplexGL L.n)
    (x : I' → Multiplicative ℂ →* ComplexGL L.n),
    (∀ t, j t = D.torusEmbedding (t.comp e.weightMap.toAddMonoidHom.toMultiplicative)) →
    (∀ i ∈ b'.support, IsDualRootHom L.group j (P'.coroot i) (x i) ∧ Function.Injective (x i)) →
    P'.IsReduced ∧ ∃ D' : PinnedDualGroup P' b' L,
      D'.torusEmbedding = j ∧ ∀ i ∈ b'.support, D'.rootEmbedding i = x i

end Langlands.Endoscopy.Cover
