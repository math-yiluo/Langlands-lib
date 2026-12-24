# Repinning a pinned complex dual group along a splitting of its torus

Module `Langlands.Endoscopy.Cover.PinnedDualGroupRepin`. It states one proposition in the
namespace `Langlands.Endoscopy.Cover` and does not prove it: `PinnedDualGroup.RepinStatement`.

## Source

R. P. Langlands and D. Shelstad, *On the definition of transfer factors*, Math. Ann. 278 (1987),
§2.1 and §2.6: the χ-data embeddings and the Tits representatives are built from a Γ-splitting
`(B̂, 𝒯, {X_{α^∨}})` of the complex dual group `Ĝ`, with `𝒯` identified with the dual torus `T̂` of
a maximal torus `T` and the Borel subgroup `B̂` determined by a Borel subgroup `B ⊇ T`. The
statement says that every such splitting is the splitting of a pinning of `Ĝ`. This is the
classical fact that, for a connected reductive group over an algebraically closed field and a
fixed maximal torus, the pinnings with that torus are all obtained from one of them by
conjugation under the normalizer of the torus, which acts on the bases through the Weyl group,
and by rescaling the root vectors.

## Statement

`PinnedDualGroup.RepinStatement` quantifies over:

- fields `F`, `K` with `Algebra F K`, and tori `T`, `T'` over `F`;
- root pairings `P : SplitPairing F K T I` with base `b`, and `P' : SplitPairing F K T' I'` with
  base `b'`. Here `SplitPairing F K T I` is a root pairing indexed by `I` on the characters and
  cocharacters `Y = X_*(T_K)` of `T` over `K`;
- a matrix L-group `L` and a pinned complex dual group `D : PinnedDualGroup P b L` realized in it
  (module `Langlands.Endoscopy.Cover.PinnedDualGroup`);
- an equivalence of root pairings `e : P.flip ≃ P'.flip`, whose weight map is a lattice
  isomorphism `Y → Y'` carrying the coroots of `P` to those of `P'`;
- a homomorphism `j : Hom(Y', ℂ^×) → GL_n(ℂ)` and maps `x i : ℂ → GL_n(ℂ)` for `i ∈ I'`.

Assume that `j t = D.torusEmbedding (t ∘ e)` for every `t`, and that for each `i` in the support
of `b'` the map `x i` is injective and is a root homomorphism of `L.dual` for the torus `j` and
the character `P'.coroot i` (`IsDualRootHom`, module
`Langlands.Endoscopy.TransferFactor.ChiEmbedding`). That is, `x i` takes values in `L.dual` and
`j(t) x_i(c) j(t)⁻¹ = x_i(t(α_i^∨) c)`. The conclusion is that `P'` is reduced
(`RootPairing.IsReduced`), and that some `D' : PinnedDualGroup P' b' L` has torus embedding `j`
and simple root embeddings `D'.rootEmbedding i = x i` for every `i` in the support of `b'`.

The maps `x i` are abstract group homomorphisms on complex points. The statement does not assume
that they are algebraic.

## Mathematical content

Through `D.datum` and `e`, the root datum of the pinning of `D` is identified with `P'.flip`.
Transported this way, `b'` is a base of the roots of the pinned torus, and the Weyl group acts
transitively on bases (Bourbaki, *Lie groups and Lie algebras*, Ch. VI, §1, no. 5, Theorem 2).
A Weyl element that carries the base of the pinning to `b'` is realized by a complex point of the
normalizer of the pinned torus. Conjugating the pinning by that point gives a pinning with the
same torus whose simple roots match `b'`. For each simple root, `x i` and the conjugated root
homomorphism are injective root homomorphisms for the same root. A torus-equivariant
homomorphism `ℂ → Ĝ(ℂ)` for a root has polynomial matrix coefficients, so it is algebraic and
lands in the one-dimensional root group. The two homomorphisms therefore differ by a nonzero
scalar. The simple roots are linearly independent, so a further conjugation by a point of the
torus rescales all simple root vectors at once to match the maps `x i`. Reducedness of `P'` holds
because `P'.flip` is isomorphic to the root datum of a connected reductive group, which is
reduced, and a root datum is reduced exactly when its dual is.
