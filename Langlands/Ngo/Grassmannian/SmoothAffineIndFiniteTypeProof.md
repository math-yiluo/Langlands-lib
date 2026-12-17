# Ind-finite type of the local Picard functor of a smooth affine group

Module `Langlands.Ngo.Grassmannian.SmoothAffineIndFiniteTypeProof`.

## Result

`Langlands.Ngo.smoothAffineGrassmannianIndFiniteType` proves
`Langlands.Ngo.SmoothAffineGrassmannianIndFiniteTypeStatement` (module
`Langlands.Ngo.Grassmannian.SmoothAffineIndFiniteType`). Let `k` be a finite field, `K/k` a
finite extension and `J` a smooth affine group scheme over `Spec K[[t]]`. For a `K`-algebra
`B`, write `Gr_J(B)` for the set of isomorphism classes of `J`-torsors on `Spec B[[t]]`
equipped with a section over the punctured disc `Spec B[[t]][1/t]`. The theorem gives an
`IndSchemePresentation` of `A ↦ Gr_J(K ⊗_k A)` on all commutative `k`-algebras. Its stages
are of finite type over `Spec k` and its transition maps are closed immersions.

For `K = k_v` and `J = J_a` this gives the underlying functor of sets of the local Picard
functor in Ngô, *Le lemme fondamental pour les algèbres de Lie*, Publ. Math. IHÉS 111
(2010), §3.3, pp. 41–42, on his Noetherian affine tests. The theorem makes no assertion
about the group law. The reduction to the general linear group by an immersion follows
Pappas and Rapoport, *Twisted loop groups and their affine flag varieties*, Adv. Math. 219
(2008), Proposition 1.3(b), p. 125, and the proof of Theorem 1.4, pp. 125–126.

## Proof

1. `Langlands.GroupScheme.Loop.smoothAffineLinearImmersion` (which proves
   `Langlands.GroupScheme.Loop.SmoothAffineLinearImmersionStatement`) gives `r` and an immersion on
   affine tests `α : Gr_J ⟶ Gr_{GL_r}` of affine Grassmannians on `K`-algebras.
2. Since `k` is finite, it is perfect, so `K/k` is separable.
   `Langlands.Ngo.exists_residueLinearEmbedding` evaluates `α` on `K ⊗_k A` and composes
   with the closed immersion given by restriction of scalars on lattices. The resulting
   map `β` from `A ↦ Gr_J(K ⊗_k A)` to the affine Grassmannian of `GL_{r·[K:k]}` over
   `k[[t]]` is an immersion on affine tests.
3. `Langlands.GroupScheme.Loop.glGrassmannianProjective` gives a projective presentation `P` of
   that general linear Grassmannian. `Langlands.IndSchemePresentation.Projective.finiteType` shows
   that `P` is of finite type.
4. `Langlands.IndSchemePresentation.immersionSubfunctorStatement` (which proves
   `Langlands.IndSchemePresentation.ImmersionSubfunctorStatement`) pulls `P` back along `β` to a
   presentation `P'` of the source whose stages are of finite type over `Spec k`. The
   closed immersions between stages are part of `P'` itself, as required by the field
   `IndSchemePresentation.closed`.
