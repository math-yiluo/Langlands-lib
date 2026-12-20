# Splitting lisse sheaves and arithmetic monodromy

In the trace argument of Ngô, *Le lemme fondamental pour les algèbres de Lie*, §§8.8.2–6, one compares arithmetic semisimplifications. `LisseFactors A B` describes how to obtain a lisse sheaf $B$ by splitting the extensions in a filtration of $A$. It is the least relation containing the pairs $(G,G)$ for zero sheaves and irreducible local systems and closed under the following operation. Given a short exact sequence of lisse sheaves in the ambient adic category and a split sequence in the lisse category, if the left terms and the right terms are related, so are the middle terms.

## Existence

Fix a geometric point $t$ with source the spectrum of an algebraic closure. `shortExact_lisseStalk` applies the stalk followed by the functor to vector spaces. The functor preserves kernels and epimorphisms, hence the resulting sequence is short exact. In particular, `lisseRank_add` gives additivity of the stalk dimension.

On an irreducible scheme `exists_lisseFactors` uses induction on this rank. For nonzero $A$, `IsAdicLisseSheaf.exists_mono_isIrreducibleAdicLocalSystem` in `WeilConjectures.SixFunctors.ProEtale.Adic.IrreducibleLisse` gives an irreducible subsystem $S$. The quotient is lisse, and has smaller rank because $S$ has positive rank. Apply induction to the quotient and take the biproduct of $S$ with the result. The biproduct maps define the required splitting in lisse sheaves.

## Recognition by monodromy

For an equivariant short exact sequence of finite dimensional vector spaces, `charpoly_shortExact` computes the middle characteristic polynomial as the product of the outer two. Apply the [invariant subspace formula](../../Weil/Representation/Semisimplification.md) to the kernel of the surjection. Identify its restriction with the first operator and its quotient with the last by linear conjugation. `lisseCharpoly_mul` applies this formula at each monodromy element by naturality of transport.

Suppose the scheme is locally Noetherian and the monodromy functor is an equivalence at $t$. Then `LisseFactors.lisseModel` proves the [arithmetic monodromy model](LisseTrace.md) condition. The irreducible case follows from `LisseMonodromy.IsEquivalenceAt.isIrreducibleAdicLocalSystem_iff`. For a split sequence, the retraction and the projection give an injective intertwiner from the middle representation to the product of the outer ones. This proves semisimplicity when both outer representations are semisimple. The two characteristic polynomial products agree by induction, and continuity follows from the monodromy equivalence.
