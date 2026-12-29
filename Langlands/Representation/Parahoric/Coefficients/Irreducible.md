# Simple objects and recovery by the counit

Let $G,L$ be profinite of invertible pro-order over a field $k$, and let
`D : Parahoric.Pair ι` satisfy `D.IsProduct`. Write $I$ and $R$ for the
image functors on smooth representations. Irreducibility is the Library
predicate `SmoothRep.IsIrreducible` on the underlying representation.

* `ind_irreducible` takes a simple $M$ to a simple $IM$.
* `res_simple_or_zero` says that for simple $N$ either the carrier of
  $RN$ is subsingleton, or $RN$ is simple and the counit of $I\dashv R$
  at $N$ is an isomorphism. `recoveryIso` exhibits its inverse as the
  unit of $R\dashv I$.
* `nontrivial_res_iff_ind` identifies the simple $N$ with $RN\ne0$ as
  exactly those isomorphic to some $IM$ for simple $M$. The original
  $M$ is recovered up to isomorphism by `resIndIso`.

For a nonzero smooth object $X$, assume a functor detects equality of
endomorphisms of $X$, sends zero there to zero and sends $X$ to a simple
object. Every subrepresentation gives a projection by complete
reducibility. Its image under the functor is idempotent and is either
zero or injective by simplicity, hence zero or identity. Detection gives
the same dichotomy for the projection, proving simplicity of $X$.
For $IM$ use this criterion with $R$, `res_ext` and $RIM\simeq M$.
Evaluation at $1$ gives nontriviality of induction of a nonzero object.

If $RN\ne0$ and $N$ is simple, $IRN\to N$ is split injective by
`counit_unit`. Its source is nonzero, so it is surjective by simplicity.
Now $I$ detects endomorphisms of $RN$ by naturality of $RI\simeq 1$,
and the criterion applied to $RN$ proves its simplicity.

This proof adapts `Langlands.Representation.Parahoric.Irreducible`.
Compare Dat, arXiv:math/0607405v1, Corollaire 2.9(iii), §2, pp. 7–8,
and Crisp–Meir–Onn, arXiv:1607.04486v1, Theorem 2.20(1–3), p. 12.
The argument needs neither scalar endomorphism rings nor a compatible
normal subgroup basis.
