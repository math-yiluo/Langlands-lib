# Trace and scalar action on the Whittaker line

`Langlands.Endoscopy.Outer.whittakerTraceCriterion` proves
[`WhittakerTraceStatement`](WhittakerTraceStatement.md). Let $\pi$ be a complex
representation of $G$ and let $\epsilon^2=1$. Write $W$ for the space of
$\chi$-equivariant linear functionals on $\pi$. The hypothesis `Preserves ε U χ`
makes precomposition $T\ell=\ell\circ\pi(\epsilon)$ an endomorphism of $W$,
called `pullback`. Under `AtMostOne`, its trace is the unique scalar satisfying
`ActsBy`, and on a nonzero $W$ this scalar is a sign.

The local equivalence `acts` rewrites the functional equation in `ActsBy` as
$T=t\,\mathrm{id}_W$. Indeed, equality of the underlying linear functionals
implies equality in the submodule by `Subtype.ext`. Conversely, evaluating the
endomorphism identity at $\ell$ and taking the underlying functional recovers
the equation. This leaves the zero-space convention intact.

* If $W$ is a subsingleton, all its endomorphisms agree. Thus $T=0$ and its
  trace is zero. Every $t$ satisfies the endomorphism identity, so the clause
  requiring $t=0$ in this case gives exactly the trace criterion. The sign
  implication has a false premise.
* If $\dim_{\mathbb C}W=1$, the given `finrank` equality implies that $W$ is
  finite-dimensional and nontrivial. By
  `LinearMap.existsUnique_eq_smul_id_of_finrank_eq_one` there is a unique $c$
  with $T=c\,\mathrm{id}_W$. Linearity of trace and `LinearMap.trace_id` give
  $\operatorname{tr}(T)=c\dim_{\mathbb C}W=c$. Uniqueness now gives the forward
  implication, and the identity for $c$ gives the converse.

For the sign in the second case, choose $0\ne\ell\in W$. For every vector $x$,

$$
(T^2\ell)(x)=\ell(\pi(\epsilon)\pi(\epsilon)x)
             =\ell(\pi(\epsilon^2)x)=\ell(x).
$$

Substituting $T=c\,\mathrm{id}_W$ gives $c^2\ell=\ell$. Cancellation by
`smul_left_injective` gives $c^2=1$, so `sq_eq_one_iff` yields $c=1$ or
$c=-1$. Only this last argument uses the involution hypothesis.
