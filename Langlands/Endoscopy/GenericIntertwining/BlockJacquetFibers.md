# Jacquet evaluation along the fibers of a product of radicals

`BlockLine.JacquetFibers p μ ν ξ` specifies two properties of coordinates
$p:X\times Y\to Z$. They push the product measure $\mu\times\nu$ forward to
$\xi$, and each map $x\mapsto p(x,y)$ is a closed embedding. Only a measurable
space structure is needed on the outer space $Y$. The product map itself need
not be an equivalence.

For two block shapes $B,Q$ over the same nonarchimedean field, let $Z,X$ be
the respective reversed upper radicals, each with the entry product measure
obtained from the same additive Haar measure. Suppose Jacquet families $\Omega$
and $\Gamma$ for the two shapes are given. Write $F$ for the scalar restriction
to the signed long cell of a section $f$ for $B$ at $s$, and $b_y$ for that
of sections $r_y$ for $Q$ at $z$. Assume product coordinates as above with an
s-finite outer measure. Suppose $F$ has compact support and for all $x,y$,
\[
 F(p(x,y))=b_y(x)\chi(y),\qquad \chi(y)\in\mathbb C^\times.
\]
Then `jacquetEval_of_fibers` proves absolute integrability of the outer
integrand and the identity
\[
 \Omega_s(f)=\int_Y\Gamma_z(r_y)\chi(y)\,d\nu(y).
\]
The displayed functional evaluations include the model equivalence `source`.
The two shapes, parameters and sections are linked only by the stated
hypotheses. This specializes the idea of induction in stages in AGIKMS v3,
§§2.1–2.2, to a comparison for an individual section. The geometric
factorization and the measure identity are inputs.

## Proof

By `JacquetFibers.compact`, each $b_y$ has compact support. Indeed its support
is contained in the pullback of the support of $F$ by a closed embedding, since
$\chi(y)$ is nonzero. `JacquetFamily.integral_of_compactSupport` now computes
the full Jacquet evaluation and every inner evaluation, even at parameters
outside the respective initial convergence regions. The reversed radical is
locally compact and second countable and its Haar measure is σ-finite.
`JacquetFibers.integrate` pulls the integrable full scalar function back to the
product, applies Fubini in the inner variable first and uses the pushforward
measure identity. This argument obtains measurability and integrability of
the outer integrand without separate conditions on the family of sections.
