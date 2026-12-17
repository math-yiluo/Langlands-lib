# Fibres of polynomial maps on jets

`Langlands.AffineJet.jetFibre` proves `JetFibreStatement` from
`Langlands.Algebra.AffineJet.PolynomialLifting` over any field $k$ and any
finite coordinate type `J` with decidable equality. Put $M=N-e$ with $2e<N$.
For an $M$-admissible set $Z$ of arcs of constant Jacobian order $e$, the
fibre over the $N$-jet of $y$ inside `truncate N '' Z` is the union of the
affine spaces `fibreComponent N f x` over $x\in Z$ with $f(x)=y$.
Each direction has dimension $e$. The spaces are pairwise disjoint if
truncation at $M$ is injective on these exact solutions.

This is the constant-order restriction of Goresky, Kottwitz and MacPherson,
*Codimensions of root valuation strata*, arXiv math/0601197v1, §10.5,
Lemma 10.5.1, pp. 23–24 (source `gkm-root-valuation-strata-math-0601197v1`).
The union only concerns solutions in $Z$. The statement makes no finiteness
claim about the exact fibre.

## Proof

Write $\pi_r$ for `truncate r` and $D_x$ for `jacobianAt f x`. Membership
in `fibreComponent N f x` means that the difference from $\pi_N(x)$ lies in
the kernel of $D_x$ reduced modulo $X^N$. The proof uses two facts.

1. **Projection.** For $x\in Z$, `jetKernel` shows that every such difference
   vanishes in degrees below $N-e$. Thus every jet in this component projects
   to $\pi_M(x)$. The dimension assertion follows from the other conclusion
   of `jetKernel`, since `AffineSubspace.direction_mk'` identifies the
   direction with that kernel.
2. **Local criterion.** Suppose $\pi_M(z)=\pi_M(x)$. Then `firstOrder` with
   increment $z-x$ gives
   $$f(z)-f(x)\equiv D_x(z-x)\pmod {X^N},$$
   since $2M\ge N$. By `JetKernel.mem_ker_jetLinearMap_iff`, the jet
   $\pi_N(z)$ lies in the component at $x$ exactly when
   $\pi_N(f(z))=\pi_N(f(x))$.

For the forward inclusion, represent the given jet by $z\in Z$.
By `polynomialTruncation`, $f(z)\equiv y\pmod {X^N}$. Since $M>e$ and
$N=M+e$, the inclusion in `polynomialLifting` supplies an exact solution
$x$ with $\pi_M(x)=\pi_M(z)$. Admissibility puts $x$ in $Z$, and the local
criterion puts $\pi_N(z)$ in its component.

Conversely, let $w$ lie in the component of an exact solution $x\in Z$.
The arc `lift w` has $N$-jet $w$, so its $M$-jet is $\pi_M(x)$ by projection.
It therefore belongs to $Z$ by admissibility. The local criterion and
`polynomialTruncation` give `evalJet N f w = truncate N y`.

Finally, a jet common to two components projects to the $M$-jets of both
base points. Injectivity on the exact solutions forces the base points to
coincide.
