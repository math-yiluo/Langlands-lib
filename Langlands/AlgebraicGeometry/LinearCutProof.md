# Linear cuts in affine jet schemes

`Langlands.AffineJet.linearCutStatement` proves `LinearCutStatement` from
`Langlands.AlgebraicGeometry.JetLoci`. Write $\iota=J\times\mathrm{Fin}(N)$,
$V=k^\iota$, and $W=\bigcap_i\ker a_i$. The family of equations can be
infinite. The field $k$ is arbitrary.

## Evaluation and local closedness

The ideal of `point φ z` is the kernel of evaluation. Applying evaluation
to the defining polynomial of a linear form $a$ gives
$\sum_l\varphi(a(e_l))z_l$, where $e_l$ is the coordinate vector.
Consequently membership in the ideal means that this sum is zero, and
avoidance means it is nonzero. For $\varphi=\mathrm{id}_k$ the sum equals
$a(z)$ by the coordinate expansion of $z$ (`form_sum`). The equation
locus is the closed zero locus of the set of defining polynomials. The
inequations impose the intersection of finitely many basic opens, so the
cut is locally closed.

## Restriction to the common kernel

The auxiliary linear map `form` writes a linear form as a polynomial on
any finite coordinate space. On jet coordinates this agrees with
`linearPolynomial`. For a linear map $f$ of coordinate spaces, `pull f`
substitutes the polynomials of its coordinate functions. The identity
`pull_form` says that $f^*$ takes the polynomial of $a$ to that of
$a\circ f$. This follows by expanding $a$ in the coordinate projections.

Choose a basis of $W$, of size $d=\dim_k W$. It gives an injection
$f:k^d\to V$ with image $W$. Choose a linear left inverse $g$. Then
$f^*g^*$ is the identity on the polynomial generators and hence on the
whole polynomial ring in $d$ variables. Thus $f^*$ is surjective and its
kernel $P$ is prime. Every equation belongs to $P$ since $a_i\circ f=0$.

For the converse containment in `ker_pull_le`, let $I$ be any ideal
containing the equation polynomials. For each coordinate projection $x_l$,
the form $x_l\circ f\circ g-x_l$ vanishes on $W$. By
`FiniteDimensional.mem_span_of_iInf_ker_le_ker` it lies in the span of
the $a_i$. Its polynomial therefore belongs to $I$. Modulo $I$, the map
$g^*f^*$ fixes each variable, so reduction modulo $I$ factors through
$f^*$. This gives $P\subseteq I$. In particular $P$ is the least prime
of the equation locus.

## Codimension and irreducibility

The quotient by $P$ is a polynomial ring in $d$ variables. Applying
`Ideal.height_add_ringKrullDim_quotient_eq_ringKrullDim_of_finiteType`
to the ambient polynomial algebra and using
`MvPolynomial.ringKrullDim_of_isNoetherianRing` on both rings gives
$\operatorname{ht}(P)+d=|J|N$.

If a prime in the cut avoids all the inequation polynomials, then its
subideal $P$ also avoids them. Thus every nonempty cut contains $P$.
This point specializes to every point of the cut, so every open meeting
the cut contains $P$. This proves irreducibility. By
`AlgebraicGeometry.idealHeight_eq_coheight`, the coheights in `schemeCodim`
are the heights of the corresponding primes. Monotonicity of height shows
that their infimum is attained at $P$, giving $|J|N-d$. The argument uses
nonemptiness on scheme points and needs no rational point of the cut.
