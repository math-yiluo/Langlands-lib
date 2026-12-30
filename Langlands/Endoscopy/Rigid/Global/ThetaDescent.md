# Descending the comparison cochain

`Theta.Presentation.adjust` multiplies a cochain by a coboundary so that it
can descend through the [regular presentation](ThetaResolution.md). This is
an internal argument using an explicit primitive on the permutation kernel,
divisibility of the units of the algebraic closure, and finite abelian duality.

Let $\Gamma$ be the absolute Galois group, $\pi:\Gamma\to Q$ the finite
quotient, and $c:X\to A^*$ the equivariant character projection, with $A$
finite. Suppose $a,b:\Gamma^2\to A$ and a family of functionals $C_s$ on $X$
indexed by $s\in Q$ satisfy, for $s=\pi(\sigma)$ and $t=\pi(\tau)$,
$$
 c(x)(a(\sigma,\tau)) C_{st}(x)
 = C_s(x)\,\sigma(C_t(s^{-1}x))\,c(x)(b(\sigma,\tau)).
$$
`descend_cochain` produces a locally constant $g:\Gamma\to A$ with
$$
 a(\sigma,\tau)g(\sigma\tau)=g(\sigma)\,\sigma(g(\tau))\,b(\sigma,\tau).
$$

On the generators $\beta_{qj}$ the factors involving $a,b$ are trivial.
Prescribe $u(\beta_{qj})=C_q(\beta_{qj})$. To obtain a functional on the whole
lattice, choose $N$-th roots of the prescribed values and take the product
of these roots raised to the integer coordinates of $x$ (`extendValues`).
This works since $\beta_{qj}$ has just one nonzero coordinate, equal to $N$.
Then form
$$
 D_\sigma(x)=C_s(x)\,\sigma(u(s^{-1}x))/u(x).
$$
For $x=\beta_{qj}$ choose $\tau$ with $t=s^{-1}q$. Since
$s^{-1}x=\beta_{tj}$, the original equality gives $D_\sigma(x)=1$.
Direct cancellation shows that $D$ still satisfies the comparison equality.

By `Presentation.descends` there is $g(\sigma)$ with
$c(x)(g(\sigma))=D_\sigma(x)$ for every $x$. Equivariance and separation
by characters give the asserted equality in $A$. For local constancy, fix
$\sigma$ and lift each character to an $x$. Keeping the image in $Q$ fixed
and the Galois action on $u(s^{-1}x)$ fixed preserves the value of this
character on $g$. Each of these conditions holds in a neighborhood of
$\sigma$, and only finitely many characters occur, by finite abelian duality.
