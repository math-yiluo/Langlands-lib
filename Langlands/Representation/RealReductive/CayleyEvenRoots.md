# Even pairings for real Cartan roots

For a set $U$ in a Cartan subalgebra, `HasEvenRealPairingsOn U` requires
that every Cartan root vanishing on $U$ be real and that none of the roots
vanishing there belong to the negative coroot count of any such root
triple. By `exists_even_coroot_of_not_mem` the latter condition gives even
Cartan integers. On a theta-stable Cartan, `stronglyOrthogonal` shows that
any two roots vanishing on $U$ which are neither equal nor opposite are
strongly orthogonal. The hypotheses concern all the roots vanishing on $U$,
including any sums and differences that are roots.

This is a trace-form argument for the product of rank-one systems in the
Cayley construction. It adapts the positivity argument in
`VoganSingularReflections` to `RealCartanRootTriple` on a general
theta-stable Cartan. Write $B$ for the invariant trace form. For a triple
with positive vector $E$ and coroot $H_\alpha$, invariance gives

$$B(H_\alpha,Z)=\operatorname{Re}(\alpha(Z))B(E,E^\dagger).$$

The factor `corootScale` on the right is positive. Symmetry of $B$ shows
that positive pairing in one order implies positive pairing in the other.
Evenness then gives a lower bound of two in both orders. Expanding $B$
on the difference of the two self-adjoint coroots gives a nonpositive
square, so positivity forces equal coroots. Evaluation on this common
coroot gives equal scales, hence equality of the real roots.

Applying this result also to the negative root gives zero pairing for
distinct nonopposite roots. If $\alpha+\beta$ or $\beta-\alpha$ were a
root, it would still vanish on $U$ and take value two on $H_\beta$. It
would therefore equal $\beta$, contradicting $\alpha\ne 0$.
