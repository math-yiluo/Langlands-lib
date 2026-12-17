# Integrality of toral values

The weights of a faithful representation supply integral coordinates by the characteristic polynomial.

This is an auxiliary argument for the surjectivity part of Ngô, *Le lemme
fondamental pour les algèbres de Lie*, §1.1, Theorem 1.1.1. Let $x$ be a
toral point over a field extension $L/k$, let $v$ be a conjugate of its
image in the ambient Lie algebra and let $D$ be the image of evaluation at
$v$. The theorem `integral` shows that $x(f)$ is integral over $D$ for every
toral polynomial $f$. This step does not require a bound on the characteristic.

Choose a faithful matrix representation and conjugate it into a weight basis
for the split torus. On dual numbers, taking the infinitesimal coefficient of
each entry gives a diagonal tangent matrix with entries $x(d\chi_j)$ for the
weights $\chi_j$. Its characteristic polynomial is unchanged on conjugation.
By naturality, the matrix at $v$ is obtained by evaluating the matrix at the
universal Lie vector. Thus the characteristic polynomial is the image in
$L[X]$ of a monic polynomial over $D$, formed by evaluating the entries in
$D$ first. Each $x(d\chi_j)$ is a root, by the product formula for the
characteristic polynomial of a diagonal matrix.

To pass from weights to all functions, let $E$ be the $k$-subalgebra of $L$
of elements integral over $D$. The inclusion has a $k$-linear retraction.
Apply it to the values of the linear generators of the symmetric algebra and
extend multiplicatively, obtaining a point over $E$. After inclusion into
$L$, this point agrees with $x$ on all the weight differentials. The two
corresponding toral tangents therefore have identical diagonal matrices.
Injectivity on tangent kernels of both the faithful representation and the
torus inclusion makes the tangents equal. Uniqueness of their toral
coordinates now gives equality on every polynomial, as required.
