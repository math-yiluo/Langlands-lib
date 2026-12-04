# The scalar for a singleton residue

In the reversal of an interval, the inversions split into the inversions in
its tail and the pairs of its first coordinate with every tail coordinate.
`regularizedReversalScalar_cons` identifies the regularized product with
these two products. In the first row only the pair with the first tail
coordinate has an adjacent-root regularization.

The tail is written \(0,-1,\ldots,-n\), and the singleton has coordinate
\(z\). The first row is the product of the completed ratios at
\(z,z+1,\ldots,z+n\), multiplied by \(z-1\) and continued at \(1\).
For \(z \ne 0, 1\), in particular on a small punctured neighbourhood of \(1\),
`singletonJoinRegularizedScalar_eq_mul` identifies the regularized row with
\((z-1)\prod_{j=0}^{n} \Lambda(z+j)/(\Lambda(z+j+1)\,\varepsilon(z+j))\). Under the
hypotheses below, the ordinary product itself has a simple pole at \(1\), from
the pole of \(\Lambda\) there. The factor \(z-1\) removes it.
`singletonJoinRegularizedScalar_at_one` assumes the completed self-pair
simple-pole profile with its pole condition, that \(\Lambda\) is holomorphic and
nonzero on \(\operatorname{Re}(s) > 1\), and that \(\varepsilon\) is entire and nowhere
zero. Under these hypotheses the shorter reversal constant \(c_{n+1}\) is
nonzero. At \(z=1\) the whole list is a single interval, so the cleared first row
is holomorphic at \(1\) with value \(c_{n+2}/c_{n+1}\) for the
adjacent-root-regularized reversal constants. The hypothesis on
\(\varepsilon\) is needed: with \(\varepsilon = 0\) the length-two reversal constant vanishes.

This is the scalar comparison in Mœglin–Waldspurger,
*Le spectre résiduel de GL(n)*, §III.6, pp. 661–662
(`moeglin-waldspurger-1989-residual-spectrum`). A common translation of
all the positions contributes zero to every difference.
