# Restriction of scalars over a split algebra

Let \(E\) be an algebra over a field \(F\), with a specified
isomorphism \(E \simeq F^d\), and let \(m>0\).
`CyclicInductionSplitLeviStatement` identifies the restriction embedding
of \(\mathrm{GL}_m(E)\) in \(\mathrm{GL}_{md}(F)\) with the standard Levi
of \(d\) blocks of size \(m\). A single conjugator for the chosen
\(F\)-basis of \(E\) works on the whole group.

In the inverse images of the coordinate idempotents of \(F^d\),
multiplication by an element of \(E\) is diagonal. The proof reorders
the restriction coordinates so that entries of one split component
occupy one block. It then uses the change-of-basis matrix on \(E^m\) to
pass from this basis to the given one.

At an element whose restriction is regular semisimple, the algebra
norm of its upper Weyl discriminant is the product of the Weyl
discriminants of the blocks. Evaluation of the ring-valued
discriminant in each component and the determinant norm on a product
give this equality. The Weyl discriminant of the lower block
diagonal element is that product times the relative parabolic
discriminant. Every block is regular, so its Weyl discriminant is
nonzero. Under a nonnegative multiplicative absolute value, canceling
the common square root therefore expresses the positive transfer
factor as the square root of the absolute relative parabolic
discriminant.

This is the algebraic identification behind the split-place
constant-term comparison in Henniart–Herb, *Automorphic Induction for
GL(n) (over Local Nonarchimedean Fields)*, §7.7 (printed p. 169).
