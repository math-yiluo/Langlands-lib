# Residues on free orbits of the diagonal pencil

Let \(P\) be a diagonal pencil over the finite field \(k\) with splitting
field \(K\). On either chart let \(A\) be its descended coordinate algebra.
The subalgebra `deckFixed` consists of the functions in \(A\) fixed by
all the deck transformations indexed by \(\mu_n(K)\). A split point \(o\)
above parameter zero defines two evaluation maps to \(K\).
`FibrePoint.residue` has domain \(A\), and `FibrePoint.fixedResidue`
is its restriction to `deckFixed`.

Suppose \(n\ne 0\) and the stabilizer of \(o\) in
\(\operatorname{Gal}(K/k)\times\mu_n(K)\) is trivial.
`Free.fixedResidue_surjective` and `Free.residue_surjective` show that
both maps are onto. In particular the full splitting field is the
residue field even on the quotient chart.

The proof derives this from `FibrePoint.interpolate` on the split fibre.
For \(c\in K\), take a function \(a\) with value \(c\) at \(o\) and zero
at the other points of that fibre. Take its Galois trace \(b\) to \(A\).
At the translate of \(o\) by \(\xi\), the summand of \(b\) indexed by
\(\sigma\) evaluates to \(\sigma\) applied to the value of \(a\) at
the point moved by \((\sigma^{-1},\xi)\). Freeness makes this zero
unless both indices are the identity. Summing the deck translates of
\(b\) now gives an invariant function whose value at \(o\) is \(c\).
This argument involves no division by either group order.
