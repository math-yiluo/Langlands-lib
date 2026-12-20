# Counting the chain of projective lines

`ChainCountStatement` is the geometric point calculation of Ngô,
*Le lemme fondamental pour les algèbres de Lie*, Example 8.1.15,
pp. 141–142. Its last conclusion gives the count used in the proof of
Proposition 8.3.8, pp. 153–154. The hypotheses describe the two orbits
and incidence on the given chain. Constructing the chain in an affine
Springer fibre is a separate geometric problem.

## Geometric points and Frobenius

Write \(q=\#k\) and use additive notation for the lattice
`Multiplicative ℤ`. The commutative group \(P\) maps onto \(\mathbb Z\)
by \(c\), with a one-dimensional torus kernel \(A\) on geometric points.
`TorusCoordinate` specifies the Frobenius action on the kernel. On the
lattice geometric Frobenius \(\sigma\) acts by \(\epsilon=1\) for a
split torus and \(\epsilon=-1\) otherwise. No splitting of \(P\) is
specified.

`TwoOrbits` parametrizes the regular points by \(r(g)\) for \(g\in P\)
and the nodes by \(z(j)\) for \(j\in\mathbb Z\). The action translates
these labels by \(P\) and by its projection to the lattice, respectively.
The line containing \(r(g)\) has nodes \(z(c(g))\) and \(z(c(g)+1)\).
`PreservesChainIncidence` says that the permutation \(\tau\) induced
by geometric Frobenius carries each incident pair to an incident pair.
Assume \(\tau\) is compatible with \(\sigma\), sends \(r(1)\) to
\(r(s)\), and some positive power fixes \(r(1)\). The periodicity
holds for a geometric point defined over a finite extension of \(k\).

## Displacements and count

Put \(i=c(s)\). The map on components is \(j\mapsto\epsilon j+i\).
For \(\epsilon=1\), periodicity gives \(i=0\). The node \(z(0)\)
is common to lines \(-1\) and \(0\). Intersecting the endpoints of
their images gives \(\tau(z(0))=z(i)\) in the split case and
\(\tau(z(0))=z(i+1)\) in the nonsplit case. A regular fixed point
exists precisely when \(i\) is even, since one can lift a fixed line
and correct the lift by Lang surjectivity on \(A\). In the nonsplit
case a fixed node exists precisely when \(i\) is odd.

The twisted groupoid is finite. For a lattice character \(\chi\) over
a characteristic zero field whose pullback to \(P\) is invariant under
\(\sigma\), require \(\chi(1)\ne1\) in the nonsplit case. The assertion
is
\[
 |A^\sigma|
 \sum_{[(m,p)],\,p\tau(m)=m}
      \frac{\chi(c(p))}{|\operatorname{Aut}(m,p)|}
 =\begin{cases}
    q & i\ \text{even},\\
   -q & i\ \text{odd}.
  \end{cases}
\]
Indeed the two twists project to the negatives of the regular and
node displacements. In the split case both weights are one and the
fixed torus has order \(q-1\). In the nonsplit case \(\chi(1)=-1\),
the two weights are opposite and the fixed torus has order \(q+1\).
In particular a fixed regular point gives \(q\) for either action.
One may take \(\chi\) to be the pullback of a character of a larger
lattice along \(1\mapsto\alpha^\vee\), as in Proposition 8.3.8.
