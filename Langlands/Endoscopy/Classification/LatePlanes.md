# Two-dimensional tame summands

`LatePlanesStatement` gives the local planes used in Arthur, *The Endoscopic
Classification of Representations*, proof of Proposition 7.2.1, pp. 398–399.
Arthur chooses distinct irreducible self-dual two-dimensional Weil
representations with tame ramification and unramified determinant. The
following explicit version uses `TameCocycle` and the sign convention of
`HasParity`.

Let \(D\) be the integer degree, \(\chi\) the cocycle and \(t\) its
degree-zero witness with \(\chi(t)\) of order \(n\). For \(2m<n\), choose
any signs \(s_j\) for \(0\le j<m\). The conclusion gives \(m\) distinct
L-classes represented by tame planes of these signs, with bounded Weil
image, trivial Deligne action and trivial restriction to the given wild
subgroup. In the chosen bases the action of \(t\) has diagonal entries
\(\chi(t)^{j+1}\) and \(\chi(t)^{-(j+1)}\) and vanishing off-diagonal
entries. The determinant at \(w\) is \((-s_j)^{D(w)}\). Thus each
orthogonal plane contributes the unramified quadratic character and
each symplectic plane contributes the trivial character.

The formula comes from pairing inverse characters of the even-degree
subgroup and interchanging the lines in odd degree. The bound on \(m\)
separates the exponents even up to inversion. For the local cocycle of
`LateTameStatement` the order is the residue cardinality plus one. These
are individual local summands. Their direct sum, the optional
one-dimensional summand in odd rank and the global realization are
separate constructions.
