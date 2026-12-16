# Testing anti-genuine distributions by scalar multiplication

Let $p:E\to G$ be a topological quotient map. Suppose two points of a fibre
differ by left multiplication by an element of the image of a finite abelian
coefficient group $A$. Fix a faithful complex character of $A$. Let $T$ be
a family of continuous compactly supported anti-genuine tests on $E$ such
that at every point at least one member is nonzero.

`kpTraceAntiGenuine.decompose` writes any continuous compactly supported
anti-genuine $h$ as a finite sum of terms $(g\circ p) f$ with $f\in T$ and
$g:G\to\mathbb C$ continuous. Indeed, choose a finite subfamily whose nonzero
sets cover the support of $h$. The sum $w$ of their squared moduli has a
positive lower bound $\delta$ on this compact set. For each selected $f$ take

$$
  g\circ p = \frac{h\,\overline f}{\max(w,\delta)}.
$$

The finite character has modulus one, so the right side is constant on each
fibre and descends continuously by the quotient property. Multiplying by $f$
and summing recovers $h$ everywhere.

`kpTraceAntiGenuine.ClosedUnderDominatedLimits` describes a complex subspace of tests
closed under pointwise sequential limits dominated in modulus by a single
continuous compactly supported test. The lemma `mem_of_multipliers` applies when it contains $(u\circ p) f$ for
all $f\in T$ and all $u$ in a point-separating real subalgebra of $C(G,\mathbb R)$.
Then it contains all anti-genuine tests. The proof uses Mathlib's real
Stone–Weierstrass theorem on the compact projection of the support of $f$.
Approximation with error less than one gives domination after multiplication
by $f$. Applying this separately to the real and imaginary parts gives the
required products with complex $g$.

This is a general auxiliary argument for applying orbital separation to
restricted test families. The nonvanishing and multiplier hypotheses must
be checked for the particular family of tests being used.
