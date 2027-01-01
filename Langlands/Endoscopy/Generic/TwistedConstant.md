# A constant nonzero twisted trace under contraction

`TwistedConstantStatement` gives the source trace input to
`PrincipalContractionStatement`. It uses the compact character argument
of `TwistedNormStatement` with the extension normalized to fix a nonzero
functional. The computation of `CompactTraceStatement` then gives trace
one on the compact tests. Square homogeneity preserves the evaluation on
an isolating test throughout the neighborhood of the germ expansion.

Take an admissible complex representation of a locally compact, totally
disconnected Hausdorff group with regular Haar measure, and a twisted
extension $A$. Let $D$ be the corresponding twisted trace. Assume the
space of functionals for the subgroup $N$ and character $\chi$ is spanned
by a single nonzero functional fixed by precomposition with $A$. Assume
compact types approximating this character are stable in the sense of
`CompactType.Stable` and eventually invariant under the twist.

Use a finite-dimensional space over a nonarchimedean local field, a
symmetric nondegenerate pairing, a unitary additive character and additive
Haar measure for the Fourier transform $T$. Assume a twisted germ for $D$
on lifts by $S$, square homogeneity for all orbital distributions with the
specified dimensions, and `IsolatesCompact` for the orbit $r_0$ and a
positive factor $d$.

The coefficient at $r_0$ equals $d$ in $\mathbb C$ and is nonzero. There
is a neighborhood $W$ of zero such that in **every** neighborhood $U$ of
zero one can support a single test $\varphi$ with $D(S\varphi)=d$. The
same equality holds after any normalized regular dilation whose support
is contained in $W$. In particular it holds eventually along every
sequence of nonzero scales tending to zero, with the test chosen before
the sequence. This supplies no assertion about transfer of that test.
